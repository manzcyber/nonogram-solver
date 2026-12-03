// CNF builder + CDCL SAT solver (internal literal = v<<1 | neg)
export class CNF {
  constructor(){
    this.nVars=0;
    this.capL=1<<20; this.litBuf=new Int32Array(this.capL); this.litLen=0;
    this.capC=1<<18; this.cStart=new Int32Array(this.capC); this.cSize=new Int32Array(this.capC);
    this.nClauses=0; this.units=[]; this.empty=false;
  }
  newVar(){ return this.nVars++; }
  _ensureL(n){ if(n>this.capL){ let nc=this.capL; while(nc<n) nc*=2; const a=new Int32Array(nc); a.set(this.litBuf); this.litBuf=a; this.capL=nc; } }
  _ensureC(n){ if(n>this.capC){ let nc=this.capC; while(nc<n) nc*=2; const a=new Int32Array(nc); a.set(this.cStart); this.cStart=a; const b=new Int32Array(nc); b.set(this.cSize); this.cSize=b; this.capC=nc; } }
  add(lits){
    const n=lits.length;
    if(n===0){ this.empty=true; return; }
    if(n===1){ this.units.push(lits[0]); return; }
    this._ensureC(this.nClauses+1); this._ensureL(this.litLen+n);
    const ci=this.nClauses++;
    this.cStart[ci]=this.litLen; this.cSize[ci]=n;
    for(let i=0;i<n;i++) this.litBuf[this.litLen++]=lits[i];
  }
}

// factory helpers
export const pos=v=>v<<1;
export const neg=v=>(v<<1)|1;
export const negLit=l=>l^1;

export function solveSAT(cnf, opts={}){
  const nVars=cnf.nVars;
  if(cnf.empty) return {sat:false,val:null,conflicts:0};
  let litBuf=cnf.litBuf, cStart=cnf.cStart, cSize=cnf.cSize;
  let nClauses=cnf.nClauses, capL=cnf.capL, capC=cnf.capC, litLen=cnf.litLen;
  let wpos=new Int32Array(2*capC);
  let nextOcc=new Int32Array(2*capC);
  let prevOcc=new Int32Array(2*capC);
  let lbdArr=new Int32Array(capC);
  let learntFlag=new Uint8Array(capC);
  const head=new Int32Array(2*nVars); head.fill(-1);

  const ensureL=n=>{ if(n>capL){ let nc=capL; while(nc<n) nc*=2; const a=new Int32Array(nc); a.set(litBuf); litBuf=a; capL=nc; } };
  const ensureC=n=>{ if(n>capC){ let nc=capC; while(nc<n) nc*=2;
    const a=new Int32Array(nc); a.set(cStart); cStart=a;
    const b=new Int32Array(nc); b.set(cSize); cSize=b;
    const c=new Int32Array(2*nc); c.set(wpos); wpos=c;
    const d=new Int32Array(2*nc); d.set(nextOcc); nextOcc=d;
    const e=new Int32Array(2*nc); e.set(prevOcc); prevOcc=e;
    const f=new Int32Array(nc); f.set(lbdArr); lbdArr=f;
    const g=new Uint8Array(nc); g.set(learntFlag); learntFlag=g;
    capC=nc; } };
  const linkOcc=(occ,lit)=>{ nextOcc[occ]=head[lit]; prevOcc[occ]=-1; if(head[lit]>=0) prevOcc[head[lit]]=occ; head[lit]=occ; };
  const unlinkOcc=occ=>{ const lit=litBuf[wpos[occ]]; const p=prevOcc[occ], n=nextOcc[occ]; if(p===-1) head[lit]=n; else nextOcc[p]=n; if(n!==-1) prevOcc[n]=p; prevOcc[occ]=-1; nextOcc[occ]=-1; };

  // init watches for problem clauses
  for(let c=0;c<nClauses;c++){
    const sz=cSize[c];
    if(sz>=2){
      const s=cStart[c];
      wpos[2*c]=s; wpos[2*c+1]=s+1;
      linkOcc(2*c,litBuf[s]); linkOcc(2*c+1,litBuf[s+1]);
    }
  }

  const val=new Int8Array(nVars); val.fill(-1);
  const level=new Int32Array(nVars);
  const reason=new Int32Array(nVars); reason.fill(-1);
  const phase=new Int8Array(nVars); // desired value 0/1
  if(opts.phase) phase.set(opts.phase);
  const activity=new Float64Array(nVars);
  let trail=new Int32Array(Math.max(1024,nVars+16)); let trailSize=0; let qhead=0;
  let trailLim=[]; let decisionLevel=0;
  let varInc=1.0; const varDecay=0.95;

  // heap
  const heap=new Int32Array(nVars); let heapSize=0;
  const heapPos=new Int32Array(nVars); heapPos.fill(-1);
  const hswap=(i,j)=>{ const a=heap[i],b=heap[j]; heap[i]=b; heap[j]=a; heapPos[a]=j; heapPos[b]=i; };
  const hup=i=>{ while(i>0){ const p=(i-1)>>1; if(activity[heap[i]]<=activity[heap[p]]) break; hswap(i,p); i=p; } };
  const hdown=i=>{ for(;;){ let l=2*i+1; if(l>=heapSize) break; const r=l+1; let b=l; if(r<heapSize && activity[heap[r]]>activity[heap[l]]) b=r; if(activity[heap[b]]<=activity[heap[i]]) break; hswap(i,b); i=b; } };
  const hins=v=>{ if(heapPos[v]>=0) return; const i=heapSize++; heap[i]=v; heapPos[v]=i; hup(i); };
  const hpop=()=>{ const v=heap[0]; const last=heap[--heapSize]; heapPos[v]=-1; if(heapSize>0){ heap[0]=last; heapPos[last]=0; hdown(0); } return v; };
  for(let v=0;v<nVars;v++){ heap[heapSize++]=v; heapPos[v]=v; }
  for(let i=(heapSize>>1)-1;i>=0;i--) hdown(i);

  // cell-priority heap (only original grid variables)
  const nCells=opts.nCells??0;
  let cheap=null, cheapPos=null, cheapSize=0;
  const cswap=(i,j)=>{ const a=cheap[i],b=cheap[j]; cheap[i]=b; cheap[j]=a; cheapPos[a]=j; cheapPos[b]=i; };
  const cup=i=>{ while(i>0){ const p=(i-1)>>1; if(activity[cheap[i]]<=activity[cheap[p]]) break; cswap(i,p); i=p; } };
  const cdown=i=>{ for(;;){ let l=2*i+1; if(l>=cheapSize) break; const r=l+1; let b=l; if(r<cheapSize && activity[cheap[r]]>activity[cheap[l]]) b=r; if(activity[cheap[b]]<=activity[cheap[i]]) break; cswap(i,b); i=b; } };
  const cins=v=>{ if(cheapPos[v]>=0) return; const i=cheapSize++; cheap[i]=v; cheapPos[v]=i; cup(i); };
  const cpop=()=>{ const v=cheap[0]; const last=cheap[--cheapSize]; cheapPos[v]=-1; if(cheapSize>0){ cheap[0]=last; cheapPos[last]=0; cdown(0); } return v; };
  if(nCells>0){
    cheap=new Int32Array(nCells); cheapPos=new Int32Array(nVars); cheapPos.fill(-1);
    for(let v=0;v<nCells;v++){ cheap[cheapSize++]=v; cheapPos[v]=v; }
    for(let i=(cheapSize>>1)-1;i>=0;i--) cdown(i);
  }

  const litVal=l=>{ const v=l>>1, a=val[v]; if(a<0) return -1; return (l&1)?(1-a):a; };

  const growTrail=()=>{ const a=new Int32Array(trail.length*2); a.set(trail); trail=a; };
  const enqueue=(lit,rc)=>{
    const v=lit>>1, need=(lit&1)?0:1;
    if(val[v]>=0) return val[v]===need;
    val[v]=need; level[v]=decisionLevel; reason[v]=rc; phase[v]=need;
    if(trailSize>=trail.length) growTrail();
    trail[trailSize++]=lit;
    propagations++;
    return true;
  };
  const newDecisionLevel=()=>{ trailLim.push(trailSize); decisionLevel++; };
  const cancelUntil=lvl=>{
    if(decisionLevel<=lvl) return;
    const lim=trailLim[lvl];
    for(let i=trailSize-1;i>=lim;i--){
      const v=trail[i]>>1;
      val[v]=-1; reason[v]=-1;
      hins(v);
      if(v<nCells) cins(v);
    }
    trailSize=lim; qhead=lim;
    trailLim.length=lvl; decisionLevel=lvl;
  };

  const propagate=()=>{
    while(qhead<trailSize){
      const p=trail[qhead++];
      const falseLit=p^1;
      let occ=head[falseLit];
      let prev=-1;
      while(occ!==-1){
        const c=occ>>1, slot=occ&1, oSlot=slot^1;
        const otherPos=wpos[2*c+oSlot];
        const otherLit=litBuf[otherPos];
        const ov=litVal(otherLit);
        const next=nextOcc[occ];
        if(ov===1){ prev=occ; occ=next; continue; }
        const base=cStart[c], sz=cSize[c], wslotPos=wpos[2*c+slot];
        let found=-1;
        for(let k=base;k<base+sz;k++){
          if(k===wslotPos || k===otherPos) continue;
          const L2=litBuf[k];
          if(litVal(L2)!==0){ found=k; break; }
        }
        if(found!==-1){
          if(prev===-1) head[falseLit]=next; else nextOcc[prev]=next;
          if(next!==-1) prevOcc[next]=prev;
          wpos[2*c+slot]=found;
          linkOcc(occ,litBuf[found]);
          occ=next;
        } else {
          if(ov===0) return c;
          if(!enqueue(otherLit,c)) return c;
          prev=occ; occ=next;
        }
      }
    }
    return -1;
  };

  const seen=new Int32Array(nVars); let stamp=0;
  const vk=new Int32Array(nVars); let vkStamp=0;
  const lvlSeen=new Int32Array(nVars+1); let lbdStamp=0;
  const bump=v=>{ activity[v]+=varInc; const hp=heapPos[v]; if(hp>=0) hup(hp); if(v<nCells){ const cp=cheapPos[v]; if(cp>=0) cup(cp); } };
  const learnBuf=new Int32Array(nVars+1);
  const mstack=new Int32Array(nVars+1);
  const redundant=vStart=>{
    vkStamp++;
    let sp=0; mstack[sp++]=vStart;
    while(sp>0){
      const v=mstack[--sp];
      const c=reason[v];
      const st=cStart[c], sz=cSize[c];
      for(let k=st;k<st+sz;k++){
        const r=litBuf[k], rv=r>>1;
        if(rv===v) continue;
        if(seen[rv]===stamp) continue;
        if(level[rv]===0) continue;
        if(vk[rv]===vkStamp) continue;
        vk[rv]=vkStamp;
        if(reason[rv]<0) return false;
        mstack[sp++]=rv;
      }
    }
    return true;
  };
  const minimize=ln=>{
    vkStamp++;
    let w=1;
    for(let i=1;i<ln;i++){
      const q=learnBuf[i], v=q>>1;
      if(reason[v]<0 || !redundant(v)) learnBuf[w++]=q;
    }
    return w;
  };
  let learnedLen=0;
  const analyze=confl=>{
    stamp++;
    let pathC=0, p=-1, idx=trailSize-1, c=confl, nNon=0;
    for(;;){
      const st=cStart[c], sz=cSize[c];
      for(let k=st;k<st+sz;k++){
        const q=litBuf[k];
        if(q===p) continue;
        const v=q>>1;
        if(seen[v]!==stamp && level[v]>0){
          seen[v]=stamp; bump(v);
          if(level[v]===decisionLevel) pathC++; else learnBuf[1+nNon++]=q;
        }
      }
      while(idx>=0 && seen[trail[idx]>>1]!==stamp) idx--;
      if(idx<0) break; // should not happen
      p=trail[idx]; idx--;
      seen[p>>1]=0;
      pathC--;
      if(pathC<=0) break;
      c=reason[p>>1];
      if(c<0) break; // safety
    }
    learnBuf[0]=p^1;
    learnedLen=minimize(1+nNon);
    let bt=0, maxI=1;
    for(let i=1;i<learnedLen;i++){
      const lv=level[learnBuf[i]>>1];
      if(lv>bt){ bt=lv; maxI=i; }
    }
    if(learnedLen>1 && maxI!==1){ const t=learnBuf[1]; learnBuf[1]=learnBuf[maxI]; learnBuf[maxI]=t; }
    return bt;
  };

  let learntCount=0, learntLits=0, propagations=0;
  const addLearned=n=>{
    learntCount++; learntLits+=n;
    ensureC(nClauses+1); ensureL(litLen+n);
    const ci=nClauses++;
    cStart[ci]=litLen; cSize[ci]=n; learntFlag[ci]=1;
    for(let i=0;i<n;i++) litBuf[litLen++]=learnBuf[i];
    lbdStamp++;
    let lbd=0;
    for(let i=0;i<n;i++){ const lv=level[learnBuf[i]>>1]; if(lvlSeen[lv]!==lbdStamp){ lvlSeen[lv]=lbdStamp; lbd++; } }
    lbdArr[ci]=lbd;
    const s=cStart[ci];
    wpos[2*ci]=s; wpos[2*ci+1]=s+1;
    linkOcc(2*ci,litBuf[s]); linkOcc(2*ci+1,litBuf[s+1]);
    return ci;
  };
  const isLocked=c=>{
    const st=cStart[c], sz=cSize[c];
    for(let k=st;k<st+sz;k++){ const v=litBuf[k]>>1; if(val[v]>=0 && reason[v]===c) return true; }
    return false;
  };
  const reduceDB=()=>{
    const cand=[];
    for(let c=0;c<nClauses;c++){
      if(!learntFlag[c] || cSize[c]<=2 || lbdArr[c]<=2) continue;
      cand.push(c);
    }
    if(cand.length<200) return;
    cand.sort((a,b)=>(lbdArr[b]-lbdArr[a])||(cSize[b]-cSize[a]));
    const remove=Math.floor(cand.length*(opts.reduceFrac??0.5));
    for(let i=0;i<remove;i++){
      const c=cand[i];
      if(isLocked(c)) continue;
      unlinkOcc(2*c); unlinkOcc(2*c+1);
      cSize[c]=0; lbdArr[c]=0x3fffffff;
    }
  };

  // seed units
  for(let i=0;i<cnf.units.length;i++){
    if(!enqueue(cnf.units[i],-1)) return {sat:false,val,conflicts:0};
  }
  let confl=propagate();
  if(confl!==-1) return {sat:false,val,conflicts:0};

  let probeUnits=0;
  if(opts.probeCells>0){
    const pdl=opts.probeDeadline??Infinity;
    const lim=Math.min(opts.probeCells, nVars);
    let stop=false;
    for(let v=0;v<lim && !stop;v++){
      if(val[v]>=0) continue;
      for(let s=0;s<2;s++){
        if(Date.now()>pdl){ stop=true; break; }
        const lit=(v<<1)|s;
        newDecisionLevel();
        enqueue(lit,-1);
        const c=propagate();
        if(c!==-1){
          cancelUntil(0);
          probeUnits++;
          if(!enqueue(lit^1,-1)) return {sat:false,val,conflicts:0};
          if(propagate()!==-1) return {sat:false,val,conflicts:0};
        } else {
          cancelUntil(0);
        }
      }
    }
  }

  if(opts.verbose) console.log("probeUnits",probeUnits);
  let conflicts=0, sinceRestart=0;
  const baseLimit=opts.restartBase??32;
  let restartIdx=0;
  const luby=i=>{ let k=1; while((1<<k)-1<i) k++; if(i===(1<<k)-1) return 1<<(k-1); return luby(i-(1<<(k-1))+1); };
  let restartLimit=baseLimit;
  const invDecay=1/varDecay;
  const maxConf=opts.maxConflicts??Infinity;
  const t0=opts.deadline??Infinity;
  let nextReduce=opts.firstReduce??2000;

  let rs=(opts.seed??123456789)>>>0||1;
  const rnd=()=>{ rs^=rs<<13; rs^=rs>>>17; rs^=rs<<5; return (rs>>>0)/4294967296; };
  const rephasePeriod=opts.rephasePeriod??0;
  const rephaseMode=opts.rephase??'rand';
  let nextRephase=rephasePeriod;
  const rephaseSet=()=>{
    for(let v=0;v<nVars;v++){
      if(rephaseMode==='rand') phase[v]=rnd()<0.5?1:0;
      else if(rephaseMode==='false') phase[v]=0;
      else if(rephaseMode==='true') phase[v]=1;
      else if(rephaseMode==='inv') phase[v]^=1;
    }
  };

  // Glucose-style LBD restart policy (optionally alternating or switching to Luby).
  const switchPolicy=opts.restartPolicy==='switch';
  const hybrid=opts.restartPolicy==='hybrid' || switchPolicy;
  const lbdPolicy=opts.restartPolicy==='lbd' || hybrid;
  let hybridMode=0, hybridCounter=0;
  const hybridPeriod=opts.hybridPeriod??6000;
  const switchAt=opts.switchAt??30000;
  const lbdWindowN=50;
  const lbdRing=new Int32Array(lbdWindowN);
  let lbdRingSize=0, lbdRingPos=0, lbdRingSum=0, lbdGlobalSum=0;
  const pushLBD=l=>{
    lbdGlobalSum+=l;
    if(lbdRingSize===lbdWindowN){ lbdRingSum-=lbdRing[lbdRingPos]; lbdRing[lbdRingPos]=l; lbdRingSum+=l; lbdRingPos=(lbdRingPos+1)%lbdWindowN; }
    else { lbdRing[lbdRingPos]=l; lbdRingSum+=l; lbdRingPos=(lbdRingPos+1)%lbdWindowN; lbdRingSize++; }
  };
  const lbdRestart=()=>{
    if(lbdRingSize<Math.min(50,lbdWindowN)) return false;
    const recent=lbdRingSum/lbdRingSize;
    const global=lbdGlobalSum/(conflicts||1);
    return recent>global*(opts.lbdK??1.25);
  };
  const clearLBD=()=>{ lbdRingSize=0; lbdRingPos=0; lbdRingSum=0; };
  const lbdMin=opts.lbdMin??100;
  const lbdMax=opts.lbdMax??5000;

  for(;;){
    if(rephasePeriod && conflicts>=nextRephase){ rephaseSet(); nextRephase=conflicts+rephasePeriod; }
    if(conflicts>=nextReduce){ reduceDB(); nextReduce=conflicts+(opts.reduceInterval??3000); }
    confl=propagate();
    if(confl!==-1){
      conflicts++; sinceRestart++;
      if(conflicts>maxConf) return {sat:false,val,conflicts,timeout:true,learntCount,learntLits,propagations,nClauses};
      if((conflicts&1023)===0 && Date.now()>t0) return {sat:false,val,conflicts,timeout:true,learntCount,learntLits,propagations,nClauses};
      if(decisionLevel===0) return {sat:false,val,conflicts,learntCount,learntLits,propagations,nClauses};
      const bt=analyze(confl);
      cancelUntil(bt);
      varInc*=invDecay;
      if(learnedLen===1){ enqueue(learnBuf[0],-1); continue; }
      const ci=addLearned(learnedLen);
      enqueue(learnBuf[0],ci);
      if(lbdPolicy){
        let lbdNow=!hybrid;
        if(hybrid){
          if(switchPolicy){
            if(hybridMode===0 && conflicts>=switchAt){ hybridMode=1; sinceRestart=0; clearLBD(); }
            lbdNow=hybridMode===1;
          } else {
            lbdNow=hybridMode===0;
          }
        }
        pushLBD(lbdArr[ci]);
        if(hybrid && !switchPolicy){
          hybridCounter++;
          if(hybridCounter>=hybridPeriod){
            hybridCounter=0; hybridMode^=1; sinceRestart=0; clearLBD();
            if(hybridMode===1){ restartIdx=0; restartLimit=baseLimit; }
            lbdNow=hybridMode===0;
          }
        }
        if(lbdNow){
          if(sinceRestart>=lbdMin && (lbdRestart() || sinceRestart>=lbdMax)){
            cancelUntil(0); sinceRestart=0; clearLBD();
          }
        } else if(!switchPolicy && sinceRestart>=restartLimit){
          cancelUntil(0); sinceRestart=0; restartIdx++;
          restartLimit=(opts.luby===false)?Math.min(restartLimit*1.5,200000)|0:baseLimit*luby(restartIdx);
        }
      }
      continue;
    }
    if((!lbdPolicy || (switchPolicy && hybridMode===0)) && sinceRestart>=restartLimit){
      cancelUntil(0); sinceRestart=0;
      restartIdx++;
      restartLimit=(opts.luby===false)?Math.min(restartLimit*1.5,200000)|0:baseLimit*luby(restartIdx);
      continue;
    }
    let v=-1;
    if(opts.randomFrac && rnd()<opts.randomFrac){
      for(let t=0;t<16;t++){ const u=(rnd()*nVars)|0; if(val[u]<0){ v=u; break; } }
    }
    if(v===-1 && cheapSize>0){ while(cheapSize>0){ const u=cpop(); if(val[u]<0){ v=u; break; } } }
    if(v===-1){ while(heapSize>0){ const u=hpop(); if(val[u]<0){ v=u; break; } } }
    if(v===-1) return {sat:true,val,conflicts,learntCount,learntLits,propagations,nClauses};
    newDecisionLevel();
    const lit=(v<<1)|(phase[v]===1?0:1);
    enqueue(lit,-1);
  }
}


