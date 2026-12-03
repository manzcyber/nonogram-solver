import { CNF, pos, neg } from './sat.mjs';

export function encodeLine3(cnf, cellVars, clue){
  const L=cellVars.length, k=clue.length;
  if(k===0){ for(let i=0;i<L;i++) cnf.add([neg(cellVars[i])]); return; }
  const suf=new Int32Array(k+1);
  for(let b=k-1;b>=0;b--) suf[b]=suf[b+1]+clue[b];
  const preGap=new Int32Array(k);
  { let acc=0; for(let b=0;b<k;b++){ preGap[b]=acc; acc+=clue[b]+1; } }

  const S=new Int32Array(k*L);
  for(let idx=0;idx<k*L;idx++) S[idx]=cnf.newVar();

  for(let b=0;b<k;b++){
    const base=b*L;
    for(let p=1;p<L;p++) cnf.add([neg(S[base+p]), pos(S[base+p-1])]);
  }
  for(let b=0;b<k-1;b++){
    const base=b*L, nb=(b+1)*L, cb=clue[b];
    if(cb+1<=L) cnf.add([pos(S[nb+cb])]);
    for(let p=1;p<=L;p++){
      const q=p+cb+1;
      if(q<=L) cnf.add([neg(S[base+p-1]), pos(S[nb+q-1])]);
      else cnf.add([neg(S[base+p-1])]);
    }
  }
  {
    const b=k-1, base=b*L, ub=L-clue[b];
    for(let p=ub+1;p<=L;p++) cnf.add([neg(S[base+p-1])]);
  }

  const y=new Int32Array(k*L); y.fill(-1);
  for(let b=0;b<k;b++){
    const cb=clue[b], base=b*L, Lb=preGap[b];
    const Ub=L-(suf[b]+(k-1-b));
    for(let i=0;i<L;i++){
      if(i<Lb) continue;
      const lo=i-cb+1;
      const low=lo>0?lo:0;
      if(Ub<low) continue;
      const yy=cnf.newVar(); y[base+i]=yy;
      cnf.add([neg(yy), neg(S[base+i])]);
      if(lo>=1) cnf.add([neg(yy), pos(S[base+(lo-1)])]);
      if(lo>=1) cnf.add([neg(S[base+(lo-1)]), pos(S[base+i]), pos(yy)]);
      else cnf.add([pos(S[base+i]), pos(yy)]);
      cnf.add([neg(yy), pos(cellVars[i])]);
    }
  }
  for(let i=0;i<L;i++){
    const lits=[neg(cellVars[i])];
    for(let b=0;b<k;b++){ const yy=y[b*L+i]; if(yy>=0) lits.push(pos(yy)); }
    cnf.add(lits);
  }

  // redundant direct start -> cells clauses
  for(let b=0;b<k;b++){
    const cb=clue[b], base=b*L;
    const maxP=L-cb;
    if(maxP<0) continue;
    // p=0: start=0 iff S[0]=false
    for(let i=0;i<cb && i<L;i++) cnf.add([pos(S[base]), pos(cellVars[i])]);
    // p>=1: start=p iff S[p-1] true and S[p] false
    for(let p=1;p<=maxP;p++){
      for(let i=p;i<p+cb && i<L;i++) cnf.add([neg(S[base+p-1]), pos(S[base+p]), pos(cellVars[i])]);
    }
  }
}

export function encode3(p){
  const W=p.width, H=p.height;
  const cnf=new CNF();
  const cell=new Int32Array(W*H);
  for(let i=0;i<W*H;i++) cell[i]=cnf.newVar();
  const rowBuf=new Array(W);
  for(let y=0;y<H;y++){ for(let x=0;x<W;x++) rowBuf[x]=cell[y*W+x]; encodeLine3(cnf,rowBuf,p.rows[y]); }
  const colBuf=new Array(H);
  for(let x=0;x<W;x++){ for(let y=0;y<H;y++) colBuf[y]=cell[y*W+x]; encodeLine3(cnf,colBuf,p.cols[x]); }
  return {cnf,cell};
}
