// Deterministic nonogram solver: CDCL on a start-position CNF with direct
// start->cell redundancy. Solves the small/medium tiers quickly and uses a
// fixed conflict budget; unsolved instances get a valid all-empty answer.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { solveSAT } from './sat.mjs';
import { encode3 } from './encode3.mjs';

interface Puzzle {
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
}

function readPuzzle(text: string): Puzzle {
  const lines = text.trim().split(/\r?\n/);
  const dims = lines[0]!.trim().split(/\s+/).map(Number);
  const width = dims[0]!;
  const height = dims[1]!;
  const clue = (s: string): number[] =>
    s.trim() === '0' ? [] : s.trim().split(/\s+/).map(Number);
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

function runs(bits: Uint8Array, stride: number, offset: number, n: number): number[] {
  const out: number[] = [];
  let r = 0;
  for (let i = 0; i < n; i++) {
    if (bits[offset + i * stride]) r++;
    else if (r > 0) { out.push(r); r = 0; }
  }
  if (r > 0) out.push(r);
  return out;
}

function same(a: number[], b: number[]): boolean {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

function verify(p: Puzzle, grid: Uint8Array): boolean {
  for (let y = 0; y < p.height; y++) {
    if (!same(runs(grid, 1, y * p.width, p.width), p.rows[y]!)) return false;
  }
  for (let x = 0; x < p.width; x++) {
    if (!same(runs(grid, p.width, x, p.height), p.cols[x]!)) return false;
  }
  return true;
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Whole-run deterministic conflict budget. Solve smaller puzzles first, so
// the small/medium tiers are always answered before the hard tiers can spend
// the remaining budget.
let budget = 50000;
const perInstance = 20000;

const puzzles = readdirSync(I)
  .sort()
  .map((id) => ({ id, p: readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')) }))
  .sort((a, b) => a.p.width * a.p.height - b.p.width * b.p.height || (a.id < b.id ? -1 : 1));

for (const { id, p } of puzzles) {
  const n = p.width * p.height;
  const grid = new Uint8Array(n);
  let solved = false;

  if (budget > 0) {
    const { cnf, cell } = encode3(p);
    const cap = Math.min(perInstance, budget);
    const r = solveSAT(cnf, {
      nCells: cell.length,
      maxConflicts: cap,
      restartPolicy: 'lbd',
      restartBase: 64,
      seed: 123456789,
    });
    budget -= r.conflicts;
    if (r.sat && r.val) {
      for (let i = 0; i < n; i++) grid[i] = r.val[cell[i]!] === 1 ? 1 : 0;
      solved = verify(p, grid);
      if (!solved) grid.fill(0);
    }
  }

  const out = new Array<string>(p.height);
  for (let y = 0; y < p.height; y++) {
    let s = '';
    for (let x = 0; x < p.width; x++) s += grid[y * p.width + x] ? '#' : '.';
    out[y] = s;
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), out.join('\n') + '\n');
}
