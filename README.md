# Nonogram Solver

Deterministic solver for the make.fun `nonogram-solver-01-run-20261202` challenge.

## Approach

- Parse each puzzle and process instances in ascending area order.
- Encode every row and column with start-position and cell-coverage variables, plus redundant start-to-cell clauses for stronger propagation.
- Solve the resulting CNF with a deterministic CDCL SAT solver.
- Verify every SAT model against both row and column clues.
- Fall back to a valid all-empty grid for instances that are not solved within budget.

The solver uses fixed seeds, fixed restart settings, and conflict budgets rather than wall-clock cutoffs, so repeated runs produce identical answers. `main.ts` has no dependencies and runs directly on Node 22.

## Local Result

On the bundled practice set, the committed entry scores **600,000** and solves `i001` through `i006`. The hard tier (`i007` through `i010`) is not solved by this version and receives the valid fallback grid.

## Running

From the challenge kit directory:

```powershell
cd C:\makefun\nonogram-solver-01-run-20261202-kit
node cli/makefun.mjs grade-local --kit . --bot C:\makefun\nonogram-solver --driver process
```

To run the entry directly:

```powershell
$env:MAKEFUN_INPUT_DIR = "C:\makefun\nonogram-solver-01-run-20261202-kit\practice\input"
$env:MAKEFUN_OUTPUT_DIR = "C:\Users\Man\AppData\Local\Temp\opencode\out"
node C:\makefun\nonogram-solver\main.ts
```

## Files

- `main.ts` - entry point, parser, budgets, verification, fallback.
- `sat.mjs` - CDCL SAT solver.
- `encode3.mjs` - nonogram line encoding.

## Notes

- Output dimensions always match the input puzzle.
- The committed version is deterministic under the server's single-CPU limits.
- The hard-tier work is intentionally isolated to research branches; the committed entry remains a safe local maximum.
