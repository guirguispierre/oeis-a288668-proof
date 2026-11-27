# A Lean proof of the OEIS A288668 length conjecture

This project contains a machine-checked Lean 4 proof of the conjectured length recurrence for the string iteration in OEIS A288665/A288668.

Start with `00` and repeatedly apply the left-to-right non-overlapping replacements

```text
00 -> 0110
10 -> 000
```

with unmatched characters carried through unchanged, as in the OEIS Mathematica `StringReplace` program. The lengths begin

```text
2, 4, 5, 8, 13, 18, 29, ...
```

The main theorem proves that if `L(n)` is the length of the `n`-th iterate, then

```text
L(0) = 2, L(1) = 4, L(2) = 5
L(n+3) = L(n+1) + 2*L(n)
```

which is the length sequence conjectured in A288668.

Build with Lean toolchain `leanprover/lean4:v4.36.0`:

```bash
lake build
./.lake/build/bin/oeis-a288668-lean
```

The proof uses no mathlib, no `sorry`, and no project-specific axioms.
