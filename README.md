# Erdős Problem 1186: fewer one-coloured progressions with 5, 6, 8 and 9 terms

> **Correction, 22 December 2026: these bounds are not new records.** We found stronger earlier ones after publishing. For k = 5 and 6, Parczyk, Pokutta, Spiegel and Szabó (arXiv:2206.04036, section 5.5, as reported to us) and
> github.com/incrediblecrab/erdos-problems (results/erdos-1186, by 2 December 2026) use the same periods 44 and 226 with free residue classes and get the proportions 1/48 and 1/228 (δ₅ ≤ 1/384, δ₆ ≤ 1/2280);
> the second source also has 1/1644 for k = 8 (δ₈ ≤ 1/23016) and 1/5160 for k = 9 (δ₉ ≤ 1/82560). github.com/pandakingpunc/erdos-1186-search (November 2026) has our values for k = 5 and 6.
> What remains here is the Lean verification of slightly weaker bounds. The columns "new" and "before" of the table below are kept as first published and are out of date.

How small can the proportion of one-coloured k-term arithmetic progressions be in a 2-colouring of {1,…,n}, for large n?

| k | new upper bound | before | random colouring |
|---|---|---|---|
| 5 | 1/44 | 1/38 | 1/16 |
| 6 | 1/226 | 1/140 | 1/32 |
| 8 | 1/1642 | 1/1070 | 1/128 |
| 9 | 1/5158 | 1/3390 | 1/256 |

Neither the method nor the colourings nor their combination are new (see the correction above). The method (a periodic colouring whose period m has only trivial one-coloured progressions gives 1/m) is due to Lu and Peng and to Butler, Graham and Lu. The colourings are "zipped" quadratic residue colourings from the search for lower bounds of van der Waerden numbers (Herwig, Heule, van Lambalgen and van Maaren; Rabung and Lotts).
This is a **partial result**: upper bounds for four values of k. The column "before" is of the form 1/(m+1), the new one of the form 1/m; see PROOF.md.

- [PROOF.md](PROOF.md): statements, proof, and what was known.
- `lean/`: complete Lean 4 proof of the four bounds δ_5 ≤ 1/352, δ_6 ≤ 1/2260, δ_8 ≤ 1/22988, δ_9 ≤ 1/82528 for the constant δ of Formal Conjectures (Lean 4.37.1, Mathlib v4.37.1), no `sorry`, no `native_decide`, only the axioms propext, Classical.choice, Quot.sound. To check: `cd lean`, `lake exe cache get`, `lake build`.
- `python check.py` (standard library): checks all colourings.

Found, written and formalised by Claude (Anthropic) at the request of Ivaj. No human mathematician has checked it. Corrections are welcome in the issues.
