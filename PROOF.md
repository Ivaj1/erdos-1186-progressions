# Erdős Problem 1186: fewer one-coloured progressions with 5, 6, 8 and 9 terms

δ_k is the largest constant such that every 2-colouring of {1,…,n} has at least (δ_k − o(1))n² one-coloured arithmetic progressions a, a+d, …, a+(k−1)d with d ≥ 1. There are n²/(2(k−1)) + O(n) progressions in all, so 2(k−1)δ_k is the least proportion of one-coloured ones. Problem 1186 asks for good bounds, or an asymptotic formula.

## Results

| k | new upper bound for the proportion | before (Lu and Peng for k = 5; Butler, Graham and Lu) | random colouring | new bound for δ_k |
|---|---|---|---|---|
| 5 | 1/44 | 1/38 | 1/16 | 1/352 |
| 6 | 1/226 | 1/140 | 1/32 | 1/2260 |
| 8 | 1/1642 | 1/1070 | 1/128 | 1/22988 |
| 9 | 1/5158 | 1/3390 | 1/256 | 1/82528 |

For k = 3 (117/2192, Parrilo, Robertson and Saracino), k = 4 (proportion 1/12, Lu and Peng), k = 7 (1/618) and k = 10 (1/11498) we have nothing better. These are upper bounds only; nothing is said about lower bounds or about the behaviour for large k.

## Proof

**Theorem 1** (in essence Theorem 4 of Butler, Graham and Lu)**.** Let c be a 2-colouring of the integers with period m, and let M be the number of pairs (a, d) of residues modulo m such that a, a+d, …, a+(k−1)d have the same colour. Then the proportion of one-coloured k-term progressions in {1,…,n} is at most M/m² + O(1/n). So δ_k ≤ M/(2(k−1)m²).

*Proof.* Whether (a, d) is one-coloured depends only on the residues of a and d. Fix a pair of residues and write a = mx + r, d = my + s with 0 ≤ r, s < m. If a + (k−1)d ≤ n, then x + (k−1)y ≤ N with N = ⌊n/m⌋. With K = k−1 the number of such pairs (x, y) of non-negative integers is Σ_y max(N+1−Ky, 0) ≤ (N+1+K)²/(2K).
(Induction on the number of terms with u = N+1: the sum for u is u plus the sum for u−K, and 2Ku + u² ≤ (u+K)².) So there are at most M(n/m + k)²/(2(k−1)) one-coloured progressions. ∎

If only the pairs with d ≡ 0 are one-coloured, then M = m and the proportion is at most 1/m + O(1/n). So the table follows from:

**Theorem 2.** For (k, m) = (5, 44), (6, 226), (8, 1642), (9, 5158) there is a 2-colouring of Z_m in which every progression a, a+d, …, a+(k−1)d with d ≢ 0 (mod m) has both colours.

The colourings are explicit. Write m = zp with p prime: 44 = 4·11, 226 = 2·113, 1642 = 2·821, 5158 = 2·2579. For x not divisible by p,

  c(x) = σ(x mod z)·(x/p), where (x/p) is the Legendre symbol, σ = (+, −) for z = 2 and σ = (+, −, −, +) for z = 4,

and the z multiples of p get suitable colours. All of them are written out in `colourings.txt` and in the Lean file. That they have the property is a finite check. `check.py` does it in two ways, and Lean's kernel does it with bit operations on the number whose binary digits are the colours.

## Remarks

- *Small further gain for k = 5.* Colourings with some nontrivial one-coloured progressions can be better: annealing from repeated copies of the colouring modulo 44 gave a colouring modulo 352 with M = 2612, so the proportion is at most 2612/352² < 1/47.4. It is in `colourings.txt` and checked by `check.py`, but not in Lean.
- *The colour of 0.* For residue colourings modulo a prime the colour of the class 0 is free, and repeating the colouring inside this class gives 1/(m+1) instead of 1/m (Butler, Graham and Lu). The numbers in the column "before" are of this form. In the four colourings here the colour of 0 is not free (changing it creates two one-coloured progressions), so we claim 1/m only.
- *Why these moduli.* A colouring of Z_m as in Theorem 2 gives a colouring of (k−1)m consecutive integers without one-coloured k-term progressions, so (k−1)m is smaller than the van der Waerden number W(k; 2). The known values W(5) = 178 (Stevens and Shantaram 1978) and W(6) = 1132 (Kouril and Paul 2008) show that m ≤ 44 and m ≤ 226 for k = 5 and 6, so no larger m is possible in Theorem 2 for these k. (The bound for the proportion can still be improved with M > m, as above.) For k = 8, 9 the moduli are those of the best known lower bounds W(8) > 7·1642 and W(9) > 8·5158.

## What was known, and what is new

- *The method is not new.* Lu and Peng (J. Combin. Theory Ser. A 119 (2012) 1048–1065, arXiv:1107.2888) introduced such periodic colourings of {1,…,n}, with proportion 1/12 for k = 4 and 1/38 for k = 5. Butler, Graham and Lu ("Unrolling residues to avoid progressions", arXiv:1209.2687) proved: if Z_m has a colouring with only trivial one-coloured k-term progressions, the proportion 1/m can be reached, and 1/(m+1) if the colour of 0 is free. That is Theorem 1 for M = m.
  Their table has the best m that they found with colourings by power residues: 11, 37, 139, 617, 1069, 3389, 11497, … for k = 4, …, 10, …. They ask for good colourings of Z_m beyond residues.
- *The colourings are not new either.* They are "zipped" quadratic residue colourings, a technique for lower bounds of van der Waerden numbers: M. Herwig, M. Heule, M. van Lambalgen and H. van Maaren, "A new method to construct lower bounds for van der Waerden numbers" (Electron. J. Combin. 14, 2007); J. Rabung and M. Lotts, "Improving the use of cyclic zippers in finding lower bounds for van der Waerden numbers" (Electron. J. Combin. 19(2), 2012, P35); residue colourings go back to Rabung 1979.
  The bounds W(5) > 4·44, W(6) > 5·226, W(8) > 7·1642, W(9) > 8·5158 are in the tables there. We found our copies with our own search and have not compared them with the colourings of those papers.
- *New, as far as we could find:* the observation that these colourings improve the bounds for δ_k, that is, the four bounds of the table; the bound with modulus 352; and the Lean proof.
