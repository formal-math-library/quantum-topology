/-
The summands of the series of the state integrals, in the variable `x`.
-/
import Canon.Lemmas.FurtherTheory.KnotResurgence.FiveTwoDescendant

/-!
# The summands of the series of the state integrals

A deformed sum with one index and one factor has at `x = e^ε` the summands of the two series of the
state integral: those of `F_{A,B,k}(q, x)` when the slope of the factor is `0`, and the terms
`g_n(x, q)`, times `q^(k n) x^k`, when it is `1`.

## Main results

* `QDifference.DeformedSum.summand_nahmSum`: the series `F_{A,B,k}(q, x)`.
* `QDifference.DeformedSum.summand_stateIntegralSum`: the terms `g_n(x, q)`.
-/

open Complex FurtherTheory.FiveTwoDescendant

namespace QDifference.DeformedSum

/-- The deformed sum of the series `F_{A,B,k}(q, x)`, with `x = e^ε`: its factor has slope `0`. -/
abbrev nahmSum (A B : ℤ) : DeformedSum where
  s := 1
  coeff := 1
  quad := ![![0, 1], ![0, A]]
  lin := 0
  const := 0
  sign := ![0, A]
  weight := ![0, 1]
  factors := [{ form := ![0, 1], shift := 0, slope := 0, power := B }]

/-- The exponent of the nome is `A n(n+1)/2 + k n`. -/
theorem exponent_nahmSum (A B k : ℤ) (n : ℕ) :
    (nahmSum A B).exponent ((nahmSum A B).index k ![n]) =
      A * ((n : ℤ) * (n + 1) / 2) + k * n := by
  simp [exponent, index, Fin.sum_univ_succ, show Finset.Ioi (0 : Fin (1 + 1)) = {1} by decide]

/-- **The summand of `F_{A,B,k}(q, x)`** at `x = e^ε` is
`(-1)^(A n) q^(A n(n+1)/2 + k n) / (q; q)ₙ^B xⁿ`. -/
theorem summand_nahmSum (A B k : ℤ) (n : ℕ) {q x ε : ℂ} (hx : exp ε = x) :
    (nahmSum A B).summand q ε ((nahmSum A B).index k ![n]) =
      (-1) ^ (A * n) * q ^ (A * ((n : ℤ) * (n + 1) / 2) + k * n) /
        (∏ i ∈ Finset.range n, (1 - q ^ (i + 1))) ^ B * x ^ n := by
  rw [summand, exponent_nahmSum, ← hx, ← exp_nat_mul]
  simp [Factor.value, index, Fin.sum_univ_succ, div_eq_mul_inv, mul_comm ε]
  ring

/-- **The summand of the series of the state integral** at `x = e^ε` is the term
`g_n(x, q) = (-x)^(A n) q^(A n(n+1)/2) / (q x; q)ₙ^B`, times `q^(k n) x^k`. -/
theorem summand_stateIntegralSum (A B k : ℤ) (n : ℕ) {q x ε : ℂ} (hq : q ≠ 0) (hx : exp ε = x) :
    (stateIntegralSum A B).summand q ε ((stateIntegralSum A B).index k ![n]) =
      (-x) ^ (A * n) * q ^ (A * ((n : ℤ) * (n + 1) / 2)) /
        (∏ i ∈ Finset.range n, (1 - q * x * q ^ i)) ^ B * (q ^ (k * n) * x ^ k) := by
  have h : exp (ε * (k + A * n)) = x ^ k * x ^ (A * n) := by
    rw [← hx, ← exp_int_mul, ← exp_int_mul, ← exp_add]
    push_cast
    ring_nf
  have hp : ∀ i : ℕ, 1 - q ^ (i + 1) * x = 1 - q * x * q ^ i := fun i => by ring
  have he : (stateIntegralSum A B).exponent ((stateIntegralSum A B).index k ![n]) =
      A * ((n : ℤ) * (n + 1) / 2) + k * n := exponent_nahmSum A B k n
  have hn : (-x) ^ (A * (n : ℤ)) = (-1) ^ (A * (n : ℤ)) * x ^ (A * (n : ℤ)) := by
    rw [← mul_zpow, neg_one_mul]
  rw [summand, he, zpow_add₀ hq, hn]
  simp [Factor.value, index, Fin.sum_univ_succ, hx, h, hp, div_eq_mul_inv]
  ring

end QDifference.DeformedSum
