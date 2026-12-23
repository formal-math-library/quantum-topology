/-
The first descendant q-series of the knot 5₂ as a deformed sum.
-/
import Canon.KnotResurgence.QDifference
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The series `H⁺₀` of the knot `5₂`

For integers `A`, `B` the deformed sum `stateIntegralSum A B` has, at `ε = 0`, the summand
`(-1)^(A n) q^(A n (n + 1) / 2 + k n) / (q; q)ₙ^B`, the coefficient of `xⁿ` in the series
`F_{A,B,k}` of the state integral.  For `(A, B) = (2, 3)` its sum `hZero q m` satisfies the
equation `y m - 3 y (m + 1) + (3 - q^(2 + m)) y (m + 2) - y (m + 3) = 0` of the knot `5₂`, and at
`m = -1` it begins `1 + q + 3 q² + 6 q³ + 11 q⁴ + 18 q⁵`.

## Main results

* `FurtherTheory.FiveTwoDescendant.summand_stateIntegralSum_exp`: the summand, a term of the series
  of the state integral.
* `FurtherTheory.FiveTwoDescendant.isSolution_hZero`: the equation of `5₂`.
* `FurtherTheory.FiveTwoDescendant.isBigO_hZero_sub`: the coefficients up to `q⁵` at `m = -1`.
-/

noncomputable section

open Filter QDifference LaurentPolynomial Asymptotics

open scoped Topology

namespace FurtherTheory.FiveTwoDescendant

/-- The deformed sum of the series `F_{A,B,k}`. -/
abbrev stateIntegralSum (A B : ℤ) : DeformedSum where
  s := 1
  coeff := 1
  quad := ![![0, 1], ![0, A]]
  lin := 0
  const := 0
  sign := ![0, A]
  weight := ![1, A]
  factors := [{ form := ![0, 1], shift := 0, slope := 1, power := B }]

/-- The summand `q^(n(n+1) + m n) / (q; q)ₙ³`. -/
def term (q : ℂ) (m : ℤ) (n : ℕ) : ℂ :=
  q ^ ((n : ℤ) * (n + 1) + m * n) / (∏ i ∈ Finset.range n, (1 - q ^ (i + 1))) ^ 3

/-- The series `H⁺₀ m`. -/
def hZero (q : ℂ) (m : ℤ) : ℂ := ∑' n, term q m n

/-- The equation `y m - 3 y (m + 1) + (3 - q^(2 + m)) y (m + 2) - y (m + 3) = 0`. -/
def equation : Fin (3 + 1) → ℤ[T;T⁻¹][T;T⁻¹] := ![1, -3, 3 - C (T 2) * T 1, -1]

variable {q : ℂ}

/-- In the unit disc no factor of a finite product vanishes. -/
theorem one_sub_pow_ne_zero (hq : ‖q‖ < 1) (n : ℕ) : 1 - q ^ (n + 1) ≠ 0 := fun h => by
  have := congrArg (‖·‖) (sub_eq_zero.1 h)
  simp only [norm_one, norm_pow] at this
  exact (pow_lt_one₀ (norm_nonneg q) hq n.succ_ne_zero).ne' this

open Complex in
/-- **The terms of the series of the state integral**: with `x = e^ε` the summand is `x^k` times
`(-x)^(A n) q^(A n (n + 1) / 2 + k n) / (q x; q)ₙ^B`. -/
theorem summand_stateIntegralSum_exp (q ε : ℂ) (A B k : ℤ) (n : ℕ) :
    (stateIntegralSum A B).summand q ε ((stateIntegralSum A B).index k ![n]) =
      exp ε ^ k * ((-exp ε) ^ (A * n) * q ^ (A * ((n : ℤ) * (n + 1) / 2) + k * n) /
        (∏ i ∈ Finset.range n, (1 - q ^ (i + 1) * exp ε)) ^ B) := by
  have hexp : (stateIntegralSum A B).exponent ((stateIntegralSum A B).index k ![n]) =
      A * ((n : ℤ) * (n + 1) / 2) + k * n := by
    simp [DeformedSum.exponent, DeformedSum.index, stateIntegralSum, Fin.sum_univ_succ,
      show Finset.Ioi (0 : Fin (1 + 1)) = {1} by decide]
  have he : exp (ε * (k + A * n)) = exp ε ^ k * exp ε ^ (A * n) := by
    rw [← exp_int_mul, ← exp_int_mul, ← exp_add]
    push_cast
    ring_nf
  rw [DeformedSum.summand, hexp, neg_eq_neg_one_mul (exp ε), mul_zpow]
  simp [-neg_mul, -mul_neg, stateIntegralSum, Factor.value, DeformedSum.index, Fin.sum_univ_succ,
    div_eq_mul_inv, he]
  ring

/-- At `ε = 0` the summand has the finite product as denominator. -/
theorem summand_stateIntegralSum (q : ℂ) (A B k : ℤ) (n : ℕ) :
    (stateIntegralSum A B).summand q 0 ((stateIntegralSum A B).index k ![n]) =
      (-1) ^ (A * n) * q ^ (A * ((n : ℤ) * (n + 1) / 2) + k * n) /
        (∏ i ∈ Finset.range n, (1 - q ^ (i + 1))) ^ B := by
  simpa using summand_stateIntegralSum_exp q 0 A B k n

/-- The summand of `F_{2,3,k}` is that of `H⁺₀`. -/
theorem summand_two_three (q : ℂ) (k : ℤ) (n : ℕ) :
    (stateIntegralSum 2 3).summand q 0 ((stateIntegralSum 2 3).index k ![n]) = term q k n := by
  rw [summand_stateIntegralSum, term,
    Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_succ_self n))]
  simp [zpow_mul]

/-- Consecutive summands differ by `q^(2n+2+m) / (1 - q^(n+1))³`. -/
theorem term_succ (hq : q ≠ 0) (m : ℤ) (n : ℕ) :
    term q m (n + 1) = q ^ (2 * (n : ℤ) + 2 + m) / (1 - q ^ (n + 1)) ^ 3 * term q m n := by
  simp only [term, Finset.prod_range_succ, mul_pow]
  rw [div_mul_div_comm, ← zpow_add₀ hq, mul_comm ((1 - q ^ (n + 1)) ^ 3)]
  congr 2
  push_cast
  ring

/-- The summands at `m + l` and at `m` differ by `q^(l n)`. -/
theorem term_shift (hq : q ≠ 0) (m l : ℤ) (n : ℕ) :
    term q (m + l) n = q ^ (l * n) * term q m n := by
  simp only [term]
  rw [← mul_div_assoc, ← zpow_add₀ hq]
  ring_nf

/-- The series converges absolutely in the punctured unit disc. -/
theorem summable_term (hq : q ≠ 0) (hq' : ‖q‖ < 1) (m : ℤ) :
    Summable fun n => ‖term q m n‖ := by
  have h1 : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq'
  have h3 : Tendsto (fun n : ℕ => (1 - q ^ n * q) ^ 3) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub (h1.mul_const q) |>.pow 3
  have h4 := ((h1.pow 2).mul_const (q ^ (2 + m))).div h3 one_ne_zero
  have h := (tendsto_norm_zero.comp (by simpa using h4)).eventually
    (ge_mem_nhds (one_half_pos (α := ℝ)))
  refine summable_of_ratio_norm_eventually_le one_half_lt_one ?_
  filter_upwards [h] with n hn
  simp only [norm_norm, term_succ hq m n, norm_mul]
  refine mul_le_mul_of_nonneg_right (le_of_eq_of_le ?_ hn) (norm_nonneg _)
  simp only [Function.comp_apply, Pi.div_apply, pow_succ, norm_div, norm_mul,
    show (2 : ℤ) * n + 2 + m = n + n + (2 + m) by ring, zpow_add₀ hq, zpow_natCast]
  simp [sq]

/-- The series satisfies the equation of the knot `5₂`. -/
theorem recurrence (hq : q ≠ 0) (hq' : ‖q‖ < 1) (m : ℤ) :
    hZero q m - 3 * hZero q (m + 1) + (3 - q ^ (2 + m)) * hZero q (m + 2) -
        hZero q (m + 3) = 0 := by
  have s : ∀ k, Summable (term q k) := fun k => (summable_term hq hq' k).of_norm
  set u : ℕ → ℂ := fun n =>
    term q m n - 3 * term q (m + 1) n + 3 * term q (m + 2) n - term q (m + 3) n with hu
  have su : Summable u :=
    (((s m).sub ((s _).mul_left 3)).add ((s _).mul_left 3)).sub (s _)
  have key : ∀ n, u (n + 1) = q ^ (2 + m) * term q (m + 2) n := fun n => by
    have hd := one_sub_pow_ne_zero hq' n
    simp only [hu, term_shift hq m, term_succ hq m n]
    rw [show (1 : ℤ) * ((n + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) by ring,
      show (2 : ℤ) * ((n + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ) by ring,
      show (3 : ℤ) * ((n + 1 : ℕ) : ℤ) =
        ((n + 1 : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ) by ring,
      show (2 : ℤ) * n + 2 + m = 2 * n + (2 + m) by ring]
    simp only [zpow_add₀ hq, zpow_natCast]
    field_simp
    ring
  have h0 : u 0 = 0 := by simp [hu, term]
  have e : ∑' n, u n = q ^ (2 + m) * hZero q (m + 2) := by
    rw [su.tsum_eq_zero_add, h0, zero_add, hZero, ← tsum_mul_left]
    exact tsum_congr key
  have e' : ∑' n, u n =
      hZero q m - 3 * hZero q (m + 1) + 3 * hZero q (m + 2) - hZero q (m + 3) := by
    rw [(((s m).sub ((s _).mul_left 3)).add ((s _).mul_left 3)).tsum_sub (s _),
      ((s m).sub ((s _).mul_left 3)).tsum_add ((s _).mul_left 3),
      (s m).tsum_sub ((s _).mul_left 3), tsum_mul_left, tsum_mul_left]
    rfl
  linear_combination e - e'

/-- **The equation of `5₂`**: the series solves it at every nome in the punctured unit disc. -/
theorem isSolution_hZero (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) :
    IsSolution equation q (hZero q) := fun m => by
  refine (Fin.sum_univ_four _).trans ?_
  have h := recurrence q.ne_zero hq m
  rw [zpow_add₀ q.ne_zero] at h
  simp [equation, coefficientAt, map_ofNat, zpow_ofNat]
  rw [zpow_ofNat] at h
  linear_combination h

/-- At `m = -1` the series begins `1 + q + 3 q² + 6 q³ + 11 q⁴ + 18 q⁵`. -/
theorem isBigO_hZero_sub :
    (fun q : ℂ => hZero q (-1) - (1 + q + 3 * q ^ 2 + 6 * q ^ 3 + 11 * q ^ 4 + 18 * q ^ 5))
      =O[𝓝[≠] 0] fun q => q ^ 6 := by
  set g : ℂ → ℂ := fun q => (21 - 35 * q + 15 * q ^ 2) / (1 - q) ^ 3 +
    (9 - 8 * q - 18 * q ^ 2 + 24 * q ^ 3 + 10 * q ^ 4 - 24 * q ^ 5 + 3 * q ^ 6 + 8 * q ^ 7
      - 3 * q ^ 8) / ((1 - q) ^ 3 * (1 - q ^ 2) ^ 3) with hg
  have small : ∀ᶠ q : ℂ in 𝓝[≠] 0, q ≠ 0 ∧ ‖q‖ ≤ 1 / 2 := eventually_mem_nhdsWithin.and
    (nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℂ) one_half_pos)) |>.mono
      fun q h => ⟨h.1, by simpa using h.2⟩
  have main : (fun q => q ^ 6 * g q) =O[𝓝[≠] (0 : ℂ)] fun q => q ^ 6 := by
    have hc : ContinuousAt g 0 := by
      refine ContinuousAt.add ?_ ?_ <;> exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
    simpa using (isBigO_refl (fun q : ℂ => q ^ 6) (𝓝[≠] 0)).mul
      ((hc.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ)
  have tail : (fun q : ℂ => ∑' n, term q (-1) (n + 3)) =O[𝓝[≠] 0] fun q => q ^ 6 := by
    refine IsBigO.of_bound 1024 ?_
    filter_upwards [small] with q ⟨hq, hq2⟩
    have hg' := hasSum_geometric_two.mul_left (512 * ‖q ^ 6‖)
    rw [mul_right_comm, show (512 : ℝ) * 2 = 1024 by norm_num] at hg'
    refine tsum_of_norm_bounded hg' fun n => ?_
    have hprod : (1 / 2 : ℝ) ^ (n + 3) ≤ ‖∏ i ∈ Finset.range (n + 3), (1 - q ^ (i + 1))‖ := by
      rw [norm_prod]
      refine le_of_eq_of_le (by simp) (Finset.prod_le_prod (f := fun _ => (1 / 2 : ℝ))
        (fun _ _ => by norm_num) fun i _ => ?_)
      have h := norm_sub_norm_le (1 : ℂ) (q ^ (i + 1))
      have h' : ‖q ^ (i + 1)‖ ≤ 1 / 2 := by
        rw [norm_pow]
        exact (pow_le_of_le_one (norm_nonneg q) (by linarith) i.succ_ne_zero).trans hq2
      rw [norm_one] at h
      linarith
    have e : (((n + 3 : ℕ) : ℤ) * (((n + 3 : ℕ) : ℤ) + 1) + -1 * ((n + 3 : ℕ) : ℤ)) =
        ((6 + (3 + 6 * n + n * n) : ℕ) : ℤ) := by
      push_cast
      ring
    rw [term, e, zpow_natCast, norm_div, norm_pow (∏ i ∈ _, _), pow_add, norm_mul]
    refine (div_le_div₀ (by positivity) le_rfl (by positivity)
      (pow_le_pow_left₀ (by positivity) hprod 3)).trans ?_
    rw [norm_pow q (3 + 6 * n + n * n)]
    have hb : ‖q‖ ^ (3 + 6 * n + n * n) ≤ (1 / 2 : ℝ) ^ (4 * n) :=
      (pow_le_pow_left₀ (norm_nonneg q) hq2 _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    refine (div_le_iff₀ (by positivity)).2 ?_
    refine (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq ?_
    rw [← pow_mul, show (n + 3) * 3 = 3 * n + 9 by ring, pow_add, show 4 * n = 3 * n + n by ring,
      pow_add]
    ring
  refine (main.add tail).congr' ?_ EventuallyEq.rfl
  filter_upwards [small] with q ⟨hq, hq2⟩
  have hq' : ‖q‖ < 1 := by linarith
  rw [hZero, ← ((summable_term hq hq' (-1)).of_norm.sum_add_tsum_nat_add 3)]
  have d1 : (1 : ℂ) - q ≠ 0 := by simpa using one_sub_pow_ne_zero hq' 0
  have d2 : (1 : ℂ) - q ^ 2 ≠ 0 := one_sub_pow_ne_zero hq' 1
  simp [hg, Finset.sum_range_succ, term, Finset.prod_range_succ, mul_pow, zpow_ofNat]
  field_simp
  ring

end FurtherTheory.FiveTwoDescendant

end
