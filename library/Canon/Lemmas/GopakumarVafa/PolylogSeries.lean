import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.ZetaValues

/-!
# The polylogarithms `Li_{-k}(e^{-t})` at positive `t`

## Main results

* `GopakumarVafa.hasDerivAt_expSum`: differentiating lowers the index of the polylogarithm.
* `GopakumarVafa.expSum_neg_one`: the logarithmic case.
* `GopakumarVafa.continuousOn_expSum`: continuity up to `t = 0` from the index `2` on.
-/

noncomputable section

open Real Set Filter
open scoped Topology

namespace GopakumarVafa

/-- `∑_{d ≥ 1} d ^ k e ^ (-d t)`, that is `Li_{-k}(e^{-t})`, written over `d = n + 1`. -/
def expSum (k : ℤ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, ((n : ℝ) + 1) ^ k * exp (-((n : ℝ) + 1) * t)

/-- The terms of `expSum k t` are summable at every positive `t`. -/
theorem summable_expSum (k : ℤ) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ => ((n : ℝ) + 1) ^ k * exp (-((n : ℝ) + 1) * t) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul k.natAbs ht)
  refine h.of_nonneg_of_le (fun n => by positivity) fun n => ?_
  push_cast
  rw [show -((n : ℝ) + 1) * t = -t * ((n : ℝ) + 1) by ring]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  rw [← zpow_natCast]
  exact zpow_le_zpow_right₀ (by linarith [n.cast_nonneg (α := ℝ)]) Int.le_natAbs

/-- Differentiation in `t` raises `k` by one and changes the sign. -/
theorem hasDerivAt_expSum (k : ℤ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (expSum k) (-expSum (k + 1) t) t := by
  rw [expSum, ← tsum_neg]
  change HasDerivAt (fun z => ∑' n : ℕ, ((n : ℝ) + 1) ^ k * exp (-((n : ℝ) + 1) * z)) _ t
  refine hasDerivAt_tsum_of_isPreconnected (t := Ioi (t / 2))
    (g := fun (n : ℕ) (z : ℝ) => ((n : ℝ) + 1) ^ k * exp (-((n : ℝ) + 1) * z))
    (g' := fun (n : ℕ) (z : ℝ) => -(((n : ℝ) + 1) ^ (k + 1) * exp (-((n : ℝ) + 1) * z)))
    (summable_expSum (k + 1) (half_pos ht)) isOpen_Ioi isPreconnected_Ioi
    (fun n y _ => ?_) (fun n y hy => ?_) (mem_Ioi.2 (half_lt_self ht)) (summable_expSum k ht)
    (mem_Ioi.2 (half_lt_self ht))
  · refine (((hasDerivAt_id y).const_mul (-((n : ℝ) + 1))).exp.const_mul
      (((n : ℝ) + 1) ^ k)).congr_deriv ?_
    rw [zpow_add_one₀ (by positivity), id]
    ring
  · rw [norm_neg, norm_mul, norm_of_nonneg (zpow_nonneg (by positivity) _), norm_of_nonneg
      (exp_pos _).le]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (zpow_nonneg (by positivity) _)
    have := mem_Ioi.1 hy
    nlinarith [n.cast_nonneg (α := ℝ)]

/-- The iterated derivatives of `expSum k` at positive arguments. -/
theorem iteratedDeriv_expSum (k : ℤ) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv m (expSum k) t = (-1) ^ m * expSum (k + m) t := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    have h : iteratedDeriv m (expSum k) =ᶠ[𝓝 t] fun y => (-1) ^ m * expSum (k + m) y := by
      filter_upwards [Ioi_mem_nhds ht] with y hy using ih hy
    rw [iteratedDeriv_succ, h.deriv_eq, ((hasDerivAt_expSum _ ht).const_mul _).deriv]
    push_cast
    rw [pow_succ, ← add_assoc]
    ring

/-- `∑ e^{-dt} / d = -log (1 - e^{-t})`. -/
theorem expSum_neg_one {t : ℝ} (ht : 0 < t) : expSum (-1) t = -log (1 - exp (-t)) := by
  have h : |exp (-t)| < 1 := by
    rw [abs_of_pos (exp_pos _)]
    exact exp_lt_one_iff.2 (neg_lt_zero.2 ht)
  rw [expSum, ← (hasSum_pow_div_log_of_abs_lt_one h).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [← exp_nat_mul, zpow_neg_one, div_eq_inv_mul]
  push_cast
  ring_nf

/-- For `k ≤ -2` the series is continuous up to `t = 0`. -/
theorem continuousOn_expSum {k : ℤ} (hk : k ≤ -2) : ContinuousOn (expSum k) (Ici 0) := by
  have h : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
    exact_mod_cast (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (le_refl 2))
  refine continuousOn_tsum (fun n => by fun_prop) h fun n x hx => ?_
  have hx : 0 ≤ x := hx
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
  rw [norm_mul, norm_of_nonneg (zpow_nonneg (by positivity) _), norm_of_nonneg (exp_pos _).le]
  calc ((n : ℝ) + 1) ^ k * exp (-((n : ℝ) + 1) * x)
      ≤ ((n : ℝ) + 1) ^ k * 1 := by
        gcongr
        exact exp_le_one_iff.2 (by nlinarith)
    _ ≤ ((n : ℝ) + 1) ^ (-2 : ℤ) := by rw [mul_one]; exact zpow_le_zpow_right₀ hn hk
    _ = 1 / ((n : ℝ) + 1) ^ 2 := by rw [zpow_neg, one_div]; norm_cast

/-- At `t = 0` and `k = -2` the series is `ζ(2) = π ^ 2 / 6`. -/
theorem expSum_neg_two_zero : expSum (-2) 0 = π ^ 2 / 6 := by
  have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_zero, sub_zero] at h
  rw [expSum, ← h.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [mul_zero, exp_zero, mul_one, zpow_neg, one_div]
  norm_cast

end GopakumarVafa
