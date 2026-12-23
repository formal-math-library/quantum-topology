/-
Two cut-offs of the line with logarithmic growth of the energy.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Cut-offs

The function `(1 - δ / t)²`, continued by zero below `δ`, is continuously differentiable with
values between zero and one, and against its derivative the square of `t` is small like `δ`.  The
logarithm, bent to zero below one, is continuously differentiable with a derivative at most `1 / t`.

## Main definitions

* `FurtherProofs.BorderedCells.cutOff`: the first function.
* `FurtherProofs.BorderedCells.softLog`: the second one.

## Main results

* `FurtherProofs.BorderedCells.contDiff_cutOff`, `FurtherProofs.BorderedCells.contDiff_softLog`:
  they are continuously differentiable.
-/

open Set Filter Topology

noncomputable section

namespace FurtherProofs.BorderedCells

/-- The cut-off: zero up to `δ`, then `(1 - δ / t)²`. -/
def cutOff (δ t : ℝ) : ℝ :=
  (1 - δ / max t δ) ^ 2

/-- Its derivative. -/
def cutOffDeriv (δ t : ℝ) : ℝ :=
  2 * (1 - δ / max t δ) * (δ / max t δ ^ 2)

variable {δ : ℝ}

/-- The quotient in the cut-off is between zero and one. -/
theorem one_sub_div_max_mem (hδ : 0 < δ) (t : ℝ) : 1 - δ / max t δ ∈ Icc (0 : ℝ) 1 := by
  have h : δ / max t δ ≤ 1 := (div_le_one (lt_of_lt_of_le hδ (le_max_right _ _))).2 (le_max_right _ _)
  have h' : 0 ≤ δ / max t δ := div_nonneg hδ.le (hδ.le.trans (le_max_right _ _))
  constructor <;> linarith

/-- The cut-off is zero up to `δ`. -/
theorem cutOff_eq_zero (hδ : 0 < δ) {t : ℝ} (ht : t ≤ δ) : cutOff δ t = 0 := by
  rw [cutOff, max_eq_right ht, div_self hδ.ne', sub_self, zero_pow two_ne_zero]

/-- So is its derivative. -/
theorem cutOffDeriv_eq_zero (hδ : 0 < δ) {t : ℝ} (ht : t ≤ δ) : cutOffDeriv δ t = 0 := by
  rw [cutOffDeriv, max_eq_right ht, div_self hδ.ne', sub_self, mul_zero, zero_mul]

/-- The values are between zero and one. -/
theorem cutOff_mem (hδ : 0 < δ) (t : ℝ) : cutOff δ t ∈ Icc (0 : ℝ) 1 :=
  ⟨sq_nonneg _, pow_le_one₀ (one_sub_div_max_mem hδ t).1 (one_sub_div_max_mem hδ t).2⟩

/-- The derivative is not negative. -/
theorem cutOffDeriv_nonneg (hδ : 0 < δ) (t : ℝ) : 0 ≤ cutOffDeriv δ t :=
  mul_nonneg (mul_nonneg zero_le_two (one_sub_div_max_mem hδ t).1) (by positivity)

/-- The derivative of the cut-off is continuous. -/
theorem continuous_cutOffDeriv (hδ : 0 < δ) : Continuous (cutOffDeriv δ) := by
  have hm : ∀ t : ℝ, max t δ ≠ 0 := fun t => (lt_of_lt_of_le hδ (le_max_right _ _)).ne'
  have hc : Continuous fun t : ℝ => max t δ := continuous_id.max continuous_const
  exact (continuous_const.mul (continuous_const.sub (continuous_const.div hc hm))).mul
    (continuous_const.div (hc.pow 2) fun t => pow_ne_zero 2 (hm t))

/-- The derivative is as stated. -/
theorem hasDerivAt_cutOff (hδ : 0 < δ) (t : ℝ) : HasDerivAt (cutOff δ) (cutOffDeriv δ t) t := by
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := δ) (fun s hs => ?_) ?_
    (continuous_cutOffDeriv hδ).continuousAt t
  · rcases lt_or_gt_of_ne hs with h | h
    · rw [cutOffDeriv_eq_zero hδ h.le]
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
        ((eventually_lt_nhds h).mono fun r hr => cutOff_eq_zero hδ hr.le)
    · have hs0 : s ≠ 0 := (hδ.trans h).ne'
      have hd := (((hasDerivAt_const s δ).div (hasDerivAt_id s) hs0).const_sub 1).pow 2
      refine (hd.congr_of_eventuallyEq ((eventually_gt_nhds h).mono fun r hr => ?_)).congr_deriv ?_
      · simp [cutOff, max_eq_left hr.le]
      · simp only [cutOffDeriv, max_eq_left h.le, Pi.div_apply, id, Nat.add_one_sub_one, pow_one,
          Nat.cast_ofNat]
        field_simp
        ring
  · have hm : ∀ r : ℝ, max r δ ≠ 0 := fun r => (lt_of_lt_of_le hδ (le_max_right _ _)).ne'
    exact ((continuous_const.sub (continuous_const.div (continuous_id.max continuous_const)
      hm)).pow 2).continuousAt

/-- The cut-off is continuously differentiable. -/
theorem contDiff_cutOff (hδ : 0 < δ) : ContDiff ℝ 1 (cutOff δ) := by
  refine contDiff_one_iff_deriv.2 ⟨fun t => (hasDerivAt_cutOff hδ t).differentiableAt, ?_⟩
  rw [funext fun t => (hasDerivAt_cutOff hδ t).deriv]
  exact continuous_cutOffDeriv hδ

/-- The logarithm bent to zero below one. -/
def softLog (t : ℝ) : ℝ :=
  Real.log (max t 1) + 1 / max t 1 - 1

/-- Its derivative. -/
def softLogDeriv (t : ℝ) : ℝ :=
  1 / max t 1 - 1 / max t 1 ^ 2

/-- The logarithm so bent is zero below one. -/
theorem softLog_eq_zero {t : ℝ} (ht : t ≤ 1) : softLog t = 0 := by
  simp [softLog, max_eq_right ht]

/-- So is its derivative. -/
theorem softLogDeriv_eq_zero {t : ℝ} (ht : t ≤ 1) : softLogDeriv t = 0 := by
  simp [softLogDeriv, max_eq_right ht]

/-- It is at least the logarithm less one. -/
theorem log_sub_one_le_softLog {t : ℝ} (ht : 0 < t) : Real.log t - 1 ≤ softLog t := by
  have h1 : Real.log t ≤ Real.log (max t 1) := Real.log_le_log ht (le_max_left _ _)
  have h2 : 0 ≤ 1 / max t 1 := div_nonneg zero_le_one (zero_le_one.trans (le_max_right _ _))
  simp only [softLog]
  linarith

/-- The derivative is at most the inverse beyond one. -/
theorem abs_softLogDeriv_le {t : ℝ} (ht : 1 ≤ t) : |softLogDeriv t| ≤ 1 / t := by
  have h0 : 0 < t := one_pos.trans_le ht
  have h1 : 1 / t ^ 2 ≤ 1 / t := one_div_le_one_div_of_le h0 (by nlinarith)
  have h2 : 0 < 1 / t ^ 2 := by positivity
  rw [softLogDeriv, max_eq_left ht, abs_of_nonneg (by linarith)]
  linarith

/-- The derivative of the bent logarithm is continuous. -/
theorem continuous_softLogDeriv : Continuous softLogDeriv := by
  have hm : ∀ t : ℝ, max t 1 ≠ 0 := fun t => (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'
  have hc : Continuous fun t : ℝ => max t 1 := continuous_id.max continuous_const
  exact (continuous_const.div hc hm).sub
    (continuous_const.div (hc.pow 2) fun t => pow_ne_zero 2 (hm t))

/-- The derivative is as stated. -/
theorem hasDerivAt_softLog (t : ℝ) : HasDerivAt softLog (softLogDeriv t) t := by
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := 1) (fun s hs => ?_) ?_
    continuous_softLogDeriv.continuousAt t
  · rcases lt_or_gt_of_ne hs with h | h
    · rw [softLogDeriv_eq_zero h.le]
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
        ((eventually_lt_nhds h).mono fun r hr => softLog_eq_zero hr.le)
    · have hs0 : s ≠ 0 := (one_pos.trans h).ne'
      have hd := ((Real.hasDerivAt_log hs0).add
        ((hasDerivAt_const s (1 : ℝ)).div (hasDerivAt_id s) hs0)).sub_const 1
      refine (hd.congr_of_eventuallyEq ((eventually_gt_nhds h).mono fun r hr => ?_)).congr_deriv ?_
      · simp [softLog, max_eq_left hr.le]
      · simp only [softLogDeriv, max_eq_left h.le, id]
        field_simp
        ring
  · have hm : ∀ r : ℝ, max r 1 ≠ 0 := fun r => (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'
    have hc : Continuous fun t : ℝ => max t 1 := continuous_id.max continuous_const
    exact ((hc.log hm).add (continuous_const.div hc hm)).sub continuous_const |>.continuousAt

/-- The bent logarithm is continuously differentiable. -/
theorem contDiff_softLog : ContDiff ℝ 1 softLog := by
  refine contDiff_one_iff_deriv.2 ⟨fun t => (hasDerivAt_softLog t).differentiableAt, ?_⟩
  rw [funext fun t => (hasDerivAt_softLog t).deriv]
  exact continuous_softLogDeriv

end FurtherProofs.BorderedCells
