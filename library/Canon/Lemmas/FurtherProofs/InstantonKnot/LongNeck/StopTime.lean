/-
Changes of the time which stop.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Changes of the time which stop

A path which is to end is stopped by a smooth change of the time.

## Main definition

* `FurtherProofs.InstantonKnot.stopTime s d`: the times up to `s` are kept, those from `s + d` on
  are stopped at `s`.

## Main result

* `FurtherProofs.InstantonKnot.exists_abs_deriv_stopTime_le`: the velocity has one bound for all
  `s` and `d`.
-/

open scoped ContDiff
open Set

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A change of the time which stops: the times up to `s` are kept, those from `s + d` on go to
`s`. -/
def stopTime (s d t : ℝ) : ℝ := t - (t - s) * Real.smoothTransition ((t - s) / d)

/-- The change of the time is smooth. -/
theorem contDiff_stopTime (s d : ℝ) : ContDiff ℝ ∞ (stopTime s d) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => t - s := contDiff_id.sub contDiff_const
  exact contDiff_id.sub (h.mul (Real.smoothTransition.contDiff.comp (h.div_const d)))

variable {s d t : ℝ}

/-- The times up to `s` are kept. -/
theorem stopTime_of_le (hd : 0 < d) (h : t ≤ s) : stopTime s d t = t := by
  rw [stopTime, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le), mul_zero, sub_zero]

/-- The times from `s + d` on are stopped. -/
theorem stopTime_of_ge (hd : 0 < d) (h : s + d ≤ t) : stopTime s d t = s := by
  rw [stopTime, Real.smoothTransition.one_of_one_le ((one_le_div hd).2 (by linarith)), mul_one,
    sub_sub_cancel]

/-- The times from `s` on stay between `s` and `s + d`. -/
theorem stopTime_mem (hd : 0 < d) (h : s ≤ t) : stopTime s d t ∈ Icc s (s + d) := by
  rcases le_or_gt (s + d) t with h1 | h1
  · rw [stopTime_of_ge hd h1]
    exact ⟨le_rfl, by linarith⟩
  · have h3 := Real.smoothTransition.nonneg ((t - s) / d)
    have h4 := Real.smoothTransition.le_one ((t - s) / d)
    rw [stopTime]
    constructor <;> nlinarith

/-- The velocity of the changed time is bounded. -/
theorem exists_abs_deriv_stopTime_le : ∃ K : ℝ, 1 ≤ K ∧ ∀ s d t : ℝ, 0 < d →
    |deriv (stopTime s d) t| ≤ K := by
  have hσ : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hc : Continuous fun u : ℝ => u * deriv Real.smoothTransition u :=
    continuous_id.mul (hσ.continuous_deriv le_rfl)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hc.continuousOn
  have hK' (u : ℝ) : |u * deriv Real.smoothTransition u| ≤ |K| := by
    by_cases hu : u ∈ Icc (0 : ℝ) 1
    · exact (hK u hu).trans (le_abs_self K)
    · have h0 : deriv Real.smoothTransition u = 0 := by
        rcases not_and_or.1 hu with h | h
        · refine ((hasDerivAt_const u 0).congr_of_eventuallyEq ?_).deriv
          filter_upwards [gt_mem_nhds (not_le.1 h)] with v hv
          exact Real.smoothTransition.zero_of_nonpos hv.le
        · refine ((hasDerivAt_const u 1).congr_of_eventuallyEq ?_).deriv
          filter_upwards [lt_mem_nhds (not_le.1 h)] with v hv
          exact Real.smoothTransition.one_of_one_le hv.le
      rw [h0, mul_zero, abs_zero]
      exact abs_nonneg K
  refine ⟨2 + |K|, by linarith [abs_nonneg K], fun s d t hd => ?_⟩
  have h1 : HasDerivAt (fun t => (t - s) / d) (1 / d) t :=
    ((hasDerivAt_id t).sub_const s).div_const d
  have h2 := (hσ.differentiable one_ne_zero ((t - s) / d)).hasDerivAt.comp t h1
  have h3 : HasDerivAt (stopTime s d) _ t :=
    (hasDerivAt_id t).sub (((hasDerivAt_id t).sub_const s).mul h2)
  rw [h3.deriv]
  have h4 := Real.smoothTransition.nonneg ((t - s) / d)
  have h5 := Real.smoothTransition.le_one ((t - s) / d)
  have h6 := abs_le.1 (hK' ((t - s) / d))
  have h7 : (id t - s) * (deriv Real.smoothTransition ((t - s) / d) * (1 / d)) =
      (t - s) / d * deriv Real.smoothTransition ((t - s) / d) := by
    simp only [id]
    ring
  simp only [one_mul, h7]
  exact abs_le.2 ⟨by linarith [h6.2], by linarith [h6.1]⟩

end FurtherProofs.InstantonKnot
