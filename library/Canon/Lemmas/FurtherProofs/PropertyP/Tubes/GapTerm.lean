/-
A function of the time with a short gap.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.StartTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.GapOperator

/-!
# Gaps

Terms of the connections on slices are switched off in a short interval of times.

## Main definition

* `FurtherProofs.PropertyP.gapCut a`: a function of the time which is one off the interval
  `(-a, a)` and vanishes in the middle.
-/

open Set MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

/-- A smooth function which is one off the interval `(-a, a)` and vanishes if `|t| ≤ a / 2`. -/
def gapCut (a t : ℝ) : ℝ := startCut (t / a) + startCut (-t / a)

theorem startCut_mem_Icc (t : ℝ) : startCut t ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

variable {a t : ℝ} (ha : 0 < a)
include ha

theorem gapCut_eq_zero (ht : |t| ≤ a / 2) : gapCut a t = 0 := by
  have h := abs_le.1 ht
  rw [gapCut, startCut_eq_zero, startCut_eq_zero, add_zero] <;> rw [div_le_iff₀ ha] <;> linarith

theorem isGap_gapCut : IsGap a (gapCut a) where
  memLp := by
    refine memLp_top_of_bound (C := 2) (Continuous.aestronglyMeasurable ?_) (.of_forall fun t => ?_)
    · unfold gapCut
      have := contDiff_startCut.continuous
      fun_prop
    · have h1 := startCut_mem_Icc (t / a)
      have h2 := startCut_mem_Icc (-t / a)
      rw [gapCut, Real.norm_eq_abs, abs_of_nonneg (add_nonneg h1.1 h2.1)]
      linarith [h1.2, h2.2]
  eq_one {t} ht := by
    rcases le_abs.1 ht with h | h
    · rw [gapCut, startCut_eq_one ((one_le_div ha).2 h), startCut_eq_zero, add_zero]
      exact (div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le).trans one_half_pos.le
    · rw [gapCut, startCut_eq_one ((one_le_div ha).2 h), startCut_eq_zero, zero_add]
      exact (div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le).trans one_half_pos.le
  abs_sub_le t := by
    have h1 := startCut_mem_Icc (t / a)
    have h2 := startCut_mem_Icc (-t / a)
    rw [gapCut, abs_le]
    constructor <;> linarith [h1.1, h2.1, h1.2, h2.2]

end FurtherProofs.PropertyP
