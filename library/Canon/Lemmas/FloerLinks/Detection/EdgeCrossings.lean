/-
Crossings of a level set with finitely many segments.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Crossings with segments

For almost every threshold a smooth function crosses each of finitely many segments at finitely
many inner points, with a derivative along the segment there.

## Main results

* `FloerLinks.Detection.exists_threshold`: a threshold with good crossings.
-/

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff

namespace FloerLinks.Detection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Finite ι]
  {g : E → ℝ} {U : Set E}

/-- The derivative along a segment. -/
theorem hasDerivAt_segment (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) {x v : E} {r : ℝ}
    (hr : x + r • v ∈ U) :
    HasDerivAt (fun r : ℝ => g (x + r • v)) (fderiv ℝ g (x + r • v) v) r := by
  refine ((hg.differentiableOn (by simp)).differentiableAt
    (hU.mem_nhds hr)).hasFDerivAt.comp_hasDerivAt r ?_
  simpa using ((hasDerivAt_id r).smul_const v).const_add x

/-- **Thresholds.** Arbitrarily small thresholds are crossed on all the segments at finitely many
inner points, with derivative along the segment. -/
theorem exists_threshold (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (x v : ι → E)
    (hseg : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, x i + r • v i ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ c, |c| < ε ∧ ∀ i, g (x i) ≠ c ∧ g (x i + v i) ≠ c ∧
      {r ∈ Icc (0 : ℝ) 1 | g (x i + r • v i) = c}.Finite ∧
      ∀ r ∈ Icc (0 : ℝ) 1, g (x i + r • v i) = c → fderiv ℝ g (x i + r • v i) (v i) ≠ 0 := by
  classical
  let crit : ι → Set ℝ := fun i => (fun r : ℝ => g (x i + r • v i)) ''
    {r ∈ Icc (0 : ℝ) 1 | fderiv ℝ g (x i + r • v i) (v i) = 0}
  have hnull : ∀ i, volume (crit i) = 0 := fun i => by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun r => ContinuousLinearMap.toSpanSingleton ℝ (fderiv ℝ g (x i + r • v i) (v i)))
      (fun r hr => (hasDerivAt_segment hU hg (hseg i r hr.1)).hasFDerivAt.hasFDerivWithinAt)
      fun r hr => ?_
    rw [hr.2, ContinuousLinearMap.det]
    simp
  have hbad : volume ((⋃ i, crit i) ∪ (range (fun i => g (x i)) ∪
      range fun i => g (x i + v i))) = 0 :=
    measure_union_null (measure_iUnion_null hnull)
      (measure_union_null ((finite_range _).measure_zero _) ((finite_range _).measure_zero _))
  obtain ⟨c, hc, hcb⟩ : (Ioo (-ε) ε \ ((⋃ i, crit i) ∪ (range (fun i => g (x i)) ∪
      range fun i => g (x i + v i)))).Nonempty := by
    refine nonempty_of_measure_ne_zero (μ := volume) ?_
    rw [measure_sdiff_null hbad, Real.volume_Ioo]
    simp
    linarith
  simp only [mem_union, mem_iUnion, mem_range, not_or, not_exists] at hcb
  refine ⟨c, abs_lt.2 hc, fun i => ?_⟩
  have hne : ∀ r ∈ Icc (0 : ℝ) 1, g (x i + r • v i) = c →
      fderiv ℝ g (x i + r • v i) (v i) ≠ 0 := fun r hr he h0 => hcb.1 i ⟨r, ⟨hr, h0⟩, he⟩
  refine ⟨hcb.2.1 i, hcb.2.2 i, ?_, hne⟩
  set S := {r ∈ Icc (0 : ℝ) 1 | g (x i + r • v i) = c} with hS
  have hcomp : IsCompact S := by
    refine isCompact_Icc.of_isClosed_subset ?_ (sep_subset _ _)
    have : ContinuousOn (fun r : ℝ => g (x i + r • v i)) (Icc 0 1) := fun r hr =>
      (hasDerivAt_segment hU hg (hseg i r hr)).continuousAt.continuousWithinAt
    exact this.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  refine hcomp.finite (isDiscrete_iff_nhdsNE.2 fun r hr => ?_)
  rw [inf_principal_eq_bot]
  filter_upwards [(hasDerivAt_segment hU hg (hseg i r hr.1)).eventually_ne (c := c)
    (hne r hr.1 hr.2)] with r' hr' hm
  exact hr' hm.2

end FloerLinks.Detection
