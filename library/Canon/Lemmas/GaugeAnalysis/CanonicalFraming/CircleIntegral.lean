/-
Integrals over the circle of functions that are smooth on an open band of the cylinder.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Integrals over the circle

For a function that is continuously differentiable on a band `I × ℝ` the integral over
`0 ≤ t ≤ 1` is differentiated under the integral sign, and a field of this kind has the two
partial derivatives with symmetric second derivatives.

## Main results

* `GaugeAnalysis.hasDerivAt_circleIntegral`, `continuousOn_circleIntegral`.
* `GaugeAnalysis.hasDerivAt_band_fst`, `hasDerivAt_band_snd`.
-/

open scoped ContDiff Topology
open Set Filter MeasureTheory

noncomputable section

namespace GaugeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ} {G : ℝ × ℝ → E}

/-- The partial derivative along the axis. -/
theorem hasDerivAt_band_fst (hI : IsOpen I) (hG : ContDiffOn ℝ 1 G (I ×ˢ univ)) {s : ℝ} (hs : s ∈ I)
    (t : ℝ) : HasDerivAt (fun x => G (x, t)) (fderiv ℝ G (s, t) (1, 0)) s :=
  ((hG.contDiffAt ((hI.prod isOpen_univ).mem_nhds (mk_mem_prod hs (mem_univ t)))).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt (f := fun x => (x, t)) s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))

/-- The partial derivative along the circle. -/
theorem hasDerivAt_band_snd (hI : IsOpen I) (hG : ContDiffOn ℝ 1 G (I ×ˢ univ)) {s : ℝ} (hs : s ∈ I)
    (t : ℝ) : HasDerivAt (fun x => G (s, x)) (fderiv ℝ G (s, t) (0, 1)) t :=
  ((hG.contDiffAt ((hI.prod isOpen_univ).mem_nhds (mk_mem_prod hs (mem_univ t)))).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt (f := fun x => (s, x)) t
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))

/-- On a band the partial derivatives are continuous. -/
theorem continuousOn_band_fderiv (hI : IsOpen I) (hG : ContDiffOn ℝ 1 G (I ×ˢ univ))
    (w : ℝ × ℝ) : ContinuousOn (fun q => fderiv ℝ G q w) (I ×ˢ univ) :=
  (hG.continuousOn_fderiv_of_isOpen (hI.prod isOpen_univ) le_rfl).clm_apply continuousOn_const

omit [NormedSpace ℝ E] in
/-- A continuous function on a band is continuous on each circle. -/
theorem continuous_band_right (hG : ContinuousOn G (I ×ˢ univ)) {s : ℝ} (hs : s ∈ I) :
    Continuous fun t => G (s, t) :=
  hG.comp_continuous (Continuous.prodMk_right s) fun t => mk_mem_prod hs (mem_univ t)

/-- The integral over the circle is differentiated under the integral sign. -/
theorem hasDerivAt_circleIntegral (hI : IsOpen I) (hG : ContDiffOn ℝ 1 G (I ×ˢ univ)) {s : ℝ}
    (hs : s ∈ I) :
    HasDerivAt (fun x => ∫ t in (0 : ℝ)..1, G (x, t))
      (∫ t in (0 : ℝ)..1, fderiv ℝ G (s, t) (1, 0)) s := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hI s hs
  have hsub : Metric.closedBall s (r / 2) ⊆ I :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  have hd := continuousOn_band_fderiv hI hG (1, 0)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall s (r / 2)).prod isCompact_Icc).exists_bound_of_continuousOn
    (hd.mono (prod_mono hsub (subset_univ (Icc (0 : ℝ) 1))))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x t => G (x, t)) (F' := fun x t => fderiv ℝ G (x, t) (1, 0)) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds s (half_pos hr)) ?_
    ((continuous_band_right hG.continuousOn hs).intervalIntegrable _ _)
    (continuous_band_right hd hs).aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
  · filter_upwards [Metric.closedBall_mem_nhds s (half_pos hr)] with x hx
    exact (continuous_band_right hG.continuousOn (hsub hx)).aestronglyMeasurable
  · refine Eventually.of_forall fun t ht x hx => hC (x, t) ⟨hx, ?_⟩
    rw [uIoc_of_le zero_le_one] at ht
    exact Ioc_subset_Icc_self ht
  · exact Eventually.of_forall fun t _ x hx => hasDerivAt_band_fst hI hG (hsub hx) t

/-- The integral over the circle is continuous. -/
theorem continuousOn_circleIntegral (hI : IsOpen I) (hG : ContDiffOn ℝ 1 G (I ×ˢ univ)) :
    ContinuousOn (fun x => ∫ t in (0 : ℝ)..1, G (x, t)) I := fun _ hx =>
  (hasDerivAt_circleIntegral hI hG hx).continuousAt.continuousWithinAt

end GaugeAnalysis

end
