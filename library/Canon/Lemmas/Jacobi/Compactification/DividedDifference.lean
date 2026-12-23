/-
Divided differences of smooth maps.
-/
import Canon.Lemmas.Analysis.ParametricInterval
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Divided differences

The increments of a smooth map are the values of a smooth family of linear maps on the increments
of the argument, and a map smooth near a point is there the restriction of a smooth one.

## Main results

* `Jacobi.Compactification.exists_dividedDifference`
* `Jacobi.Compactification.exists_contDiff_eqOn_nhds`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Jacobi.Compactification

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The increments of a smooth map are given by a smooth family of linear maps. -/
theorem exists_dividedDifference {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ∃ H : E × E → E →L[ℝ] F, ContDiff ℝ ∞ H ∧ (∀ x y, H (x, y) (x - y) = f x - f y) ∧
      ∀ x, H (x, x) = fderiv ℝ f x := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  refine ⟨fun q => ∫ r in (0 : ℝ)..1, fderiv ℝ f (q.2 + r • (q.1 - q.2)), ?_, fun x y => ?_,
    fun x => by simp⟩
  · refine contDiffOn_univ.1 (ParametricInterval.contDiffOn_integral isOpen_univ
      (f := fun q : (E × E) × ℝ => fderiv ℝ f (q.1.2 + q.2 • (q.1.1 - q.1.2))) ?_)
    exact (hd.comp (by fun_prop)).contDiffOn
  · have hline : ∀ r : ℝ, HasDerivAt (fun r => f (y + r • (x - y)))
        (fderiv ℝ f (y + r • (x - y)) (x - y)) r := fun r => by
      refine ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt r ?_
      simpa using ((hasDerivAt_id r).smul_const (x - y)).const_add y
    have hc : Continuous fun r : ℝ => fderiv ℝ f (y + r • (x - y)) :=
      hd.continuous.comp (by fun_prop)
    rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hline r)
        ((hc.clm_apply continuous_const).intervalIntegrable _ _)]
    simp

omit [CompleteSpace F] in
/-- A map smooth on a neighbourhood of a point is near it the restriction of a smooth map. -/
theorem exists_contDiff_eqOn_nhds {f : E → F} {U : Set E} (hU : IsOpen U) {q : E} (hq : q ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) :
    ∃ (f' : E → F) (U' : Set E), IsOpen U' ∧ q ∈ U' ∧ U' ⊆ U ∧ ContDiff ℝ ∞ f' ∧ EqOn f' f U' := by
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hq)
  let b : ContDiffBump q := ⟨r / 4, r / 2, by linarith, by linarith⟩
  refine ⟨fun x => b x • f x, Metric.ball q (r / 4), Metric.isOpen_ball,
    Metric.mem_ball_self (by linarith), (Metric.ball_subset_ball (by linarith)).trans
      (Metric.ball_subset_closedBall.trans hrU), ?_, fun x hx => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ U
    · exact b.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
    · refine contDiffAt_const (c := (0 : F)) |>.congr_of_eventuallyEq ?_
      have hx' : x ∉ tsupport b := by
        rw [b.tsupport_eq]
        exact fun h => hx (hrU (Metric.closedBall_subset_closedBall (show r / 2 ≤ r by linarith) h))
      refine eventually_of_mem ((isClosed_tsupport b).isOpen_compl.mem_nhds hx') fun y hy => ?_
      simp [image_eq_zero_of_notMem_tsupport hy]
  · simp only
    rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), one_smul]

end Jacobi.Compactification
