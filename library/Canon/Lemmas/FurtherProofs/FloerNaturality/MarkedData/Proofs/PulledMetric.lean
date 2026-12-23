/-
The metric of data on a marked surface, read on the surface.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.PulledData
import Canon.Lemmas.FurtherProofs.FloerNaturality.Summand.SameAreaBound

/-!
# The metric of data carried back

Data on a marked surface are carried back to the surface with their area form.  So they keep their
area constant, and the metric at a vector is multiplied by the determinant of the marking in
holomorphic coordinates.

## Main results

* `FurtherProofs.FloerNaturality.inner_pulledData_of_eventuallyEq`: the metric.
* `FurtherProofs.FloerNaturality.hasAreaBound_pulledData`: the area constant.
-/

open Set Function FloerAnalysis FloerAnalysis.Stab HeegaardFloer Filter
open FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology ComplexConjugate NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} (X : MarkedSurface D.Surface) (A : AnalyticData (markedDiagram D X))
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {φ : Y → Y} {e : Y → D.Surface}
  {e' : Y → X.Carrier} {y : Y}

/-- The metric of data carried back, in a holomorphic coordinate: the marking is the map `φ` in
this coordinate, and the determinant of its derivative appears. -/
theorem inner_pulledData_of_eventuallyEq (he : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e y)
    (he' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e' (φ y)) (hφ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ y)
    (h : X.map ∘ e =ᶠ[𝓝 y] e' ∘ φ) (v w : ℂ) :
    (pulledData X A).metric.inner (e y) (Stab.planeDeriv e y v) (Stab.planeDeriv e y w) =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ y : ℂ →L[ℝ] ℂ).det *
        A.metric.inner (e' (φ y)) (Stab.planeDeriv e' (φ y) v) (Stab.planeDeriv e' (φ y) w) := by
  set E : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e y
  set E' : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e' (φ y)
  set B : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ y
  set H : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map (e y)
  have hEI : E (Complex.I * w) = Complex.I * E w := ModuliTransport.mfderiv_real_smul_I he w
  have hEI' : E' (Complex.I * w) = Complex.I * E' w := ModuliTransport.mfderiv_real_smul_I he' w
  have hcomp : H.comp E = E'.comp B :=
    (mfderiv_comp y (X.map.mdifferentiable (by simp) _)
      (mdifferentiableAt_real_of_complex he)).symm.trans
      (h.mfderiv_eq.trans (mfderiv_comp y (mdifferentiableAt_real_of_complex he') hφ))
  have h1 : metricAt A.metric (X.map (e y)) (Complex.I * H (E v)) (H (E (Complex.I * w))) =
      metricAt (pulledData X A).metric (e y) (Complex.I * E v) (E (Complex.I * w)) :=
    inner_metric_pulledData X A (e y) _ _
  rw [show X.map (e y) = e' (φ y) from h.self_of_nhds,
    show H (E v) = E' (B v) from DFunLike.congr_fun hcomp v,
    show H (E (Complex.I * w)) = E' (B (Complex.I * w)) from DFunLike.congr_fun hcomp _,
    inner_I_mul_eq A.isInvariantI_metric, MOV.im_conj_mul_apply E', MOV.im_conj_mul_apply B] at h1
  have h2 : metricAt A.metric (e' (φ y)) (E' v) (E' w) =
      metricAt A.metric (e' (φ y)) 1 1 * (E'.det * (conj v * (Complex.I * w)).im) := by
    refine (A.isInvariantI_metric (e' (φ y)) (E' v) (E' w)).symm.trans ?_
    rw [← hEI', ← MOV.im_conj_mul_apply E']
    exact inner_I_mul_eq A.isInvariantI_metric _ _ _
  refine ((pulledData X A).isInvariantI_metric (e y) (E v) (E w)).symm.trans ?_
  rw [← hEI]
  refine h1.symm.trans (Eq.trans ?_ (congrArg (B.det * ·) h2.symm))
  ring

/-- The area constant of data carried back is that of the data. -/
theorem hasAreaBound_pulledData {K : ℝ≥0} (h : HasAreaBound A.metric K) :
    HasAreaBound (pulledData X A).metric K := by
  refine hasAreaBound_of_diffeomorph A.isInvariantI_metric (pulledData X A).isInvariantI_metric
    X.map.symm (fun x v w => ?_) h
  have hinv : ∀ u : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map (X.map.symm x)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map.symm x u)) = u :=
    ModuliTransport.mfderiv_mfderiv_symm X.map x
  have h1 := inner_metric_pulledData X A (X.map.symm x)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map.symm x v) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map.symm x w)
  rw [hinv, hinv] at h1
  refine h1.symm.trans ?_
  show metricAt A.metric (X.map (X.map.symm x)) _ _ = metricAt A.metric x _ _
  rw [X.map.apply_symm_apply]

end FurtherProofs.FloerNaturality

end
