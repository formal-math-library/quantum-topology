/-
Integrals of the curvature over a slice.
-/
import Canon.Lemmas.Manifold.FrameHodge.Primitive
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.PhaseInvariants
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.Flux
import Canon.Lemmas.SeibergWitten.LargeField.VacuumCurvature

/-!
# Integrals of the curvature

The curvature of a pair on a slice does not change under gauge transformations. After integration by
parts its integral against a smooth one-form is an affine function of the pair, continuous in the
norm of `L²`. So these integrals are invariant functions.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.isInvariantFunction_curvature`
-/

open scoped Manifold ContDiff Matrix
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- **Integrals of the curvature** against a smooth one-form are invariant functions. -/
theorem SliceDatum.isInvariantFunction_curvature (D : SliceDatum) {η : D.Slice → Fin 3 → ℝ}
    (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η) :
    D.IsInvariantFunction fun x =>
      ∫ y, η y ⬝ᵥ starCurvature D.isLocalFrameOn D.field x.1 y ∂D.metric.volume := by
  have he := D.isLocalFrameOn
  have hdir := SeibergWitten.contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero
  have : IsFiniteMeasure D.metric.volume := SeibergWitten.isFiniteMeasure_frameVolume he
  refine ⟨fun hx hg => by
    rw [SeibergWitten.LargeField.starCurvature_gaugeField hdir (fun y =>
      SeibergWitten.dotProduct_direction_self he D.field (D.field_ne_zero y)) hg hx], ?_⟩
  have hS {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) :
      Integrable (fun y => η y ⬝ᵥ starCurvature he D.field x.1 y) D.metric.volume := by
    refine (hη.continuous.dotProduct (continuous_pi fun k => ?_)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
    exact ((contMDiff_starCurvature_family (P := ℝ) he hdir (z := fun _ => x)
      ⟨hx.1.comp contMDiff_snd, hx.2.comp contMDiff_snd⟩ k).comp
        (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id)).continuous
  have h0 : IsSmoothField (0 : MonopoleFloer.Field D.Slice) := ⟨contMDiff_const, contMDiff_const⟩
  have hc : IsSmoothFunctionFamily fun (_ : ℝ) y k => frameCurl he (fun i y => η y i) k y :=
    (Manifold.FrameHodge.contMDiff_frameCurl_pi he hη).comp contMDiff_snd
  obtain ⟨F, hF, h⟩ := ((IsPhaseFunction.form hc).add (.const (contDiff_const (c :=
    ∫ y, η y ⬝ᵥ starCurvature he D.field 0 y ∂D.metric.volume)))).exists_contDiff {0}
  let E : C(({0} : Set ℝ), ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ default
  refine ⟨fun w => F w default, E.contDiff.comp hF, fun x hx w hw =>
    Eq.trans ?_ (h x hx w hw default)⟩
  refine sub_eq_iff_eq_add.1 ((integral_sub (hS hx) (hS h0)).symm.trans
    ((integral_congr_ae (ae_of_all _ fun y => ?_)).trans
      (Manifold.FrameHodge.integral_sum_mul_frameCurl_comm he hη hx.1)))
  simp only [dotProduct, ← Finset.sum_sub_distrib, ← mul_sub, starCurvature_eq_frameCurl_sub,
    sub_sub_sub_cancel_right]
  simp [frameCurl, frameDeriv_fun_const]

end FurtherProofs.MonopoleKnot
