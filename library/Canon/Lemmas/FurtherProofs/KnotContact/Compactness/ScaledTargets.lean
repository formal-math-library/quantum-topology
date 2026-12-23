/-
Repeated scalings of targets.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SameTargets

/-!
# Scalings of targets

Scalings of targets compose, and the areas of a scaled target are those of the target at the scaled
vectors.

## Main results

* `KnotContact.Compactness.Target.scale_scale`, `KnotContact.Compactness.Target.area_scale`.
-/

open Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact.Compactness.Target

variable {T : Target} {c : ℝ}

/-- Scalings compose. -/
theorem scale_scale (T : Target) (c d : ℝ) : (T.scale c).scale d = T.scale (c * d) := by
  have h (a b : ℝ) : (fibreScaling a).comp (fibreScaling b) = fibreScaling (a * b) :=
    ContinuousLinearMap.ext fun v => scaleFibre_scaleFibre a b v
  refine congrArg₂ Target.mk (funext fun x => ?_) (funext fun x => ?_)
  · show (fibreScaling d⁻¹).comp (((fibreScaling c⁻¹).comp ((T.acs _).comp _)).comp _) =
      (fibreScaling (c * d)⁻¹).comp ((T.acs _).comp _)
    rw [scaleFibre_scaleFibre, ← h c d, mul_inv_rev, ← h d⁻¹ c⁻¹]
    rfl
  · show d * (c * T.weight _) = c * d * T.weight _
    rw [scaleFibre_scaleFibre]
    ring

theorem scale_one (T : Target) : T.scale 1 = T := by
  have h : fibreScaling 1 = ContinuousLinearMap.id ℝ Phase :=
    ContinuousLinearMap.ext fun v => by simp [fibreScaling]
  refine congrArg₂ Target.mk (funext fun x => ?_) (funext fun x => ?_)
  · simp [h, scaleFibre]
  · simp [scaleFibre]

/-- The areas of a scaled target. -/
theorem area_scale {x : Phase} (hT : DifferentiableAt ℝ T.weight (scaleFibre c x))
    (v w : Phase) : (T.scale c).area x v w =
      T.area (scaleFibre c x) (fibreScaling c v) (fibreScaling c w) := by
  have h1 : fderiv ℝ (T.scale c).weight x =
      c • (fderiv ℝ T.weight (scaleFibre c x)).comp (fibreScaling c) :=
    ((hT.hasFDerivAt.comp x (fibreScaling c).hasFDerivAt).const_mul c).fderiv
  rw [area, area, h1]
  simp only [Target.scale, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    fibreScaling_apply, scaleFibre, liouvillePairing, real_inner_smul_left]
  ring

end KnotContact.Compactness.Target
