/-
The parity of the intersection with a closed curve.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Slide.Proofs.PeriodicDiscs
import Canon.Lemmas.FurtherProofs.FloerNaturality.LoopClasses.Proofs.CirclePairing

/-!
# The parity of the intersection with a closed curve

The surface of a diagram has an integral intersection form on the classes of closed curves.  Modulo
two it gives the parity of the intersection with a closed curve, which is additive.

## Main definitions

* `FurtherProofs.FloerNaturality.circlePairing`: the intersection form.
* `FurtherProofs.FloerNaturality.loopParity`: the parity.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Bruschlinsky
open FloerTheory FloerTheory.AbsoluteGrading FloerTheory.GradingAgreement
open FloerAnalysis.Isotopy (isDiagramFamily_lower)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram} (hk : E.k = 1)

include hk in
/-- The surface of a diagram has an integral intersection form. -/
theorem exists_circlePairing_diagram :
    ∃ Q : (H1 E.Surface →ₗ[ℤ] ℤ) →ₗ[ℤ] (H1 E.Surface →ₗ[ℤ] ℤ) →ₗ[ℤ] ℤ, (∀ L, Q L L = 0) ∧
      ∀ γ δ (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ)
        (hδ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ),
        (∀ s t, γ s = δ t → crossingSign γ δ s t ≠ 0) →
          Q (degree (circleMap hγ)) (degree (circleMap hδ)) = algebraicIntersection γ δ := by
  have := E.isOfType.compactSpace
  have hS : _root_.Surface.IsOfType E.Surface E.d 0 0 :=
    (by have := E.d_add_one; omega : E.genus = E.d) ▸ E.isOfType
  exact exists_circlePairing hS (isAttachingFamily_of_isDiagramFamily hk (isDiagramFamily_lower E)
    ⟨0, by omega⟩)

/-- **The intersection form** on the closed curves of the surface of a diagram. -/
def circlePairing : (H1 E.Surface →ₗ[ℤ] ℤ) →ₗ[ℤ] (H1 E.Surface →ₗ[ℤ] ℤ) →ₗ[ℤ] ℤ :=
  (exists_circlePairing_diagram hk).choose

/-- The form is alternating. -/
theorem circlePairing_self (L : H1 E.Surface →ₗ[ℤ] ℤ) : circlePairing hk L L = 0 :=
  (exists_circlePairing_diagram hk).choose_spec.1 L

/-- **The form on two circles** that cross is their intersection number. -/
theorem circlePairing_degree {γ δ : Circle → E.Surface}
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ)
    (hδ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ)
    (h : ∀ s t, γ s = δ t → crossingSign γ δ s t ≠ 0) :
    circlePairing hk (degree (circleMap hγ)) (degree (circleMap hδ)) = algebraicIntersection γ δ :=
  (exists_circlePairing_diagram hk).choose_spec.2 γ δ hγ hδ h

/-- **The parity** of the intersection with a closed curve. -/
def loopParity : (H1 E.Surface →ₗ[ℤ] ℤ) →+ (H1 E.Surface →ₗ[ℤ] ℤ) →+ ZMod 2 where
  toFun L := (Int.castAddHom (ZMod 2)).comp (circlePairing hk L).toAddMonoidHom
  map_zero' := by ext; simp
  map_add' L M := by ext; simp

end FurtherProofs.FloerNaturality

end
