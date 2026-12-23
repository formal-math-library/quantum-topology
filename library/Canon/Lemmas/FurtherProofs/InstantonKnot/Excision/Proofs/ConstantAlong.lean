/-
Maps to the circle which are constant along the cuts of an excision.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.CrossConstant
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Excision

/-!
# Maps which are constant along the cuts

Two manifolds are cut along one surface and glued crosswise.  Maps to the circle which agree off the
cuts are made constant along the collars of the surface, and still agree.

## Main result

* `FurtherProofs.InstantonKnot.Excision.Fits.exists_constant_along`
-/

open scoped Manifold ContDiff
open Set Topology
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace Excision

variable {A P B : Marked} {E : Excision A P B} {θ₁ : A.Y → ℂ} {θ₂ : P.Y → ℂ} {θ : B.Y → ℂ}

/-- **Maps which agree off the cuts** are homotopic to maps which agree and are constant along the
collars. -/
theorem Fits.exists_constant_along (h : E.Fits θ₁ θ₂ θ) (h₁ : IsCircleMap θ₁) (h₂ : IsCircleMap θ₂)
    (h₀ : IsCircleMap θ) (c : ℝ) :
    ∃ (θ₁' : A.Y → ℂ) (θ₂' : P.Y → ℂ) (θ' : B.Y → ℂ) (p : E.S → ℂ), IsCircleMap θ₁' ∧
      IsCircleMap θ₂' ∧ IsCircleMap θ' ∧ SameClassOn univ θ₁ θ₁' ∧ SameClassOn univ θ₂ θ₂' ∧
      SameClassOn univ θ θ' ∧
      (∀ s x, |x| ≤ c → θ₁' (E.left (s, x)) = p s ∧ θ₂' (E.right (s, x)) = p s) ∧
      (∀ y, θ' (E.glue (.inl y)) = θ₁' y) ∧ ∀ y, θ' (E.glue (.inr y)) = θ₂' y := by
  have := E.connectedSpace
  have : CompactSpace E.S := by
    have h1 : (fun s => E.left (s, 0)) '' univ = {y | E.dualLeft y = 1} := by
      rw [image_univ]
      exact ext fun y => (E.isDual_left.eq_one_iff y).symm
    refine ⟨(E.isCrossGluing.isOpenEmbedding_left.isInducing.comp
      (isEmbedding_prodMkLeft (0 : ℝ)).isInducing).isCompact_iff.2 ?_⟩
    exact h1 ▸ (isClosed_eq E.isDual_left.continuous continuous_const).isCompact
  obtain ⟨κ, p, hκ, hκ', hp, h1', h2', h0'⟩ :=
    E.isCrossGluing.exists_constant_along h₁ h₂ h₀ h.left h.right c
  exact ⟨_, _, _, p, ⟨hκ.contMDiff.comp .inl, fun y => hκ.norm_eq_one _⟩,
    ⟨hκ.contMDiff.comp .inr, fun y => hκ.norm_eq_one _⟩, hκ', h1', h2', h0', hp,
    fun y => by simp, fun y => by simp⟩

end Excision

end FurtherProofs.InstantonKnot
