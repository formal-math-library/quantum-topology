import Canon.Lemmas.Hyperbolic.CoordinateModels
import Canon.Published3.Hyperbolic.TranslationQuotient

/-!
# The quotient of hyperbolic 3-space by a translation

The proofs take the orbit space of hyperbolic 3-space by the isometry `(z, t) ↦ (z + 1, t)`, the
official manifold is the orbit space by the Möbius transformation `z ↦ z + 1`.

## Main results

* `Published3.Links.TranslationQuotient.exists_homeomorph_proj`: the two have the same group, and a
  homeomorphism respects the projections from hyperbolic 3-space.
-/

open Hyperbolic Published3.TranslationQuotient

namespace Published3.Links.TranslationQuotient

/-- **The quotient by the translation `z ↦ z + 1`** of the proofs is the official one: the two
hyperbolic structures have the same group of isometries, and a homeomorphism of the orbit spaces
takes the image of each point of hyperbolic 3-space to its image. -/
theorem exists_homeomorph_proj :
    hyperbolicStructure.Γ = CoordinateModels.translationQuotient.Γ ∧
      ∃ e : Published3.TranslationQuotient ≃ₜ
          MulAction.orbitRel.Quotient (Subgroup.zpowers (translation 1)) UpperHalfSpace,
        ∀ p, e (hyperbolicStructure.proj p) = CoordinateModels.translationQuotient.proj p := by
  have h : hyperbolicStructure.Γ = Subgroup.zpowers (translation 1) :=
    congrArg Subgroup.zpowers (moebius_translation 1)
  have key : ∀ Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace), hyperbolicStructure.Γ = Γ →
      ∃ e : Published3.TranslationQuotient ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace,
        ∀ p, e (hyperbolicStructure.proj p) = Quotient.mk _ p := by
    rintro _ rfl
    exact ⟨.refl _, fun _ => rfl⟩
  exact ⟨h, key _ h⟩

end Published3.Links.TranslationQuotient
