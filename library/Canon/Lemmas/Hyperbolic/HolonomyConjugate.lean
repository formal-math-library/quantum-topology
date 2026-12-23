/-
Conjugate homomorphisms to the isometries of hyperbolic 3-space, and to PSL(2, ℂ).
-/
import Canon.Hyperbolic.DevelopingPair
import Canon.Published3.Hyperbolic.IsometryGroup

/-!
# Conjugacy of holonomies in `PSL(2, ℂ)`

The orientation-preserving isometries of hyperbolic 3-space are the elements of `PSL(2, ℂ)`.  Two
homomorphisms to this group are conjugate by one of its elements exactly when the homomorphisms to
the isometries that they give are conjugate in the sense of `Hyperbolic.IsHolonomyConj`.

## Main results

* `Hyperbolic.isHolonomyConj_iff`: conjugation by an isometry that preserves the orientation
* `Hyperbolic.isHolonomyConj_iff_projective`: homomorphisms to `PSL(2, ℂ)`

## See more

* J. Purcell, *Hyperbolic knot theory*, Sections 3.2 and 5.1
-/

open Matrix Published3.Hyperbolic

namespace Hyperbolic

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- Two homomorphisms are conjugate exactly when an isometry that preserves the orientation
conjugates the one to the other. -/
theorem isHolonomyConj_iff {ρ₁ ρ₂ : Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)} :
    IsHolonomyConj ρ₁ ρ₂ ↔ ∃ g ∈ orientationCharacter.ker, ∀ γ, ρ₂ γ = g * ρ₁ γ * g⁻¹ := by
  rw [← range_moebius]
  exact ⟨fun ⟨A, hA⟩ => ⟨moebius A, ⟨A, rfl⟩, hA⟩, fun ⟨_, ⟨A, hA⟩, h⟩ => ⟨A, hA ▸ h⟩⟩

/-- **Conjugacy in `PSL(2, ℂ)`.**  Let `ρ₁` and `ρ₂` be the homomorphisms to the isometries of
hyperbolic 3-space that the homomorphisms `σ₁` and `σ₂` to `PSL(2, ℂ)` give.  They are conjugate
exactly when one element of `PSL(2, ℂ)` conjugates all values of `σ₁` to those of `σ₂`. -/
theorem isHolonomyConj_iff_projective {ρ₁ ρ₂ : Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    {σ₁ σ₂ : Γ →* ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h₁ : ∀ γ, ρ₁ γ = isometryEquiv (σ₁ γ)) (h₂ : ∀ γ, ρ₂ γ = isometryEquiv (σ₂ γ)) :
    IsHolonomyConj ρ₁ ρ₂ ↔ ∃ U, ∀ γ, σ₂ γ = U * σ₁ γ * U⁻¹ := by
  have key (U : ProjectiveSpecialLinearGroup (Fin 2) ℂ) (γ : Γ) :
      ρ₂ γ = isometryEquiv U * ρ₁ γ * (isometryEquiv U : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹ ↔
        σ₂ γ = U * σ₁ γ * U⁻¹ := by
    rw [h₁, h₂, ← isometryEquiv.injective.eq_iff, ← Subtype.coe_inj]
    simp
  rw [isHolonomyConj_iff]
  constructor
  · rintro ⟨g, hg, h⟩
    obtain ⟨U, hU⟩ := isometryEquiv.surjective ⟨g, hg⟩
    exact ⟨U, fun γ => (key U γ).1 (by rw [hU]; exact h γ)⟩
  · rintro ⟨U, h⟩
    exact ⟨_, (isometryEquiv U).2, fun γ => (key U γ).2 (h γ)⟩

end Hyperbolic
