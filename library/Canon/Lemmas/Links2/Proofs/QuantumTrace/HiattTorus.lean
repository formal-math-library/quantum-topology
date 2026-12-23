import Canon.Lemmas.Links2.Proofs.QuantumTrace.HiattFlip

/-!
# Hiatt's coordinate change on the quantum tori of the balanced weights

The proofs construct Hiatt's coordinate change first between the skew fields of fractions of the
quantum tori of the balanced weights, `Skein.ChekhovFock.hiattTorusEquiv`. The official
`Skein.ChekhovFock.IsHiattFlip` speaks of the square root fraction algebras, which are isomorphic to
these skew fields by `Skein.ChekhovFock.balancedFractionEquiv`.

## Main results

* `Published2.Links.QuantumTrace.isHiattFlip_iff_hiattTorusEquiv`
-/

namespace Published2.Links.QuantumTrace

open Skein ChekhovFock

/-- **The coordinate change on the quantum tori is the official one.**  For a diagonal exchange in
an edge that is the side of two different faces and of no other place, an isomorphism of the square
root fraction algebras is Hiatt's coordinate change if and only if it becomes the isomorphism
`Skein.ChekhovFock.hiattTorusEquiv` of the proofs when both algebras are identified with the skew
fields of fractions of the quantum tori of the balanced weights. -/
theorem isHiattFlip_iff_hiattTorusEquiv {F E : Type*} [Fintype F] [DecidableEq F] [DecidableEq E]
    [Finite E] {R : Type*} [CommRing R] [IsDomain R] (ω : Rˣ) (side : F → Fin 3 → E) (f₁ : F)
    (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3) (hf : f₁ ≠ f₂) (h₁₂ : side f₁ k₁ = side f₂ k₂)
    (hi : ∀ f k, side f k = side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂))
    (θ : balancedFraction ω (Surface.flipSide side f₁ k₁ f₂ k₂) ≃ₐ[R] balancedFraction ω side) :
    IsHiattFlip ω side (Surface.flipSide side f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂ θ ↔
      ∀ y, θ (balancedFractionEquiv ω (Surface.flipSide side f₁ k₁ f₂ k₂) y) =
        balancedFractionEquiv ω side (hiattTorusEquiv ω side f₁ k₁ f₂ k₂ hf h₁₂ hi y) := by
  rw [isHiattFlip_iff_eq_hiattFlipEquiv ω side f₁ k₁ f₂ k₂ hf h₁₂ hi]
  constructor
  · rintro rfl y
    simp [hiattFlipEquiv]
  · intro h
    refine AlgEquiv.ext fun x => ?_
    obtain ⟨y, rfl⟩ := (balancedFractionEquiv ω (Surface.flipSide side f₁ k₁ f₂ k₂)).surjective x
    rw [h]
    simp [hiattFlipEquiv]

end Published2.Links.QuantumTrace
