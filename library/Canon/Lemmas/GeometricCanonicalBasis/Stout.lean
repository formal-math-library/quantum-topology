import Canon.Lemmas.GeometricCanonicalBasis.ConstantSheaf

/-!
# Stout perverse sheaves

A perverse sheaf is stout if every nonzero morphism to it from a constructible complex that
satisfies the support condition has a cone that satisfies the strict support condition. Stout
perverse sheaves are simple. This notion is convenient, since no perverse truncations occur in it.

## Main definitions

* `AdicComplex.IsStout`: stout perverse sheaves.

## Main results

* `AdicComplex.IsStout.isSimplePerverse`: stout perverse sheaves are simple.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} {K : AdicComplex ℓ X}

namespace AdicComplex

/-- A perverse sheaf `K` is stout if it is not zero and if the cone of every nonzero morphism to `K`
from a constructible complex that satisfies the support condition satisfies the strict support
condition. -/
structure IsStout (K : AdicComplex ℓ X) : Prop where
  isPerverse : K.IsPerverse
  not_isZero : ¬ IsZero K
  supportLE {L C : AdicComplex ℓ X} (f : L ⟶ K) (g : K ⟶ C) (h : C ⟶ L⟦(1 : ℤ)⟧) :
    Triangle.mk f g h ∈ distTriang (AdicComplex ℓ X) → L.IsConstructible → L.SupportLE 0 →
      f ≠ 0 → C.SupportLE (-1)

/-- A stout perverse sheaf is simple. -/
theorem IsStout.isSimplePerverse (hK : K.IsStout) : K.IsSimplePerverse where
  isPerverse := hK.isPerverse
  not_isZero := hK.not_isZero
  isZero_or_isZero {A B} f g h hT hA hB := by
    by_cases hf : f = 0
    · left
      obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₁ _ hT (𝟙 (A⟦(1 : ℤ)⟧)) (by
        change _ ≫ f⟦(1 : ℤ)⟧' = 0
        rw [hf, Functor.map_zero, comp_zero])
      have : s = 0 := hB.eq_zero _ s (isConstructible_shift hA.isConstructible 1)
        (supportLE_shift_iff.2 hA.supportLE)
      rw [this, zero_comp] at hs
      refine (IsZero.iff_id_eq_zero _).2 ((shiftFunctor (AdicComplex ℓ X) (1 : ℤ)).map_injective ?_)
      rw [CategoryTheory.Functor.map_id, Functor.map_zero]
      exact hs
    · right
      exact (IsZero.iff_id_eq_zero _).2 (hB.eq_zero _ _ hB.isConstructible
        (hK.supportLE f g h hT hA.isConstructible hA.supportLE hf))

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis
