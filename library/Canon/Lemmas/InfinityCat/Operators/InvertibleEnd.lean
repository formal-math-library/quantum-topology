import Canon.Lemmas.DerivedGeometry.PerfectStacks.LineBundleDual

/-!
# Endomorphisms of invertible objects

If an object with an inverse for the tensor product has only one endomorphism in the homotopy
category, then so does every unit.

## Main results

* `InfinityCat.Operators.subsingleton_end_of_isTensorOf`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat InfinityCat.Operators

namespace InfinityCat.Operators

/-- In a monoidal category, if an object with a left inverse has one endomorphism then the unit
has one. -/
theorem subsingleton_end_unit {M : Type*} [Category M] [MonoidalCategory M] {X Y : M}
    (e : Y ⊗ X ≅ 𝟙_ M) [Subsingleton (X ⟶ X)] : Subsingleton (𝟙_ M ⟶ 𝟙_ M) := by
  refine ⟨fun f g => ?_⟩
  have h : X ◁ f = X ◁ g := by
    rw [← cancel_epi (ρ_ X).inv, ← cancel_mono (ρ_ X).hom]
    exact Subsingleton.elim _ _
  have h₂ : (Y ⊗ X) ◁ f = (Y ⊗ X) ◁ g := by
    rw [MonoidalCategory.tensor_whiskerLeft, MonoidalCategory.tensor_whiskerLeft, h]
  have h₃ : 𝟙_ M ◁ f = 𝟙_ M ◁ g := by
    rw [← cancel_epi (e.hom ▷ 𝟙_ M), ← whisker_exchange, ← whisker_exchange, h₂]
  simpa using h₃

variable {C : SymmetricMonoidalInfinityCategory.{u}}

/-- If an invertible object has one endomorphism in the homotopy category then a unit has
one. -/
theorem subsingleton_end_of_isTensorOf {x y o : (underlying C.proj : SSet.{u}) _⦋0⦌}
    {t : C.total _⦋0⦌} (h : IsTensorOf C.proj ![x.1, y.1] t) (h₁ : IsTensorOf C.proj ![] t)
    (ho : IsTensorOf C.proj ![] o.1) [Subsingleton (SSet.hoObj x ⟶ SSet.hoObj x)] :
    Subsingleton (SSet.hoObj o ⟶ SSet.hoObj o) := by
  obtain ⟨w, -, e, he, hpe⟩ := id h₁
  have := (isStronglyCocartesian_edgeClass (FinPtd.fold.{u} 0) e he hpe).toIsHomLift
  have ht := IsHomLift.codomain_eq (homotopyIndex C.proj) (FinPtd.fold.{u} 0) (edgeClass C e)
  obtain ⟨a⟩ := nonempty_iso_tensor_of_isTensorOf h ht
  obtain ⟨b⟩ := nonempty_iso_unit_of_isTensorOf h₁ ht
  obtain ⟨c⟩ := nonempty_iso_unit_of_isTensorOf ho (underlyingColour o).2
  have hF : ∀ z : (underlying C.proj : SSet.{u}) _⦋0⦌,
      (underlyingColour z ⟶ underlyingColour z) ≃ (SSet.hoObj z ⟶ SSet.hoObj z) := fun z =>
    (Functor.FullyFaithful.ofFullyFaithful (underlyingToColours C)).homEquiv.symm
  have : Subsingleton (underlyingColour x ⟶ underlyingColour x) := (hF x).subsingleton
  have := subsingleton_end_unit (β_ (underlyingColour y) (underlyingColour x) ≪≫ a.symm ≪≫ b)
  have : Subsingleton (underlyingColour o ⟶ underlyingColour o) := (c.homCongr c).subsingleton
  exact (hF o).symm.subsingleton

end InfinityCat.Operators
