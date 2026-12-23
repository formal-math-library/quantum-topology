/-
Closing up the left factor of a morphism of tensor products and the left partial trace.
-/
import Canon.Other.Proofs.Lemmas.Category.QuantumTrace.Tensor
import Canon.TensorCat.PartialTrace

/-!
# Closing up a factor on the left and the partial trace

The proofs about quantum traces close up the first factor of a morphism `A** ⊗ Y ⟶ A ⊗ B` on the
left, `Canon.closeLeft`.  With a natural isomorphism `ψ` from the identity to the double dual this
is the left partial trace, `TensorCat.partialTraceMinus`.

## Main results

* `Published3.Links.CloseLeft.partialTraceMinus_eq_closeLeft`,
  `Published3.Links.CloseLeft.closeLeft_eq_partialTraceMinus`: the two notions agree.
* `Published3.Links.CloseLeft.closeLeft_comp_eq_partialTraceMinus`: the same for a morphism between
  tensor products with different second factors.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace Published3.Links.CloseLeft

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The left partial trace of `f` closes up the first factor of `f` after `ψ⁻¹`. -/
theorem partialTraceMinus_eq_closeLeft (ψ : 𝟭 C ≅ doubleDualFunctor C) {X Y : C}
    (f : X ⊗ Y ⟶ X ⊗ Y) :
    partialTraceMinus ψ f = Canon.closeLeft ((ψ.app X).inv ▷ Y ≫ f) := by
  let i : X ≅ ((Xᘁ : C)ᘁ : C) := ψ.app X
  change _ ≫ _ ≫ _ ≫ (Xᘁ : C) ◁ i.inv ▷ Y ≫ _ = Canon.closeLeft (i.inv ▷ Y ≫ f)
  simp only [Canon.closeLeft, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- Closing up the first factor of a morphism `w : A** ⊗ Y ⟶ A ⊗ B` gives, after any morphism
`g : B ⟶ Y`, the left partial trace of the endomorphism of `A ⊗ Y` made of `ψ`, `w` and `g`. -/
theorem closeLeft_comp_eq_partialTraceMinus (ψ : 𝟭 C ≅ doubleDualFunctor C) {A Y B : C}
    (w : ((Aᘁ : C)ᘁ : C) ⊗ Y ⟶ A ⊗ B) (g : B ⟶ Y) :
    Canon.closeLeft w ≫ g = partialTraceMinus ψ ((ψ.app A).hom ▷ Y ≫ w ≫ A ◁ g) := by
  let i : A ≅ ((Aᘁ : C)ᘁ : C) := ψ.app A
  rw [partialTraceMinus_eq_closeLeft]
  change _ = Canon.closeLeft (i.inv ▷ Y ≫ i.hom ▷ Y ≫ w ≫ A ◁ g)
  rw [← comp_whiskerRight_assoc, i.inv_hom_id, id_whiskerRight, Category.id_comp]
  simp only [Canon.closeLeft, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]

/-- Closing up the first factor of a morphism `w : A** ⊗ Y ⟶ A ⊗ Y` is the left partial trace of
`w` after `ψ`. -/
theorem closeLeft_eq_partialTraceMinus (ψ : 𝟭 C ≅ doubleDualFunctor C) {A Y : C}
    (w : ((Aᘁ : C)ᘁ : C) ⊗ Y ⟶ A ⊗ Y) :
    Canon.closeLeft w = partialTraceMinus ψ ((ψ.app A).hom ▷ Y ≫ w) := by
  let i : A ≅ ((Aᘁ : C)ᘁ : C) := ψ.app A
  rw [partialTraceMinus_eq_closeLeft]
  change _ = Canon.closeLeft (i.inv ▷ Y ≫ i.hom ▷ Y ≫ w)
  rw [← comp_whiskerRight_assoc, i.inv_hom_id, id_whiskerRight, Category.id_comp]

end Published3.Links.CloseLeft
