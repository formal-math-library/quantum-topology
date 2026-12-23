/-
Words through the unit of a monoidal category.
-/
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Words through the unit of a monoidal category

Morphisms `s : 1 ⟶ a` and `s' : a ⟶ 1` of a monoidal category compose to an endomorphism of the
unit. The tensor products of such morphisms, read through the unitor `1 ⊗ 1 ⟶ 1` and through the
structure morphisms, compose to the products of these endomorphisms.

* `FurtherProofs.EmergentFermions.tensor_word`: the word of a tensor product.
* `FurtherProofs.EmergentFermions.assoc_word`, `FurtherProofs.EmergentFermions.assocInv_word`:
  the words through the associator.
-/

universe v u

namespace FurtherProofs.EmergentFermions

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {a b c a' b' : C}

/-- The multiplication of endomorphisms of the unit is their tensor product. -/
theorem tensor_comp_leftUnitor (x y : 𝟙_ C ⟶ 𝟙_ C) :
    (x ⊗ₘ y) ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ x ≫ y := by
  rw [tensorHom_def, Category.assoc, leftUnitor_naturality, unitors_equal,
    rightUnitor_naturality_assoc]

/-- The word of a pair. -/
theorem pair_word (s : 𝟙_ C ⟶ a) (t : 𝟙_ C ⟶ b) (s' : a ⟶ 𝟙_ C) (t' : b ⟶ 𝟙_ C) :
    ((λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ t)) ≫ (s' ⊗ₘ t') ≫ (λ_ (𝟙_ C)).hom = (s ≫ s') ≫ t ≫ t' := by
  rw [Category.assoc, tensorHom_comp_tensorHom_assoc, tensor_comp_leftUnitor, Iso.inv_hom_id_assoc]

/-- The word of a tensor product of morphisms. -/
theorem tensor_word (s : 𝟙_ C ⟶ a) (t : 𝟙_ C ⟶ b) (f : a ⟶ a') (g : b ⟶ b') (s' : a' ⟶ 𝟙_ C)
    (t' : b' ⟶ 𝟙_ C) :
    ((λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ t)) ≫ (f ⊗ₘ g) ≫ (s' ⊗ₘ t') ≫ (λ_ (𝟙_ C)).hom =
      (s ≫ f ≫ s') ≫ t ≫ g ≫ t' := by
  rw [tensorHom_comp_tensorHom_assoc, pair_word]

/-- The word through the associator. -/
theorem assoc_word (s : 𝟙_ C ⟶ a) (t : 𝟙_ C ⟶ b) (r : 𝟙_ C ⟶ c) (s' : a ⟶ 𝟙_ C) (t' : b ⟶ 𝟙_ C)
    (r' : c ⟶ 𝟙_ C) :
    ((λ_ (𝟙_ C)).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ t)) ⊗ₘ r)) ≫ (α_ a b c).hom ≫
        (s' ⊗ₘ ((t' ⊗ₘ r') ≫ (λ_ (𝟙_ C)).hom)) ≫ (λ_ (𝟙_ C)).hom =
      (s ≫ s') ≫ (t ≫ t') ≫ r ≫ r' := by
  have h₁ : ((λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ t)) ⊗ₘ r = ((λ_ (𝟙_ C)).inv ▷ 𝟙_ C) ≫ ((s ⊗ₘ t) ⊗ₘ r) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have h₂ : ((s ⊗ₘ t) ⊗ₘ r) ≫ (α_ a b c).hom ≫ (s' ⊗ₘ ((t' ⊗ₘ r') ≫ (λ_ (𝟙_ C)).hom)) =
      (α_ _ _ _).hom ≫ (𝟙_ C ◁ (λ_ (𝟙_ C)).hom) ≫ ((s ≫ s') ⊗ₘ ((t ≫ t') ≫ r ≫ r')) := by
    rw [associator_naturality_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc,
      tensor_comp_leftUnitor]
    simp [← id_tensorHom]
  have h₃ : (λ_ (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).inv ▷ 𝟙_ C ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫
      𝟙_ C ◁ (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom = 𝟙 _ := by monoidal_coherence
  rw [h₁]
  simp only [Category.assoc]
  rw [reassoc_of% h₂, tensor_comp_leftUnitor, reassoc_of% h₃]
  simp

/-- The word through the inverse associator. -/
theorem assocInv_word (s : 𝟙_ C ⟶ a) (t : 𝟙_ C ⟶ b) (r : 𝟙_ C ⟶ c) (s' : a ⟶ 𝟙_ C)
    (t' : b ⟶ 𝟙_ C) (r' : c ⟶ 𝟙_ C) :
    ((λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (t ⊗ₘ r)))) ≫ (α_ a b c).inv ≫
        (((s' ⊗ₘ t') ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ r') ≫ (λ_ (𝟙_ C)).hom =
      (s ≫ s') ≫ (t ≫ t') ≫ r ≫ r' := by
  have h₁ : (s ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (t ⊗ₘ r))) = (𝟙_ C ◁ (λ_ (𝟙_ C)).inv) ≫ (s ⊗ₘ (t ⊗ₘ r)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  have h₂ : (s ⊗ₘ (t ⊗ₘ r)) ≫ (α_ a b c).inv ≫ (((s' ⊗ₘ t') ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ r') =
      (α_ _ _ _).inv ≫ ((λ_ (𝟙_ C)).hom ▷ 𝟙_ C) ≫ (((s ≫ s') ≫ t ≫ t') ⊗ₘ (r ≫ r')) := by
    rw [associator_inv_naturality_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc,
      tensor_comp_leftUnitor]
    simp [← tensorHom_id]
  have h₃ : (λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).inv ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv ≫
      (λ_ (𝟙_ C)).hom ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = 𝟙 _ := by monoidal_coherence
  rw [h₁]
  simp only [Category.assoc]
  rw [reassoc_of% h₂, tensor_comp_leftUnitor, reassoc_of% h₃]
  simp

/-- The word through the left unitor. -/
theorem left_word (s : 𝟙_ C ⟶ a) (s' : a ⟶ 𝟙_ C) :
    ((λ_ (𝟙_ C)).inv ≫ (𝟙 _ ⊗ₘ s)) ≫ (λ_ a).hom ≫ s' = s ≫ s' := by simp

/-- The word through the inverse left unitor. -/
theorem leftInv_word (s : 𝟙_ C ⟶ a) (s' : a ⟶ 𝟙_ C) :
    s ≫ (λ_ a).inv ≫ (𝟙 _ ⊗ₘ s') ≫ (λ_ (𝟙_ C)).hom = s ≫ s' := by simp

/-- The word through the right unitor. -/
theorem right_word (s : 𝟙_ C ⟶ a) (s' : a ⟶ 𝟙_ C) :
    ((λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ 𝟙 _)) ≫ (ρ_ a).hom ≫ s' = s ≫ s' := by
  simp [unitors_inv_equal]

/-- The word through the inverse right unitor. -/
theorem rightInv_word (s : 𝟙_ C ⟶ a) (s' : a ⟶ 𝟙_ C) :
    s ≫ (ρ_ a).inv ≫ (s' ⊗ₘ 𝟙 _) ≫ (λ_ (𝟙_ C)).hom = s ≫ s' := by
  simp [unitors_equal]

end FurtherProofs.EmergentFermions
