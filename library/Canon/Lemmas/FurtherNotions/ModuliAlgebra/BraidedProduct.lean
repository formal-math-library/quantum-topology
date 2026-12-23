import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Maps of algebras from a braided tensor product

Two maps `a : A ⟶ M`, `b : B ⟶ M` of algebras in a braided category whose products in the two
orders differ by the braiding have a product `A ⊗ B ⟶ M` that is a map of algebras.

## Main results

* `FurtherNotions.ModuliAlgebra.Exchanges`: the condition, with its closure under products.
* `FurtherNotions.ModuliAlgebra.Exchanges.isMonHom`: the map of algebras.
-/

open CategoryTheory MonoidalCategory BraidedCategory MonObj

namespace FurtherNotions.ModuliAlgebra

variable {C : Type*} [Category C] [MonoidalCategory C] {M : C} [MonObj M] {A A' B B' : C}

/-- The product of maps into an algebra is associative. -/
theorem mul_map_assoc (a : A ⟶ M) (b : B ⟶ M) (b' : B' ⟶ M) :
    (a ⊗ₘ ((b ⊗ₘ b') ≫ μ)) ≫ μ = (α_ A B B').inv ≫ (((a ⊗ₘ b) ≫ μ) ⊗ₘ b') ≫ μ := by
  have h1 : (a ⊗ₘ ((b ⊗ₘ b') ≫ μ)) = (a ⊗ₘ (b ⊗ₘ b')) ≫ M ◁ μ :=
    (tensorHom_comp_whiskerLeft _ _ _).symm
  have h2 : (((a ⊗ₘ b) ≫ μ) ⊗ₘ b') = ((a ⊗ₘ b) ⊗ₘ b') ≫ μ ▷ M :=
    (tensorHom_comp_whiskerRight _ _ _).symm
  rw [h1, h2, Category.assoc, Category.assoc, MonObj.mul_assoc, associator_naturality_assoc,
    Iso.inv_hom_id_assoc]

variable [BraidedCategory C]

/-- The products of two maps into an algebra in the two orders differ by the braiding. -/
def Exchanges (b : B ⟶ M) (a : A ⟶ M) : Prop :=
  (b ⊗ₘ a) ≫ μ = (β_ B A).hom ≫ (a ⊗ₘ b) ≫ μ

/-- If `b` exchanges with `a`, then the product of `b` and `a` is that of `a` and `b` after the
braiding. -/
theorem Exchanges.eq {b : B ⟶ M} {a : A ⟶ M} (h : Exchanges b a) :
    (b ⊗ₘ a) ≫ μ = (β_ B A).hom ≫ (a ⊗ₘ b) ≫ μ :=
  h

/-- The unit exchanges with every map. -/
theorem Exchanges.one_left (a : A ⟶ M) : Exchanges η[M] a := by
  rw [Exchanges, tensorHom_def', tensorHom_def, braiding_tensorUnit_left]
  simp

/-- Every map exchanges with the unit. -/
theorem Exchanges.one_right (b : B ⟶ M) : Exchanges b η[M] := by
  rw [Exchanges, tensorHom_def, tensorHom_def', braiding_tensorUnit_right]
  simp

/-- A map that exchanges with two maps exchanges with their product. -/
theorem Exchanges.mul_right {b : B ⟶ M} {a : A ⟶ M} {a' : A' ⟶ M} (h : Exchanges b a)
    (h' : Exchanges b a') : Exchanges b ((a ⊗ₘ a') ≫ μ) := by
  rw [Exchanges] at *
  have h1 : (((b ⊗ₘ a) ≫ μ) ⊗ₘ a') = (β_ B A).hom ▷ A' ≫ (((a ⊗ₘ b) ≫ μ) ⊗ₘ a') := by
    rw [h, whiskerRight_comp_tensorHom]
  have h2 : (a ⊗ₘ ((b ⊗ₘ a') ≫ μ)) = A ◁ (β_ B A').hom ≫ (a ⊗ₘ ((a' ⊗ₘ b) ≫ μ)) := by
    rw [h', whiskerLeft_comp_tensorHom]
  calc (b ⊗ₘ ((a ⊗ₘ a') ≫ μ)) ≫ μ
      = (α_ B A A').inv ≫ (β_ B A).hom ▷ A' ≫ (α_ A B A').hom ≫ (a ⊗ₘ ((b ⊗ₘ a') ≫ μ)) ≫ μ := by
        rw [mul_map_assoc, h1, mul_map_assoc, Iso.hom_inv_id_assoc, Category.assoc]
    _ = _ := by
      rw [h2, Category.assoc, mul_map_assoc, braiding_tensor_right_hom]
      simp only [Category.assoc]

/-- Two maps that exchange with a map have a product that does. -/
theorem Exchanges.mul_left {b : B ⟶ M} {b' : B' ⟶ M} {a : A ⟶ M} (h : Exchanges b a)
    (h' : Exchanges b' a) : Exchanges ((b ⊗ₘ b') ≫ μ) a := by
  rw [Exchanges] at *
  have h1 : (((a ⊗ₘ b) ≫ μ) ⊗ₘ b') = (β_ B A).inv ▷ B' ≫ (((b ⊗ₘ a) ≫ μ) ⊗ₘ b') := by
    rw [h, whiskerRight_comp_tensorHom, Iso.inv_hom_id_assoc]
  have h2 : (b ⊗ₘ ((b' ⊗ₘ a) ≫ μ)) = B ◁ (β_ B' A).hom ≫ (b ⊗ₘ ((a ⊗ₘ b') ≫ μ)) := by
    rw [h', whiskerLeft_comp_tensorHom]
  calc (((b ⊗ₘ b') ≫ μ) ⊗ₘ a) ≫ μ
      = (α_ B B' A).hom ≫ B ◁ (β_ B' A).hom ≫ (α_ B A B').inv ≫ (((b ⊗ₘ a) ≫ μ) ⊗ₘ b') ≫ μ := by
        rw [← mul_map_assoc, ← Category.assoc (B ◁ _), ← h2, mul_map_assoc, Iso.hom_inv_id_assoc]
    _ = _ := by
      rw [mul_map_assoc, h1, Category.assoc, braiding_tensor_left_hom]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc]

/-- **The product of two maps of algebras that exchange** is a map of algebras from the braided
tensor product. -/
theorem Exchanges.isMonHom [MonObj A] [MonObj B] {a : A ⟶ M} {b : B ⟶ M} [IsMonHom a] [IsMonHom b]
    (h : Exchanges b a) : IsMonHom ((a ⊗ₘ b) ≫ μ) where
  one_hom := by
    rw [tensorObj.one_def, Category.assoc, tensorHom_comp_tensorHom_assoc, IsMonHom.one_hom,
      IsMonHom.one_hom, tensorHom_def]
    simp [unitors_inv_equal]
  mul_hom := by
    have h1 : (a ⊗ₘ ((b ⊗ₘ a) ≫ μ)) = A ◁ (β_ B A).hom ≫ (a ⊗ₘ ((a ⊗ₘ b) ≫ μ)) := by
      rw [h.eq, whiskerLeft_comp_tensorHom]
    have h2 : (((a ⊗ₘ b) ≫ μ) ⊗ₘ a) ≫ μ =
        ((α_ A B A).hom ≫ A ◁ (β_ B A).hom ≫ (α_ A A B).inv) ≫ (((a ⊗ₘ a) ≫ μ) ⊗ₘ b) ≫ μ := by
      rw [Category.assoc, Category.assoc, ← mul_map_assoc, ← Category.assoc (A ◁ _), ← h1,
        mul_map_assoc, Iso.hom_inv_id_assoc]
    have h3 : ((((a ⊗ₘ b) ≫ μ) ⊗ₘ a) ≫ μ) ⊗ₘ b = ((α_ A B A).hom ≫ A ◁ (β_ B A).hom ≫
        (α_ A A B).inv) ▷ B ≫ (((((a ⊗ₘ a) ≫ μ) ⊗ₘ b) ≫ μ) ⊗ₘ b) := by
      rw [h2, whiskerRight_comp_tensorHom]
    rw [tensorObj.mul_def, Category.assoc, tensorHom_comp_tensorHom_assoc, IsMonHom.mul_hom,
      IsMonHom.mul_hom, mul_map_assoc ((a ⊗ₘ a) ≫ μ), mul_map_assoc ((a ⊗ₘ b) ≫ μ), h3]
    generalize (((((a ⊗ₘ a) ≫ μ) ⊗ₘ b) ≫ μ) ⊗ₘ b) = t
    simp only [tensorμ]
    monoidal

end FurtherNotions.ModuliAlgebra
