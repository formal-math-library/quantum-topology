import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Endomorphisms of the unit object as scalars

The endomorphisms of the unit object of a preadditive braided category with additive tensor
product form a commutative ring, and the category and its tensor product are linear over it.
-/

universe v u

namespace FurtherTheory.UnitScalars

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An endomorphism of the unit object acts on every object. -/
def act (a : 𝟙_ C ⟶ 𝟙_ C) (X : C) : X ⟶ X :=
  (λ_ X).inv ≫ a ▷ X ≫ (λ_ X).hom

theorem act_naturality (a : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (f : X ⟶ Y) :
    act a X ≫ f = f ≫ act a Y := by
  simp only [act, Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]

theorem act_unit (a : 𝟙_ C ⟶ 𝟙_ C) : act a (𝟙_ C) = a := by
  rw [act, unitors_inv_equal, unitors_equal, whiskerRight_id]
  simp

/-- On morphisms to the unit object an endomorphism of it acts by composition. -/
theorem act_comp_eq (a : 𝟙_ C ⟶ 𝟙_ C) {X : C} (f : X ⟶ 𝟙_ C) : act a X ≫ f = f ≫ a := by
  rw [act_naturality, act_unit]

/-- Endomorphisms of the unit object commute. -/
theorem comp_comm (a b : 𝟙_ C ⟶ 𝟙_ C) : a ≫ b = b ≫ a := by
  rw [← act_comp_eq, act_unit]

theorem act_comp (a b : 𝟙_ C ⟶ 𝟙_ C) (X : C) : act (a ≫ b) X = act a X ≫ act b X := by
  simp [act]

theorem act_whiskerRight (a : 𝟙_ C ⟶ 𝟙_ C) (X Y : C) : act a X ▷ Y = act a (X ⊗ Y) := by
  simp only [act]
  monoidal

/-- In a braided category an endomorphism of the unit object acts alike from both sides. -/
theorem act_eq_whiskerLeft [BraidedCategory C] (a : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    act a X = (ρ_ X).inv ≫ X ◁ a ≫ (ρ_ X).hom := by
  rw [act, ← braiding_leftUnitor X, BraidedCategory.braiding_naturality_right_assoc]
  simp

theorem whiskerLeft_act [BraidedCategory C] (a : 𝟙_ C ⟶ 𝟙_ C) (X Y : C) :
    X ◁ act a Y = act a (X ⊗ Y) := by
  rw [act_eq_whiskerLeft, act_eq_whiskerLeft]
  monoidal

variable [Preadditive C]

/-- The commutative ring of the endomorphisms of the unit object. -/
abbrev commRing : CommRing (End (𝟙_ C)) :=
  { (inferInstance : Ring (End (𝟙_ C))) with mul_comm := fun a b => comp_comm b a }

variable [MonoidalPreadditive C]

attribute [local instance] commRing

/-- A category with additive tensor product is linear over the endomorphisms of its unit. -/
abbrev linear : Linear (End (𝟙_ C)) C where
  homModule X Y :=
    { smul a f := act a X ≫ f
      one_smul f := by
        change act (𝟙 _) X ≫ f = f
        simp [act]
      mul_smul a b f := by
        change act (b ≫ a) X ≫ f = act a X ≫ act b X ≫ f
        rw [comp_comm, act_comp, Category.assoc]
      smul_zero _ := Limits.comp_zero
      smul_add _ _ _ := Preadditive.comp_add _ _ _ _ _ _
      add_smul a b f := by
        change act (a + b) X ≫ f = act a X ≫ f + act b X ≫ f
        have h : (a + b) ▷ X = a ▷ X + b ▷ X := MonoidalPreadditive.add_whiskerRight a b
        simp only [act]
        rw [h, Preadditive.add_comp, Preadditive.comp_add, Preadditive.add_comp]
      zero_smul f := by
        change act 0 X ≫ f = 0
        simp [act] }
  smul_comp X _ _ a f g := Category.assoc (act a X) f g
  comp_smul _ _ _ f a g := by
    change f ≫ act a _ ≫ g = act a _ ≫ f ≫ g
    rw [← Category.assoc, ← act_naturality, Category.assoc]

attribute [local instance] linear

/-- In a braided category the tensor product is linear over the endomorphisms of the unit. -/
theorem monoidalLinear [BraidedCategory C] : MonoidalLinear (End (𝟙_ C)) C where
  whiskerLeft_smul X Y Z a f := by
    change X ◁ (act a Y ≫ f) = act a (X ⊗ Y) ≫ X ◁ f
    rw [MonoidalCategory.whiskerLeft_comp, whiskerLeft_act]
  smul_whiskerRight a Y Z f X := by
    change (act a Y ≫ f) ▷ X = act a (Y ⊗ X) ≫ f ▷ X
    rw [comp_whiskerRight, act_whiskerRight]

end FurtherTheory.UnitScalars
