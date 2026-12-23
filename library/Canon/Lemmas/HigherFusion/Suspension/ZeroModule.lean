/-
Zero objects among the module categories of a fusion category.
-/
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.CategoryTheory.Monoidal.Module.SemisimpleCat.Linear
import Canon.Lemmas.TensorCat.Suspension.UnitSimple
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Zero objects among module categories

* `HigherFusion.Suspension.isZero_id_of_equivalence`: an object equivalent to one with zero
  identity has zero identity.
* `HigherFusion.Suspension.isZero_carrier_of_isZero_id`: a module category with zero identity has
  only zero objects.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory Limits

namespace HigherFusion.Suspension

/-- In a linear 2-category an object equivalent to one with zero identity has zero identity. -/
theorem isZero_id_of_equivalence (k : Type w) [Field k] {C : Type u₁} [Bicategory.{w₁, v₁} C]
    [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [LocallyLinear k C]
    {a b : C} (f : a ⟶ b) (g : b ⟶ a) (e : 𝟙 a ≅ f ≫ g) (h : IsZero (𝟙 b)) : IsZero (𝟙 a) := by
  refine IsZero.of_iso ?_ (e ≪≫ whiskerLeftIso f (λ_ g).symm)
  rw [IsZero.iff_id_eq_zero, ← whiskerLeft_id, ← id_whiskerRight,
    (IsZero.iff_id_eq_zero _).1 h]
  have h₁ := LocallyLinear.smul_whiskerRight (k := k) (0 : k) (0 : 𝟙 b ⟶ 𝟙 b) g
  rw [zero_smul, zero_smul] at h₁
  rw [h₁]
  have h₂ := LocallyLinear.whiskerLeft_smul (k := k) f (0 : k) (0 : 𝟙 b ≫ g ⟶ 𝟙 b ≫ g)
  rw [zero_smul, zero_smul] at h₂
  exact h₂

/-- A module category whose identity is zero has only zero objects. -/
theorem isZero_carrier_of_isZero_id {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A]
    [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
    {X : SemisimpleModuleCat.{v, u} k A} (h : IsZero (𝟙 X)) (x : X.carrier) : IsZero x :=
  (IsZero.iff_id_eq_zero x).2
    (congrArg (fun t : (𝟙 X : X ⟶ X) ⟶ 𝟙 X => t.1.app x) (h.eq_of_src (𝟙 (𝟙 X)) 0))

end HigherFusion.Suspension
