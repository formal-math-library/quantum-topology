/-
The coend algebra as a commutative algebra of the Drinfeld centre.
-/
import Canon.Lemmas.ComplementaryLemmas.CoendAlgebra.HalfBraiding
import Canon.Lemmas.Checks.CoendAlgebra.FieldGoal
import Canon.TensorCat.DrinfeldCenter

/-!
# The coend algebra in the Drinfeld centre

The coend algebra `F = ∫^X X* ⊗ X` of a braided category is a commutative algebra of the Drinfeld
centre: an object moves past it through the field goal.

## Main definitions

* `FurtherNotions.AnnulusCategory.central F`: the coend algebra with this half-braiding, and its
  algebra structure.
-/

open CategoryTheory MonoidalCategory BraidedCategory MonObj
open TensorCat TensorCat.DrinfeldCenter
open ComplementaryLemmas.CoendHalfBraiding

universe v u

noncomputable section

namespace FurtherNotions.AnnulusCategory

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  [∀ X : A, (tensorLeft X).IsLeftAdjoint] (F : CoendAlgebra A)

/-- The coend algebra with the half-braiding through the field goal, as an object of the Drinfeld
centre. -/
def central : DrinfeldCenter A :=
  mk F.X (existsUnique_halfBraiding F).choose

/-- The coend algebra moves past an object by its half-braiding. -/
def pass (V : A) : F.X ⊗ V ≅ V ⊗ F.X :=
  halfBraiding (central F) V

/-- An object passes the coend algebra through the field goal. -/
theorem whiskerLeft_ι_pass_inv (V X : A) [HasRightDual X] :
    V ◁ F.ι X ≫ (pass F V).inv = fieldGoal V X ≫ F.ι X ▷ V :=
  (existsUnique_halfBraiding F).choose_spec.1 V X

/-- The coend algebra is an algebra of the Drinfeld centre. -/
instance monObj : MonObj (central F) where
  one := homMk F.one fun V => (one_central (whiskerLeft_ι_pass_inv F) V).trans
    (Category.assoc _ _ _).symm
  mul := homMk F.mul fun V => (mul_central (whiskerLeft_ι_pass_inv F) V).trans (by
    change _ = ((α_ F.X F.X V).hom ≫ F.X ◁ (pass F V).hom ≫ (α_ F.X V F.X).inv ≫
      (pass F V).hom ▷ F.X ≫ (α_ V F.X F.X).hom) ≫ V ◁ F.mul
    simp only [Category.assoc]
    rfl)
  one_mul := hom_ext F.one_mul
  mul_one := hom_ext F.mul_one
  mul_assoc := hom_ext F.mul_assoc

/-- The coend algebra is commutative in the Drinfeld centre. -/
instance isCommMonObj : IsCommMonObj (central F) where
  mul_comm := hom_ext (by
    have h : F.mul = (pass F F.X).inv ≫ F.mul := by
      refine F.whiskerLeft_hom_ext F.X fun X _ => ?_
      have h : F.X ◁ (F.ι X ≫ 𝟙 F.X) ≫ F.mul = fieldGoal F.X X ≫ (F.ι X ≫ 𝟙 F.X) ▷ F.X ≫ F.mul :=
        (Checks.CoendCommutative.isQuantumMomentMap_id F).2.2 X
      rwa [Category.comp_id, ← reassoc_of% whiskerLeft_ι_pass_inv F F.X X] at h
    exact (Iso.eq_inv_comp _).1 h)

end FurtherNotions.AnnulusCategory

end
