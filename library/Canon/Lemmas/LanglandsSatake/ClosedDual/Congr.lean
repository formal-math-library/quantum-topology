import Mathlib.CategoryTheory.Functor.Basic

/-!
# Values of equal functors

Categories of sheaves on the space of a scheme are named in several ways; this lemma compares the
values of two functors argument by argument.

## Main results

* `LanglandsSatake.obj_heq`
-/

open CategoryTheory

namespace LanglandsSatake

universe v₁ v₂ u₁ u₂

/-- Equal functors take equal objects to equal objects, whatever the names of the categories. -/
theorem obj_heq {C C' : Type u₁} {D D' : Type u₂} {iC : Category.{v₁} C} {iC' : Category.{v₁} C'}
    {iD : Category.{v₂} D} {iD' : Category.{v₂} D'} {F : C ⥤ D} {F' : C' ⥤ D'} {x : C} {x' : C'}
    (hC : C = C') (hi : HEq iC iC') (hD : D = D') (hj : HEq iD iD') (hF : HEq F F')
    (hx : HEq x x') : HEq (F.obj x) (F'.obj x') := by
  subst hC hD; cases hi; cases hj; cases hF; cases hx; rfl

end LanglandsSatake
