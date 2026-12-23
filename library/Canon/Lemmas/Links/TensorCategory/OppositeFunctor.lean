/-
The opposite of a braided functor is braided.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite

/-!
# The opposite of a monoidal functor

A monoidal functor between two categories is also a monoidal functor between their opposites, and if
it respects the braidings, then it respects them there as well.

* `Published.OppositeFunctor.opMonoidal`: the opposite of a monoidal functor is monoidal.
* `Published.OppositeFunctor.opBraided`: the opposite of a braided functor is braided.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory Functor Opposite

namespace Published.OppositeFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D]

/-- The monoidal structure of the opposite of a monoidal functor. -/
def opCoreMonoidal (F : C ⥤ D) [F.Monoidal] : F.op.CoreMonoidal where
  εIso := (Monoidal.εIso F).op.symm
  μIso X Y := (Monoidal.μIso F X.unop Y.unop).op.symm
  μIso_hom_natural_left f Z := Quiver.Hom.unop_inj (by simp)
  μIso_hom_natural_right Z f := Quiver.Hom.unop_inj (by simp)
  associativity X Y Z := Quiver.Hom.unop_inj (by simp)
  left_unitality X := Quiver.Hom.unop_inj (by simp)
  right_unitality X := Quiver.Hom.unop_inj (by simp)

/-- The opposite of a monoidal functor is monoidal. -/
abbrev opMonoidal (F : C ⥤ D) [F.Monoidal] : F.op.Monoidal :=
  (opCoreMonoidal F).toMonoidal

variable [BraidedCategory C] [BraidedCategory D]

/-- The opposite of a braided functor is braided. -/
abbrev opBraided (F : C ⥤ D) [F.Braided] : F.op.Braided where
  __ := opMonoidal F
  braided X Y := Quiver.Hom.unop_inj (by
    change F.map _ ≫ OplaxMonoidal.δ F _ _ = OplaxMonoidal.δ F _ _ ≫ _
    simp)

/-- The identification of a braided category with the opposite of its opposite is braided. -/
abbrev opOpBraided : (opOp C).Braided where
  braided X Y := by
    change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    rfl

end Published.OppositeFunctor
