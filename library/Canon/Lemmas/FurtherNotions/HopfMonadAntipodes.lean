/-
Hopf monads on autonomous categories are the bimonads with a left and a right antipode.
-/
import Canon.Lemmas.CategoryTheory.HopfMonadAntipodes

/-!
# Hopf monads defined by antipodes

`CategoryTheory.Monad.IsHopfMonad` asks that the fusion operators of a bimonad be invertible, on
any monoidal category.  Bruguières and Virelizier define Hopf monads on autonomous categories, as
the bimonads with a left antipode and a right antipode.  On an autonomous category the two
definitions agree, and the antipodes are unique.

## Main statements

* `FurtherNotions.HopfMonad.isHopfMonad_iff`: a monad on an autonomous category is a Hopf monad if and
  only if it is a bimonad with a left and a right antipode.
-/

universe v u

namespace FurtherNotions.HopfMonad

open CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (T : Monad C) [T.toFunctor.OplaxMonoidal]

/-- A monad has at most one left antipode. -/
instance subsingleton_leftAntipode [RightRigidCategory C] : Subsingleton T.LeftAntipode where
  allEq s t := by
    have h : s.app = t.app := funext fun X => s.app_unique t X
    cases s; cases t; cases h; rfl

/-- A monad has at most one right antipode. -/
instance subsingleton_rightAntipode [LeftRigidCategory C] : Subsingleton T.RightAntipode where
  allEq s t := by
    have h : s.app = t.app := funext fun X => s.app_unique t X
    cases s; cases t; cases h; rfl

/-- On an autonomous category, a monad with an opmonoidal functor is a Hopf monad exactly when it
is a bimonad that has a left antipode and a right antipode. -/
theorem isHopfMonad_iff [RightRigidCategory C] [LeftRigidCategory C] :
    T.IsHopfMonad ↔ T.IsBimonad ∧ Nonempty T.LeftAntipode ∧ Nonempty T.RightAntipode :=
  ⟨fun h => ⟨h.toIsBimonad, T.isHopfMonad_iff_antipodes.1 h⟩,
    fun ⟨_, h⟩ => T.isHopfMonad_iff_antipodes.2 h⟩

end FurtherNotions.HopfMonad
