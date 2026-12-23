/-
The monad of a monoid, and the functors it acts on.
-/
import Canon.CategoryTheory.Monad.Algebra
import Mathlib.Algebra.Group.Basic
import Mathlib.CategoryTheory.Types.Basic

/-!
# The monad of a monoid

For a monoid `A` the sets `A × X` make a monad.  A right action of `A` on a set `S` is an action of
this monad on the functor `X ↦ S × X`.

## Main definitions

* `Published3.writerMonad A`: the monad.
* `Published3.prodFunctor S`: the functor `X ↦ S × X`.
* `Published3.prodModule op`: the action of the monad given by a right action.
-/

open CategoryTheory

namespace Published3

/-- The functor `X ↦ S × X`. -/
def prodFunctor (S : Type) : Type ⥤ Type where
  obj X := S × X
  map f := ↾fun p => (p.1, f p.2)

/-- The monad `X ↦ A × X` of a monoid `A`. -/
def writerMonad (A : Type) [Monoid A] : Monad Type where
  toFunctor := prodFunctor A
  η := { app := fun X => ↾fun x => (1, x) }
  μ := { app := fun X => ↾fun p => (p.1 * p.2.1, p.2.2) }
  assoc X := by
    ext p
    exact Prod.ext (mul_assoc p.1 p.2.1 p.2.2.1).symm rfl
  left_unit X := by
    ext p
    exact Prod.ext (one_mul p.1) rfl
  right_unit X := by
    ext p
    exact Prod.ext (mul_one p.1) rfl

/-- The **action on the functor** `X ↦ S × X` given by a right action `op` of the monoid `A` on the
set `S`. -/
def prodModule {A S : Type} [Monoid A] (op : S → A → S) (h1 : ∀ s, op s 1 = s)
    (h2 : ∀ s a b, op s (a * b) = op (op s a) b) : (writerMonad A).RightModule Type where
  F := prodFunctor S
  act := { app := fun X => ↾fun p => (op p.1 p.2.1, p.2.2) }
  unit X := by
    ext p
    exact Prod.ext (h1 p.1) rfl
  assoc X := by
    ext p
    exact Prod.ext (h2 p.1 p.2.1 p.2.2.1) rfl

/-- The natural transformation given by a map `f` of sets. -/
def prodMap {S S' : Type} (f : S → S') : prodFunctor S ⟶ prodFunctor S' where
  app X := ↾fun p => (f p.1, p.2)

/-- The map that puts an element `a` of the monoid in front. -/
def pairWith {A : Type} [Monoid A] (a : A) (X : Type) : X ⟶ (writerMonad A).obj X :=
  ↾fun x => (a, x)

end Published3
