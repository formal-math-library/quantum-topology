/-
The arrow under an object of a space of arrows.
-/
import Canon.HigherCat.UnderlyingSegal

/-!
# The arrow under an object of a space of arrows

An object of the space of arrows from `x` to `y` is an arrow with paths from its ends to `x` and
`y`.

* `HigherCat.NUpleSimplicialSpace.underArrow`: the projection that forgets the paths.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.NUpleSimplicialSpace

/-- The arrow under an object of a space of arrows, level by level. -/
noncomputable abbrev underArrow {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) (x y : X.Obj) :
    X.homSpace x y ⟶ X.curry _⦋1⦌ :=
  hoPullbackFunctor.fst _ _

end HigherCat.NUpleSimplicialSpace
