/-
Extension of uple simplicial spaces by constant directions.
-/
import Canon.HigherCat.Extension
import Canon.Lemmas.HigherCat.RowsAmbient

/-!
# Extension by constant directions

`HigherCat.extendRows a m` extends an `a`-uple simplicial space by `m` further directions in which
it is constant.  The official extension `HigherCat.NUpleSimplicialSpace.extensionFunctor` adds one
constant direction.  The first functor is the official one for `m = 1`, and in general the official
one applied `m` times.

## Main results

* `Published2.Links.SimplicialSpace.extendRows_one`
* `Published2.Links.SimplicialSpace.extendRows_succ`
-/

universe u

open CategoryTheory HigherCat

namespace Published2.Links.SimplicialSpace

/-- The extension by `m + 1` constant directions is the extension by `m` of them followed by the
official extension. -/
theorem extendRows_succ (a m : ℕ) :
    extendRows.{u} a (m + 1) =
      extendRows a m ⋙ NUpleSimplicialSpace.extensionFunctor (a + m) :=
  rfl

/-- The extension by one constant direction is the official extension. -/
theorem extendRows_one (a : ℕ) :
    extendRows.{u} a 1 = NUpleSimplicialSpace.extensionFunctor a :=
  rfl

end Published2.Links.SimplicialSpace
