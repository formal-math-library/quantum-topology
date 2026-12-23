/-
The double nerve of a preordered monoid as a simplicial object of simplicial spaces.
-/
import Canon.Lemmas.Links2.Proofs.HigherCat.MonoidDoubleNerve

/-!
# The double nerve of a preordered monoid, with discrete levels

The proofs also take the double nerve of a preordered monoid as a simplicial object of simplicial
spaces with discrete levels.  It is the official bisimplicial set `Published2.monoidDoubleNerve` of
the opposite monoid, whose simplices are taken as discrete spaces.

## Main definition

* `Published2.Links.HigherCat.monoidNerveIso`
-/

universe u

open CategoryTheory HigherCat

namespace Published2.Links.HigherCat

/-- **The double nerve with discrete levels** of the proofs is the official double nerve of the
opposite monoid, read as a simplicial object of simplicial discrete spaces, for every preordered
monoid: a simplex keeps its elements. -/
def monoidNerveIso (M : Type u) [Monoid M] [Preorder M] : monoidNerve M ≅
    Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙ monoidDoubleNerve Mᵐᵒᵖ ⋙ discrete) :=
  NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ =>
    discrete.mapIso (simplexEquiv _ _).toIso) fun _ => rfl) fun _ => rfl

end Published2.Links.HigherCat
