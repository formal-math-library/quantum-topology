/-
The arrows out of a point of a simplicial space.
-/
import Canon.Lemmas.Links2.Proofs.Decalage.Shift
import Canon.Published2.SegalSpace.UnderSlice

/-!
# The arrows out of a point of a simplicial space

A proof about pointed Morita categories forms the simplicial space of arrows out of a point of a
simplicial space. It is the under-slice of the point, with the same projection and the same maps.

## Main results

* `underSlice_eq`: the simplicial spaces.
* `forget_eq`: the projections to the original simplicial space.
* `map_eq`: the maps induced by a map of simplicial spaces.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace Published2.Links.SegalSpace

variable {X Y : SimplicialObject SSet.{u}}

/-- The simplicial space of arrows out of a point in the proof is the under-slice of the point, for
every point of every simplicial space. -/
theorem underSlice_eq (x : (X _⦋0⦌) _⦋0⦌) :
    HigherCat.underSlice X x = Published2.SegalSpace.under X x :=
  rfl

/-- The map of the proof that forgets the first vertex is the projection of the under-slice. -/
theorem forget_eq (x : (X _⦋0⦌) _⦋0⦌) :
    HigherCat.underSlice.forget X x = Published2.SegalSpace.under.proj X x :=
  rfl

/-- The map of the proof between the arrows out of a point `x` and out of its image `y` is the
official map of the under-slices. -/
theorem map_eq (f : X ⟶ Y) {x : (X _⦋0⦌) _⦋0⦌} {y : (Y _⦋0⦌) _⦋0⦌}
    (h : (f.app (op ⦋0⦌)).app (op ⦋0⦌) x = y) :
    HigherCat.underSlice.map f h =
      Published2.SegalSpace.under.map f x ≫
        eqToHom (congrArg (Published2.SegalSpace.under Y) h) := by
  subst h
  exact (Category.comp_id _).symm

end Published2.Links.SegalSpace
