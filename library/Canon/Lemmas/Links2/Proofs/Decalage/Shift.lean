/-
The shifted simplicial spaces of the proofs are the décalage.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.UnderSlice
import Canon.Published2.Decalage.Projection

/-!
# The shifted simplicial spaces of the proofs

A proof about pointed Morita categories shifts simplicial spaces by one vertex, which it puts in
front of the old ones. This is the décalage of simplicial objects, for simplicial sets as the
objects, with the same two maps out of it.

## Main results

* `decalage_eq`, `decalageMap_eq`: the shifted spaces and the maps between them.
* `vertex_eq`: the map to the new first vertex.
* `forget_eq`: the map that forgets the new first vertex.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace Published2.Links.Decalage

/-- The shift functor of the proofs is the official one. -/
theorem shiftUp_eq : HigherCat.shiftUp = Published2.Decalage.shift :=
  rfl

/-- The shifted simplicial space of the proofs is the décalage, for every simplicial space. -/
theorem decalage_eq (X : SimplicialObject SSet.{u}) :
    HigherCat.decalage X = (Published2.Decalage.dec SSet).obj X :=
  rfl

/-- The map of shifted spaces of the proofs is the map of the décalages. -/
theorem decalageMap_eq {X Y : SimplicialObject SSet.{u}} (f : X ⟶ Y) :
    HigherCat.decalageMap f = (Published2.Decalage.dec SSet).map f :=
  rfl

/-- The map to the new first vertex of the proofs is the official one. -/
theorem vertex_eq (X : SimplicialObject SSet.{u}) :
    HigherCat.decalage.vertex X = (Published2.Decalage.vertex SSet).app X :=
  rfl

/-- The map that forgets the new first vertex of the proofs is the official projection. -/
theorem forget_eq (X : SimplicialObject SSet.{u}) :
    HigherCat.decalage.forget X = (Published2.Decalage.proj SSet).app X :=
  rfl

end Published2.Links.Decalage
