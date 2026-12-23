import Canon.Bridge.Proofs.FactorizationHomology.Configurations.PlaneTuples
import Canon.Topology.ConfigurationSpace.Maps

/-!
# Tuples of distinct points of the plane

The proof of excision for factorization homology moves tuples of `r` distinct points of the plane.
The space of these tuples is the official configuration space of the maps from a set with `r`
elements to the plane, for every `r`: the points are the same and so are the open sets. Hence the
two spaces have the same paths and the same fundamental groupoid.

## Main results

* `Published2.Links.FactorizationHomology.planeTuple_eq`
* `Published2.Links.FactorizationHomology.isOpen_planeTuple_iff`
-/

namespace Published2.Links.FactorizationHomology

open _root_.FactorizationHomology.Bridge

/-- For every `r`, the space of `r`-tuples of distinct points of the plane that the proof uses is
the official configuration space `Conf(Fin r; ℂ)`: the two topological spaces are equal. -/
theorem planeTuple_eq (r : ℕ) :
    TopCat.of (PlaneTuple r) = TopCat.configurationSpace (Fin r) ℂ :=
  rfl

/-- A set of tuples is open in the space of the proof exactly if it is open in the official
configuration space, that is, exactly if it is cut out by an open set of all maps `Fin r → ℂ`. -/
theorem isOpen_planeTuple_iff {r : ℕ} (U : Set (PlaneTuple r)) :
    IsOpen U ↔ IsOpen (X := TopCat.configurationSpace (Fin r) ℂ) U :=
  Iff.rfl

end Published2.Links.FactorizationHomology
