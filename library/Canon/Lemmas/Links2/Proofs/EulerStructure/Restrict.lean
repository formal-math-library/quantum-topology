/-
The induced subdivision of a subcomplex: the version of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.EulerStructure.Subdivision
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Subdivision.Cells
import Canon.Published2.InducedSubdivision

/-!
# The induced subdivision of a subcomplex

For a finite cellular subdivision of a CW complex and a subcomplex `E` both
`Canon.CellularSubdivision.restrict` and the official `Published2.CellularSubdivision.restrict` give
the subcomplex of the subdivision that has the same points as `E`.  They agree for every finite
subdivision and every subcomplex of a Hausdorff space.
-/

open Topology

namespace Published2.Links.EulerStructure

/-- **The subdivision of a subcomplex induced by a finite cellular subdivision is the official
one.** -/
theorem restrict_eq {X : Type} [TopologicalSpace X] [T2Space X]
    [cw : CWComplex (Set.univ : Set X)] (X' : Canon.CellularSubdivision X)
    (E : RelCWComplex.Subcomplex (Set.univ : Set X)) :
    X'.restrict E = CellularSubdivision.restrict (cellularSubdivisionEquiv cw X').2.1 E :=
  SetLike.coe_injective rfl

end Published2.Links.EulerStructure
