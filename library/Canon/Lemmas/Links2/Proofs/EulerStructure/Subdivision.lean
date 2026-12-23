/-
Finite cellular subdivisions of a CW space: the version of the proofs and the official one.
-/
import Canon.EulerStructure.Combinatorial
import Canon.Other.Proofs.Manifold.Torsion.Subdivision

/-!
# Cellular subdivisions of the two parts of the library

`Canon.CellularSubdivision X` bundles a second CW structure on the space `X`, with finitely many
cells, each open cell of which lies in an open cell of the given structure.  Officially
`Topology.CWComplex.IsSubdivision cw' cw` is a relation between any two CW structures on a space.
The bundled subdivisions are exactly the finite CW structures that stand in this relation to the
given one.

## Main results

* `Published2.Links.EulerStructure.cellularSubdivisionEquiv`: the subdivisions as a subtype.
* `Published2.Links.EulerStructure.isSubdivision_iff_exists`: the relation for a finite structure.
-/

open Topology

namespace Published2.Links.EulerStructure

variable {X : Type} [TopologicalSpace X]

/-- **The bundled cellular subdivisions of a CW space are the finite CW structures on it that are
official subdivisions of the given structure**; the correspondence keeps the structure. -/
def cellularSubdivisionEquiv (cw : CWComplex (Set.univ : Set X)) :
    Canon.CellularSubdivision X ≃ { cw' : CWComplex (Set.univ : Set X) //
      CWComplex.IsSubdivision cw' cw ∧ Finite (Σ n, cw'.cell n) } where
  toFun X' := ⟨X'.cw, fun n b =>
    have ⟨a, ha⟩ := X'.exists_openCell_subset n b
    ⟨a.1, a.2, ha⟩, X'.finite⟩
  invFun c := ⟨c.1, c.2.2, fun n b =>
    have ⟨m, a, ha⟩ := c.2.1 n b
    ⟨⟨m, a⟩, ha⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_cellularSubdivisionEquiv (cw : CWComplex (Set.univ : Set X))
    (X' : Canon.CellularSubdivision X) : (cellularSubdivisionEquiv cw X' : CWComplex _) = X'.cw :=
  rfl

/-- A CW structure with finitely many cells is an official subdivision of another one exactly when
it is the finer structure of a bundled cellular subdivision. -/
theorem isSubdivision_iff_exists (cw' cw : CWComplex (Set.univ : Set X))
    (h : Finite (Σ n, cw'.cell n)) :
    CWComplex.IsSubdivision cw' cw ↔ ∃ X' : Canon.CellularSubdivision X, X'.cw = cw' :=
  ⟨fun hs => ⟨(cellularSubdivisionEquiv cw).symm ⟨cw', hs, h⟩, rfl⟩, by
    rintro ⟨X', rfl⟩
    exact (cellularSubdivisionEquiv cw X').2.1⟩

end Published2.Links.EulerStructure
