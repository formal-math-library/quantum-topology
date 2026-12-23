/-
The carrier of a cell of a cellular subdivision: the version of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.EulerStructure.Subdivision
import Canon.Published2.CellularSubdivision

/-!
# The carrier of a cell of a cellular subdivision

Both `Canon.CellularSubdivision.carrier` and the official `Published2.CellularSubdivision.carrier`
give the cell of a CW structure whose open cell contains a given open cell of a subdivision.  They
agree for every finite subdivision.
-/

open Topology

namespace Published2.Links.EulerStructure

variable {X : Type} [TopologicalSpace X]

/-- **The carrier of a cell of a finite cellular subdivision is the official one.** -/
theorem carrier_eq [cw : CWComplex (Set.univ : Set X)] (X' : Canon.CellularSubdivision X)
    (b : Σ n, X'.cw.cell n) :
    X'.carrier b = CellularSubdivision.carrier (cellularSubdivisionEquiv cw X').2.1 b := by
  have hb : X'.cw.map b.1 b.2 0 ∈ X'.cw.map b.1 b.2 '' Metric.ball 0 1 :=
    ⟨0, Metric.mem_ball_self one_pos, rfl⟩
  exact (CWComplex.subdivisionParent_eq_of_mem X'.cw cw (cellularSubdivisionEquiv cw X').2.1 hb
    (X'.openCell_subset b hb)).symm

end Published2.Links.EulerStructure
