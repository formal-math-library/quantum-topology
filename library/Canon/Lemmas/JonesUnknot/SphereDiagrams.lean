/-
The Jones polynomial and the crossing number of a link in the 3-sphere.
-/
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.LinkPoly.JonesLink

/-!
# The Jones polynomial and the crossing number of a link in the 3-sphere

Every link in the 3-sphere has diagrams, and they all have the same Jones polynomial.  The least
number of crossings of a diagram is the crossing number of every link in `ℝ³` that represents the
link of the sphere.

## Main results

* `JonesUnknot.existsUnique_jones`: the Jones polynomial of a link in the 3-sphere.
* `JonesUnknot.isLeast_crossingNumber`: the crossing number of a link in the 3-sphere.
-/

open Diagram
open scoped Manifold

namespace JonesUnknot

variable {n : ℕ} {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- The diagrams of a link in the 3-sphere are those of any link in `ℝ³` that represents it. -/
theorem isDiagramOfSphere_iff (hL : K.IsotopicB L.toSphere) {P : PD} {o : P.Orientation} :
    P.IsDiagramOfSphere o K ↔ P.IsDiagramOf o L :=
  ⟨fun ⟨_, hL', hP⟩ => hP.of_isotopic
    (Knot.Link.isotopic_of_isotopic_toSphere (hL'.symm.trans hL)), fun h => ⟨L, hL, h⟩⟩

/-- **The Jones polynomial of a link in the 3-sphere**: exactly one polynomial is the Jones
polynomial of a diagram of the link. -/
theorem existsUnique_jones
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃! V, ∃ (P : PD) (o : P.Orientation), P.IsDiagramOfSphere o K ∧ LinkPoly.jones P o = V := by
  obtain ⟨L, hL⟩ := K.exists_isotopic_toSphere
  obtain ⟨P, o, hP⟩ := PD.exists_isDiagramOf_link L
  simp only [isDiagramOfSphere_iff hL]
  exact ⟨_, ⟨P, o, hP, rfl⟩, fun _ ⟨_, _, hP', h⟩ =>
    h.symm.trans (LinkPoly.jones_eq_of_isDiagramOf hP' hP)⟩

/-- **The crossing number of a link in the 3-sphere**: the crossing number of a link in `ℝ³` that
represents it is the least number of crossings of its diagrams. -/
theorem isLeast_crossingNumber (hL : K.IsotopicB L.toSphere) :
    IsLeast {c | ∃ (P : PD) (o : P.Orientation), P.IsDiagramOfSphere o K ∧ P.numCrossings = c}
      (Knot.crossingNumber L) := by
  simp only [isDiagramOfSphere_iff hL]
  exact PD.isLeast_numCrossings_crossingNumber L

end JonesUnknot
