import Canon.Diagram.SphereProjection
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.GaussDiagram.StateSum
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.LinkPoly.JonesLink

/-!
# The Jones polynomial from a Gauss diagram of a knot without direction

A plane diagram of a knot in the 3-sphere is a diagram of the knot or of its reverse. Both have the
same Jones polynomial, which is the sum over the states of the Gauss diagram.

## Main results

* `Published3.jones_eq_sum_states`: the Jones polynomial from the Gauss diagram.
-/

open scoped Manifold

attribute [local instance 2000] chartedSpaceSelf

namespace Published3

open LaurentPolynomial

/-- Let `D` be a plane diagram of the image of the knot `L` in the 3-sphere, in any direction, and
`G` the Gauss diagram of `D`. The sum over the states of `G` is the Jones polynomial of `L`. -/
theorem jones_eq_sum_states {D : Diagram.PlaneDiagram 1} {G : GaussDiagramB 1}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hD : D.IsDiagramOfSphere L.toSphere)
    (hG : D.HasGaussDiagram G) {P : Diagram.PD} {o : P.Orientation} (hP : P.IsDiagramOf o L) :
    eval₂ (C : ℤ →+* ℤ[T;T⁻¹]) (isUnit_T 2).unit (LinkPoly.jones P o) =
      (((-1 : ℤˣ) ^ G.writhe : ℤˣ) : ℤ) • (T (3 * G.writhe) *
        ∑ s : G.State, T (-G.stateWeight s) * (-T (-2) - T 2) ^ (G.stateCircles s - 1)) := by
  obtain ⟨L', ⟨L'', hL, hL''⟩, hLL⟩ := hD
  obtain ⟨P', o', hP'⟩ := Diagram.PD.exists_presents D
  have hd : P'.IsDiagramOf o' L' := ⟨D, hP', L'', hL, hL''⟩
  rw [← GaussDiagramB.jones_eq_sum_states_of_presents hG hL'' hP']
  congr 1
  rcases Knot.Link.unorientedEquivalent_iff.1 (Knot.Link.unorientedEquivalent_toSphere_iff.1 hLL)
    with h | h
  · exact LinkPoly.jones_eq_of_isDiagramOf hP (hd.of_isotopic h)
  · obtain ⟨o'', ho⟩ := Diagram.PD.Orientation.exists_reverse o'
    exact (LinkPoly.jones_eq_of_isDiagramOf hP ((hd.reverse ho).of_isotopic h)).trans
      (LinkPoly.jones_eq_of_out_eq_not P' o' o'' ho)

end Published3
