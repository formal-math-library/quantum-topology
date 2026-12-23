/-
Rasmussen's invariant is an invariant of concordance.
-/
import Canon.Lemmas.Lee.PlaneMovieInvariance
import Canon.Lemmas.Knot.Concordance.Movie
import Canon.Lemmas.Khovanov.DiagramIndependence

/-!
# Rasmussen's invariant of concordant knots

A concordance between two knots of the 3-sphere gives a movie of plane diagrams from a diagram
of the first knot to a diagram of the second, whose surface is a connected surface of Euler
characteristic zero (`Knot.Concordant.exists_planeMovie_sphere`).  Every step of the movie is
followed on labelled codes of the plane diagrams (`Diagram.PlaneDiagram.IsCodeOf`), and along
such a movie Rasmussen's invariant does not decrease (`KhovanovB.rasmussenS_le_of_planeMovie`).
As concordance is symmetric and the invariant does not depend on the diagram, concordant knots
have the same invariant (`KhovanovB.rasmussenS_eq_of_concordant`).
-/

open scoped Manifold

namespace KhovanovB

open Diagram Diagram.PD

/-- Rasmussen's invariant does not decrease along a concordance. -/
private theorem rasmussenS_le_of_concordant
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : Knot.Concordant K K') {D D' : PD} {o : D.Orientation} {o' : D'.Orientation}
    (hD : D.IsDiagramOfSphere o K) (hD' : D'.IsDiagramOfSphere o' K') :
    rasmussenS D o ≤ rasmussenS D' o' := by
  obtain ⟨k, k', M, D₀, D₁, hK, hK', h0, hN, hD₀, hD₁, he, hM⟩ := h.exists_planeMovie_sphere
  obtain ⟨X₀, hX₀⟩ := D₀.exists_isCodeOf (ℓ := fun _ => (0 : ℕ))
    (Function.injective_of_subsingleton _)
  obtain ⟨ℓ, X, hX, hle⟩ := rasmussenS_le_of_planeMovie M hM he h0 hN hX₀
  rw [rasmussenS_eq_of_isDiagramOfSphere hD ⟨k, hK, hX₀.isDiagramOf hD₀⟩,
    rasmussenS_eq_of_isDiagramOfSphere hD' ⟨k', hK', hX.isDiagramOf hD₁⟩]
  exact hle

/-- **Rasmussen's invariant is an invariant of concordance.**  Concordant knots of the
3-sphere have the same invariant `s`, read off any of their oriented diagrams. -/
theorem rasmussenS_eq_of_concordant
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : Knot.Concordant K K') {D D' : PD} {o : D.Orientation} {o' : D'.Orientation}
    (hD : D.IsDiagramOfSphere o K) (hD' : D'.IsDiagramOfSphere o' K') :
    rasmussenS D o = rasmussenS D' o' :=
  le_antisymm (rasmussenS_le_of_concordant h hD hD') (rasmussenS_le_of_concordant h.symm hD' hD)

end KhovanovB
