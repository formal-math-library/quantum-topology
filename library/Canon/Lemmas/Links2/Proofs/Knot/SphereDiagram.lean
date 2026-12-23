import Canon.Bridge.Proofs.Diagram.Represents
import Canon.Lemmas.Diagram.Presents

/-!
# Diagrams of links in the sphere

The proofs draw a link of `ℝ³`, run in the time one, by unoriented codes.  Officially a code with a
direction is a diagram of a link in the `3`-sphere.  For the image in the sphere of a link of `ℝ³`
the two notions agree.

## Main results

* `Published2.Links.SphereDiagram.exists_isDiagramOfSphere_iff`
-/

open scoped Manifold

namespace Published2.Links.SphereDiagram

/-- A code is, with some direction, a diagram of the image in the `3`-sphere of a link of `ℝ³`
exactly when an unoriented code of the proofs that differs from it by a renumbering represents the
link, run in the time one. -/
theorem exists_isDiagramOfSphere_iff {n : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {P : Diagram.PD}
    {D : Canon.UnorientedDiagram} (hD : P.toUnoriented.IsIso D) :
    (∃ o : P.Orientation, P.IsDiagramOfSphere o L.toSphere) ↔ D.Represents L.toPeriodOne := by
  rw [exists_congr fun _ => Diagram.PD.isDiagramOfSphere_toSphere_iff,
    Diagram.PD.exists_isDiagramOf_iff_represents]
  exact ⟨fun h => h.of_isIso hD, fun h => h.of_isIso hD.symm⟩

end Published2.Links.SphereDiagram
