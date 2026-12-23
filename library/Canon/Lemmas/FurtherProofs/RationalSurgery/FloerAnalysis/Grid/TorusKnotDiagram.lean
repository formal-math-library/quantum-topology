/-
The torus diagram of a grid diagram as an abstract diagram of the knots it presents.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Grid.PresentedDiagram

/-!
# The torus diagram of a presented knot

The pointed diagram of the transpose of a grid diagram on the torus of two angles, with the
centres of the squares of the `X`s as the further basepoints, is a diagram of every knot that
the grid diagram presents (Manolescu, Ozsváth and Sarkar, Section 3).

## Main results

* `FloerAnalysis.Grid.isKnotDiagramOf_torusDiagram`: the torus diagram is a diagram of the knot.
-/

open Set Metric
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Grid

open _root_.FloerAnalysis.Grid

/-- **The torus diagram of a presented knot**: if `G` presents `K`, the pointed diagram of the
transpose of `G` with the centres of the squares of its `X`s is a diagram of `K`. -/
theorem isKnotDiagramOf_torusDiagram {n : ℕ} (hn : n ≠ 0) {G : _root_.Grid.Diagram n}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hK : G.Presents K) :
    (torusDiagram G.transpose hn).IsKnotDiagramOf (Manifold.sphereOrientation 3)
      (fun i => squareCentre n i (G.transpose.X i)) K := by
  obtain ⟨φ, -, hc, hd⟩ := exists_knotDiagram_of_presents hn hK
  exact ⟨_, _, φ ∘ cliffordInclusion, hc, hd⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.Grid
