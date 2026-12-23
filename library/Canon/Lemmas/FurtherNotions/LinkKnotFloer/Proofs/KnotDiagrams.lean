/-
Lemmas only: reference diagrams of a knot.
-/
import Canon.FloerAnalysis.MoveSequence
import Canon.Lemmas.FloerAnalysis.BP.MoveChain

/-!
# Reference diagrams

Moves through admissible diagrams lead from a reference diagram of a knot to all its admissible
diagrams.

## Main definitions

* `FurtherNotions.LinkKnotFloer.IsReference o K P p`: the diagram `P` with the second basepoint `p` is
  filtered, and moves lead from it to all admissible diagrams of the knot `K`.
-/

open FloerAnalysis FloerAnalysis.BP
open scoped Manifold ContDiff

namespace FurtherNotions.LinkKnotFloer

/-- The diagram `P` with the second basepoint `p` is admissible and filtered, and moves through
admissible diagrams lead from it to every admissible diagram of the knot `K`. -/
structure IsReference {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y) (K : Knot.Link (𝓡 3) Y 1) (P : PointedDiagram)
    (p : P.Surface) : Prop where
  /-- The diagram is admissible and filtered. -/
  isFiltered : IsFiltered ⟨P, {p}⟩
  /-- Moves lead to every diagram of the knot. -/
  areJoined : ∀ (D : PointedDiagram) (z : D.Surface), D.k = 1 →
    D.IsKnotDiagramOf o (fun _ => z) K → D.IsAdmissible → P.AreJoinedByAdmissibleMoves {p} D {z}

end FurtherNotions.LinkKnotFloer
