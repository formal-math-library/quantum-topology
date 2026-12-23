/-
Moves of a diagram inside a disc.
-/
import Canon.Lemmas.FloerLinks.SameLink.Reposition
import Canon.Lemmas.FloerLinks.SmallMove.Subdivision
import Canon.Lemmas.FloerLinks.TraceMatching.FreeArcs
import Canon.Lemmas.FoamCategories.Lasagna.Insertion

/-!
# Moves inside a disc

A diagram is changed inside a disc by cutting segments there, by joining them again and by moving
corners there along paths of positions, while it stays the same outside.  A chain of such moves
comes with a map of the points of the first diagram to those of the last, given up to sliding
along the arcs between crossings, so that the chain can be compared with an isotopy of the plane.

## Main definitions

* `FloerLinks.InnerMoves.SlidesTo`: a map of the points of one diagram to those of another.
* `FloerLinks.InnerMoves.InnerChain`: chains of moves inside the disc.

This file contains helper definitions only.
-/

open Set GlFoam FoamCat

noncomputable section

namespace FloerLinks.InnerMoves

open SameLink TraceMatching

/-- The map is continuous on the points of `D` and sends those at which no two segments cross to
such points of `D'`. -/
def SlidesTo (D D' : DrawnDiagram) (s : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ContinuousOn s (diagramSupport D) ∧ MapsTo s (freeSupport D) (freeSupport D')

/-- Chains of moves of the part of a diagram in the disc `U`, which has `m` crossings outside,
with the map of points along them. -/
inductive InnerChain (U : Set (ℝ × ℝ)) (m : ℕ) :
    DrawnDiagram → DrawnDiagram → (ℝ × ℝ → ℝ × ℝ) → Prop
  /-- The empty chain. -/
  | refl (D : DrawnDiagram) : InnerChain U m D D id
  /-- Segments in the disc are cut. -/
  | cut {D D' : DrawnDiagram} {p : Fin D'.numEdges → Fin D.numEdges}
      {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} :
      AgreeOutside D D' U m → CrossingsApart D → CrossingsApart D' →
        IsSegmentSubdivision D D' p σ → InnerChain U m D D' id
  /-- Cut segments in the disc are joined again. -/
  | uncut {D D' : DrawnDiagram} {p : Fin D.numEdges → Fin D'.numEdges}
      {σ : Fin D'.numCrossings ≃ Fin D.numCrossings} :
      AgreeOutside D D' U m → CrossingsApart D → CrossingsApart D' →
        IsSegmentSubdivision D' D p σ → InnerChain U m D D' id
  /-- The corners move along a path of positions, the diagram staying the same outside the disc,
  reaching the rim only where it leaves the disc, and every point stays on its segment. -/
  | move {D : DrawnDiagram} (T : ℝ → Fin D.numEdges → ℝ × ℝ)
      (hT : ∀ t ∈ Icc (0 : ℝ) 1, IsPosition D (T t)) (s : ℝ × ℝ → ℝ × ℝ) :
      CrossingsApart D → ContinuousOn T (Icc 0 1) →
      (∀ t (ht : t ∈ Icc (0 : ℝ) 1),
        AgreeOutside (reposition D (T 0) (hT 0 (left_mem_Icc.2 zero_le_one)))
          (reposition D (T t) (hT t ht)) U m) →
      (∀ t (ht : t ∈ Icc (0 : ℝ) 1), TouchesRimAtEnds (reposition D (T t) (hT t ht)) U) →
      SlidesTo (reposition D (T 0) (hT 0 (left_mem_Icc.2 zero_le_one)))
        (reposition D (T 1) (hT 1 (right_mem_Icc.2 zero_le_one))) s →
      (∀ e, MapsTo s (movedSegment D (T 0) e) (movedSegment D (T 1) e)) →
      InnerChain U m (reposition D (T 0) (hT 0 (left_mem_Icc.2 zero_le_one)))
        (reposition D (T 1) (hT 1 (right_mem_Icc.2 zero_le_one))) s
  /-- Chains one after the other. -/
  | trans {D D' D'' : DrawnDiagram} {s s' : ℝ × ℝ → ℝ × ℝ} :
      InnerChain U m D D' s → InnerChain U m D' D'' s' → InnerChain U m D D'' (s' ∘ s)

end FloerLinks.InnerMoves

end
