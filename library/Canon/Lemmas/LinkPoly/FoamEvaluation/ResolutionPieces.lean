/-
The segments of a resolution counted and found among the pieces of the diagram.
-/
import Canon.LinkPoly.FoamEvaluation.Resolution

/-!
# Pieces of a resolution

The number of segments of a resolution is the number of pieces present, and each of these is one
of the segments.
-/

namespace GlFoam

namespace ResolutionPieces

open DrawnDiagram

/-- The edges of a resolution are counted by the pieces of nonzero thickness. -/
theorem numEdges_eq_sum (D : DrawnDiagram) (r : D.State) :
    (D.resolution r).numEdges = ∑ x, if D.pieceThickness r x ≠ 0 then 1 else 0 := by
  rw [← D.sum_pieceAt r fun _ => 1]
  simp [resolution]

/-- A piece of nonzero thickness is an edge of the resolution with its ends and thickness. -/
theorem exists_segment (D : DrawnDiagram) (r : D.State) (x : D.Piece)
    (hx : D.pieceThickness r x ≠ 0) :
    ∃ i, (D.resolution r).tail i = D.pieceTail x ∧ (D.resolution r).head i = D.pieceHead x ∧
      (D.resolution r).thickness i = D.pieceThickness r x := by
  have hmem : D.pieceNumber x ∈ D.present r := by
    simp [present, hx]
  have hr : D.pieceNumber x ∈ Set.range ((D.present r).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hmem
  obtain ⟨i, hi⟩ := hr
  refine ⟨i, ?_⟩
  have hxi : D.pieceAt r i = x := by simp [pieceAt, hi]
  exact ⟨by simp [resolution, hxi], by simp [resolution, hxi], by simp [resolution, hxi]⟩

end ResolutionPieces

end GlFoam
