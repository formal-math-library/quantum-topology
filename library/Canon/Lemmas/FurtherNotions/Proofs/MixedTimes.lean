import Canon.FoamCategories.Ball.Proofs.LocalComparisons.MixedTimes

/-!
# Cuts at the ends of plain segments

Let every crossing of a diagram shrink at a time of its own.  A plain segment is a single piece, and
where it stops at the corner of a crossing the next piece starts.  So the cut there has the time of
this crossing, and not that of the crossing at the tail of the segment.

## Main results

* `FurtherNotions.start_eq_zero_of_isPlain`: a plain segment is a single piece.
* `FurtherNotions.mixedPoint_succEdge_of_next`: the cut where it stops.
-/

open GlFoam FoamCat FloerLinks SameLink TraceMatching InnerMoves

noncomputable section

namespace FurtherNotions

variable {D : DrawnDiagram} {κ : ℝ} {τ : Fin D.numCrossings → ℝ}

/-- No piece of a plain segment starts after its tail. -/
theorem start_eq_zero_of_isPlain (hκ : IsThin D κ)
    {q : Fin (cutPieces D (straightCuts D κ 0)).card} (hq : D.IsPlain (parent q)) :
    start q = 0 := by
  obtain ⟨hm, -, h1, -⟩ := hκ.isCuts_zero.piece_spec q
  rw [hκ.isShort.plain _ hq, Finset.mem_insert, Finset.mem_singleton] at hm
  exact hm.resolve_right h1.ne

/-- The cut where a plain segment stops at the corner of a crossing is placed by the time of this
crossing. -/
theorem mixedPoint_succEdge_of_next (hκ : IsThin D κ) (hA : CrossingsApart D) {h : CrossingEnd D}
    (hh : h.2 = false) {q : Fin (cutPieces D (straightCuts D κ 0)).card} (hq : parent q = h.next) :
    mixedPoint D κ τ ((cutDiagram D _ hκ.isCuts_zero).succEdge q) =
      outerEnd κ (τ h.crossing) h := by
  have hp : D.IsPlain h.next := h.isPlain_next hA
  have hj := junctionTime_next (τ := τ) hA h
  rw [hh] at hj
  rw [(mixed_track hκ hA (i := .inl h.next) hq ((start_eq_zero_of_isPlain hκ (hq ▸ hp)).trans
    (ends_zero_of_isPlain hp).1.symm)).2, h.outerEnd_eq hA, hh]
  exact congrArg (fun t => point D h.next (highEnd D κ t h.next)) hj

end FurtherNotions

end
