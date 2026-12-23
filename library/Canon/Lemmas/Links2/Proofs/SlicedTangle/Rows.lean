import Canon.Lemmas.Links2.Proofs.SlicedTangle.Layers
import Canon.Topology.Knot.BottomTangle.Hopf

/-!
# Slices and rows of fundamental tangles

The diagrams of bottom tangles are pasted from rows of fundamental tangles, listed from the top down
and without directions. A slice without coupon shows such a row: one crossing, minimum or maximum
between vertical lines. Adding vertical strands to all slices of a word adds vertical lines to all
its rows.

## Main results

* `Published2.Links.SlicedTangle.rows_map_whisker`: `Slice.whisker` and `DiagramPiece.whisker`
  agree on the rows of every word of slices.
-/

namespace Published2.Links.SlicedTangle

open Canon (TangleEnd)
open Canon.SlicedTangle (Generator Slice NoCoupon)

universe u

variable {κ : Type u} {m : ℕ}

/-- The fundamental tangle of an elementary tangle. The first strand of a crossing runs from the
bottom left to the top right, so the crossing is `positive` when that strand is on top. -/
def fundamental : Generator κ (NoCoupon κ) → FundamentalTangle
  | .crossing _ _ o => .cross o
  | .cup _ => .localMin
  | .cap _ => .localMax
  | .coupon box => nomatch box

/-- The row of a slice: its elementary tangle between vertical lines. -/
def row (x : Slice κ (NoCoupon κ)) : List (DiagramPiece m) :=
  .replicate x.left.length (.inl .vertical) ++ [.inl (fundamental x.gen)] ++
    .replicate x.right.length (.inl .vertical)

/-- The row of a slice has the end points of the slice on its bottom line and on its top line. -/
theorem sum_arity_row (x : Slice κ (NoCoupon κ)) :
    ((row (m := m) x).map fun t => t.arity.2).sum = x.src.length ∧
      ((row (m := m) x).map fun t => t.arity.1).sum = x.tgt.length := by
  obtain ⟨l, g, r⟩ := x
  cases g with
  | coupon box => exact nomatch box
  | crossing a b o =>
    cases o <;> simp [row, fundamental, FundamentalTangle.cross, DiagramPiece.arity,
      FundamentalTangle.arity, Slice.src, Slice.tgt, Generator.src, Generator.tgt] <;> omega
  | cup a | cap a =>
    simp [row, fundamental, DiagramPiece.arity, FundamentalTangle.arity, Slice.src, Slice.tgt,
      Generator.src, Generator.tgt]
    try omega

/-- The rows of a word of slices, from the top down. -/
def rows (w : List (Slice κ (NoCoupon κ))) : List (List (DiagramPiece m)) := (w.map row).reverse

/-- **Vertical strands on both sides of all slices of a word are vertical lines on both sides of all
its rows.** -/
theorem rows_map_whisker (w : List (Slice κ (NoCoupon κ))) (l r : List (TangleEnd κ)) :
    rows (m := m) (w.map (Slice.whisker · l r)) =
      DiagramPiece.whisker l.length r.length (rows w) := by
  have h : ∀ x : Slice κ (NoCoupon κ), row (m := m) (x.whisker l r) =
      .replicate l.length (.inl .vertical) ++ row x ++ .replicate r.length (.inl .vertical) := by
    intro x
    simp only [row, Slice.whisker, List.length_append, ← List.replicate_append_replicate,
      List.append_assoc]
  simp [rows, DiagramPiece.whisker, h, Function.comp_def]

end Published2.Links.SlicedTangle
