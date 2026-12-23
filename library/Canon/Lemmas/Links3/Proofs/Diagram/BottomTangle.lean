import Canon.Bridge.Proofs.Diagram.DiagramWord
import Canon.Bridge.Proofs.Diagram.SlicedColours
import Canon.Diagram.BottomTangleLinkingMatrix

/-!
# The two kinds of bottom tangle diagrams

A bottom tangle is drawn by a word of rows of undirected elementary pieces, or by a path of
directed slices, each with one crossing, maximum or minimum. A word draws a path of slices when
the path lists the pieces of the word from the bottom up, with directions at their ends that go
on along the strands. Every path of slices to the empty line is drawn by a word, and the word is
one of a bottom tangle exactly when the path is a bottom tangle diagram. The linking matrix of the
word vanishes exactly when this diagram has zero linking matrix.

## Main definitions

* `Published3.Links.Draws`: the relation between a word and a path of slices that it draws.

## Main results

* `Published3.Links.exists_draws`: every path of slices is drawn by a word.
* `Published3.Links.isBottomTangle_iff_of_draws`: the two kinds of bottom tangle diagrams agree.
* `Published3.Links.hasZeroLinkingMatrix_iff_of_draws`: so do the two notions of zero linking
  matrix.
-/

namespace Published3.Links

open Canon Canon.SlicedTangle Canon.BottomTangleDiagram Diagram Diagram.Sliced

variable {n : ℕ} {w : List (List Elementary)}

/-- The word `w`, with suitable directions at the points between its rows, is the sliced diagram
`d`: the directions agree along each vertical strand and each strand of a crossing, they are
opposite at the two ends of a maximum or a minimum, they are those of `d` on the lowest line, and
the crossings, maxima and minima of `w`, read from the bottom up and from the left to the right,
each with the vertical strands beside it, are the slices of `d`. -/
def Draws (w : List (List Elementary)) {s : List (TangleEnd Unit)}
    (d : SlicedTangle Unit (NoCoupon Unit) s []) : Prop :=
  IsSliced w s.length 0 ∧ ∃ dir : ℕ × ℕ → TangleEnd Unit,
    (∀ P ∈ wordPieces 0 w, P.Oriented dir) ∧
      (linePoints w.length s.length).map dir = s ∧ toSlices dir (wordPieces 0 w) = d.slices

/-- Every sliced diagram without end points on its upper line is drawn by a word. -/
theorem exists_draws {s : List (TangleEnd Unit)} (d : SlicedTangle Unit (NoCoupon Unit) s []) :
    ∃ w, Draws w d := by
  obtain ⟨w, dir, hsl, ho, hb, hd⟩ := exists_word_of_isPath d.isPath
  exact ⟨w, hsl, dir, ho, hb, hd⟩

theorem length_bottomEnds (n : ℕ) : (bottomEnds n).length = 2 * n := by
  simp [Nat.mul_comm]

/-- The word of a bottom tangle draws its diagram and no other sliced diagram. -/
theorem draws_iff_toDiagram_eq (hw : IsBottomTangle w n)
    {d : SlicedTangle Unit (NoCoupon Unit) (bottomEnds n) []} :
    Draws w d ↔ hw.toDiagram.diagram = d := by
  refine ⟨fun ⟨_, dir, ho, hb, hd⟩ => SlicedTangle.ext (Eq.trans ?_ hd), ?_⟩
  · rw [length_bottomEnds] at hb
    have h := (colour_of_slices (T := hw.toDiagram) hw.1 rfl
      (χ := fun x => decide (pointDir w n x = dir x)) fun P hP =>
        (hw.oriented (mem_of_mem_wordPieces hP)).constant_decide_eq (ho P hP)).2 true fun q hq => by
      have := List.getElem_of_eq (hw.pointDir_bottom.trans hb.symm) (i := q)
        (by simpa [linePoints] using hq)
      simpa [linePoints] using this
    exact congrArg List.flatten (List.map_congr_left fun P hP =>
      P.slices_congr fun x hx => of_decide_eq_true (h P hP x hx))
  · rintro rfl
    refine ⟨(length_bottomEnds n).symm ▸ hw.1, pointDir w n,
      fun P hP => hw.oriented (mem_of_mem_wordPieces hP), ?_, rfl⟩
    rw [length_bottomEnds]
    exact hw.pointDir_bottom

/-- A word that draws a sliced diagram is one of an `n`-component bottom tangle exactly when the
sliced diagram is that of an `n`-component bottom tangle. -/
theorem isBottomTangle_iff_of_draws {d : SlicedTangle Unit (NoCoupon Unit) (bottomEnds n) []}
    (h : Draws w d) : IsBottomTangle w n ↔ ∃ T : BottomTangleDiagram n, T.diagram = d := by
  refine ⟨fun hw => ⟨hw.toDiagram, (draws_iff_toDiagram_eq hw).1 h⟩, ?_⟩
  rintro ⟨T, rfl⟩
  obtain ⟨hsl, dir, -, -, hd⟩ := h
  exact isBottomTangle_of_slices (length_bottomEnds n ▸ hsl) hd

/-- The linking matrix of a word vanishes exactly when the bottom tangle diagram drawn by the word
has zero linking matrix. -/
theorem hasZeroLinkingMatrix_iff_of_draws {T : BottomTangleDiagram n} (h : Draws w T.diagram) :
    T.HasZeroLinkingMatrix ↔ bottomTangleLinkingMatrix w n = 0 := by
  have hw : IsBottomTangle w n := (isBottomTangle_iff_of_draws h).2 ⟨T, rfl⟩
  obtain rfl : hw.toDiagram = T := by
    have hd := (draws_iff_toDiagram_eq hw).1 h
    obtain ⟨d, hbij, hpair⟩ := T
    subst hd
    rfl
  refine ⟨fun h0 => ?_, hw.hasZeroLinkingMatrix_toDiagram⟩
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
    obtain ⟨g, -, hg⟩ := hw.toDiagram.exists_injective_pieceCrossings
      hw.isPath_colouredSlices hw.map_colouredSlices
    ext i j
    rw [bottomTangleLinkingMatrix, ← hw.labelCrossings_colouredSlices, ← hg,
      h0.pieceCrossings_eq_zero]
    simp

end Published3.Links
