/-
The pieces of all resolutions of a drawn diagram, cut.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeArcs
import Canon.Lemmas.LinkPoly.FoamEvaluation.LadderOrientation
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Analysis.Convex.Between

/-!
# Cut pieces

All resolutions of a diagram are made of the plain segments and the pieces of the ladders.  Every
segment of the diagram is carried by one of these, a plain one by itself and one of a crossing by
the piece that leaves the ladder to its end.  Cut each carrier into equal bits: the ends of the
bits, the inner points of the ladders, the middles of all bits and pieces and the centres of the
ladders are different points of the plane.

* `GlFoam.DrawnDiagram.piece_meet_of_isPossible`: any two pieces meet at most in common ends.
* `GlFoam.DrawnDiagram.carrier`: the piece carrying a segment.
* `GlFoam.DrawnDiagram.CutBit`, `GlFoam.DrawnDiagram.Spot`: the bits and the points at their ends.
* `GlFoam.DrawnDiagram.spotPoint_srcSpot`, `GlFoam.DrawnDiagram.spotPoint_tgtSpot`: the ends.
* `GlFoam.DrawnDiagram.markPoint_injective`: the points differ.
-/

namespace GlFoam

namespace DrawnDiagram

variable (D : DrawnDiagram)

/-- The piece occurs in some resolution. -/
def IsPossible (x : D.Piece) : Prop :=
  ∀ e, x = .inl e → D.IsPlain e

/-- The choice at a crossing that shows a piece of its ladder. -/
noncomputable def showing (c : Fin D.numCrossings) (i : Fin 8) :
    Fin (min (D.leftColour c) (D.rightColour c) + 1) :=
  if i = 3 then 0 else Fin.last _

/-- A piece is present where the choice at its crossing shows it. -/
theorem pieceThickness_ne_zero_of_showing {x : D.Piece} (hx : D.IsPossible x)
    (f : Fin D.numCrossings → Fin 8) (hf : ∀ c i, x = .inr (c, i) → f c = i) :
    D.pieceThickness (fun c => D.showing c (f c)) x ≠ 0 := by
  rcases x with e | ⟨c, i⟩
  · simp [pieceThickness, hx e rfl, (D.colour_pos e).ne']
  · have := D.leftColour_pos c
    have := D.rightColour_pos c
    simp only [pieceThickness, Sum.elim_inr, rung, hf c i rfl]
    fin_cases i <;> simp [ladderLabel, showing] <;> omega

/-- Two pieces of resolutions meet at most in common ends. -/
theorem piece_meet_of_isPossible {x y : D.Piece} (hxy : x ≠ y) (hx : D.IsPossible x)
    (hy : D.IsPossible y) :
    segment ℝ (D.pieceTail x) (D.pieceHead x) ∩ segment ℝ (D.pieceTail y) (D.pieceHead y) ⊆
      ({D.pieceTail x, D.pieceHead x} : Set (ℝ × ℝ)) ∩ {D.pieceTail y, D.pieceHead y} := by
  classical
  have key : ∀ f : Fin D.numCrossings → Fin 8, (∀ c i, x = .inr (c, i) → f c = i) →
      (∀ c i, y = .inr (c, i) → f c = i) → _ := fun f hfx hfy =>
    D.piece_meet (fun c => D.showing c (f c)) hxy (D.pieceThickness_ne_zero_of_showing hx f hfx)
      (D.pieceThickness_ne_zero_of_showing hy f hfy)
  rcases x with e | ⟨c, i⟩ <;> rcases y with e' | ⟨c', j⟩
  · exact key (fun _ => 0) (fun c i h => by simp at h) (fun c i h => by simp at h)
  · exact key (fun _ => j) (fun c i h => by simp at h) (fun c i h => by simp_all)
  · exact key (fun _ => i) (fun c i h => by simp_all) (fun c i h => by simp at h)
  · by_cases hc : c = c'
    · subst hc
      exact ladder_meet (D.strands_cross c).1 (D.strands_cross c).2 (by simpa using hxy)
    · refine key (fun d => if d = c then i else j) (fun d k h => ?_) (fun d k h => ?_)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Sum.inr_injective h)
        exact if_pos rfl
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Sum.inr_injective h)
        exact if_neg (Ne.symm hc)

/-- A point inside one piece is on no other. -/
theorem eq_of_mem_openSegment {x y : D.Piece} (hx : D.IsPossible x) (hy : D.IsPossible y)
    {z : ℝ × ℝ} (hz : z ∈ openSegment ℝ (D.pieceTail x) (D.pieceHead x))
    (hz' : z ∈ segment ℝ (D.pieceTail y) (D.pieceHead y)) : x = y := by
  by_contra h
  rcases (D.piece_meet_of_isPossible h hx hy ⟨openSegment_subset_segment _ _ _ hz, hz'⟩).1 with
    rfl | rfl
  · exact D.pieceTail_ne_pieceHead x (left_mem_openSegment_iff.1 hz)
  · exact D.pieceTail_ne_pieceHead x (right_mem_openSegment_iff.1 hz)

/-- An end of a piece is inside none. -/
theorem end_not_mem_openSegment {x y : D.Piece} (hx : D.IsPossible x) (hy : D.IsPossible y)
    {z : ℝ × ℝ} (hz : z = D.pieceTail y ∨ z = D.pieceHead y) :
    z ∉ openSegment ℝ (D.pieceTail x) (D.pieceHead x) := by
  intro h
  obtain rfl : x = y := D.eq_of_mem_openSegment hx hy h <| by
    rcases hz with rfl | rfl
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  rcases hz with rfl | rfl
  exacts [D.pieceTail_ne_pieceHead x (left_mem_openSegment_iff.1 h),
    D.pieceTail_ne_pieceHead x (right_mem_openSegment_iff.1 h)]

/-- The centre of a ladder lies in the quadrilateral of its crossing. -/
theorem ladderMid_mem_hull (c : Fin D.numCrossings) :
    D.ladderMid c ∈ convexHull ℝ ({D.tail (D.overEdge c), D.head (D.overEdge c),
      D.tail (D.underEdge c), D.head (D.underEdge c)} : Set (ℝ × ℝ)) := by
  have hc := convex_convexHull ℝ ({D.tail (D.overEdge c), D.head (D.overEdge c),
    D.tail (D.underEdge c), D.head (D.underEdge c)} : Set (ℝ × ℝ))
  rw [show D.ladderMid c = midpoint ℝ (midpoint ℝ (D.node c 4) (D.node c 6))
      (midpoint ℝ (D.node c 5) (D.node c 7)) by
    obtain ⟨e₄, e₅, e₆, e₇⟩ := D.node_inner_eq c
    simp only [e₄, e₅, e₆, e₇, halfway, ladderMid, ladderCentre, midpoint_eq_smul_add,
      Prod.ext_iff]
    constructor <;> simp <;> ring]
  exact hc.segment_subset
    (hc.segment_subset (D.node_mem_hull c 4) (D.node_mem_hull c 6) (midpoint_mem_segment _ _))
    (hc.segment_subset (D.node_mem_hull c 5) (D.node_mem_hull c 7) (midpoint_mem_segment _ _))
    (midpoint_mem_segment _ _)

/-- The centre of a ladder is no corner. -/
theorem ladderMid_ne_corner (c : Fin D.numCrossings) :
    D.ladderMid c ∉ ({D.tail (D.overEdge c), D.head (D.overEdge c), D.tail (D.underEdge c),
      D.head (D.underEdge c)} : Set (ℝ × ℝ)) := by
  intro h
  obtain ⟨k, hk, e⟩ := D.exists_corner c h
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  exacts [D.ladderMid_not_mem c 0 (e ▸ left_mem_segment ℝ _ _),
    D.ladderMid_not_mem c 1 (e ▸ left_mem_segment ℝ _ _),
    D.ladderMid_not_mem c 6 (e ▸ right_mem_segment ℝ _ _),
    D.ladderMid_not_mem c 7 (e ▸ right_mem_segment ℝ _ _)]

/-- The centre of a ladder is on no piece. -/
theorem ladderMid_not_mem_piece (c : Fin D.numCrossings) {x : D.Piece} (hx : D.IsPossible x) :
    D.ladderMid c ∉ segment ℝ (D.pieceTail x) (D.pieceHead x) := by
  intro h
  rcases x with e | ⟨c', i⟩
  · exact D.ladderMid_ne_corner c
      (D.quad_edge c e (Ne.symm (hx e rfl c).1) (Ne.symm (hx e rfl c).2)
        ⟨D.ladderMid_mem_hull c, h⟩).1
  · by_cases hc : c = c'
    · exact D.ladderMid_not_mem c i (by subst hc; exact h)
    · exact D.ladderMid_ne_corner c (D.quad_quad c c' hc ⟨D.ladderMid_mem_hull c,
        (convex_convexHull ℝ _).segment_subset (D.node_mem_hull c' _) (D.node_mem_hull c' _) h⟩).1

open Classical in
/-- The piece that carries a segment: itself if it is plain, else the piece that leaves the
ladder to its end. -/
noncomputable def carrier (e : Fin D.numEdges) : D.Piece :=
  if h : ∃ x, D.strand x = e then .inr (h.choose.1, bif h.choose.2 then 6 else 7) else .inl e

/-- The carrier of a segment of a crossing. -/
theorem carrier_strand (x : Fin D.numCrossings × Bool) :
    D.carrier (D.strand x) = .inr (x.1, bif x.2 then 6 else 7) := by
  have h : ∃ y, D.strand y = D.strand x := ⟨x, rfl⟩
  rw [carrier, dif_pos h, D.strand_injective h.choose_spec]

/-- A plain segment carries itself. -/
theorem carrier_of_isPlain {e : Fin D.numEdges} (h : D.IsPlain e) : D.carrier e = .inl e := by
  rw [carrier, dif_neg fun h' => D.not_isPlain_iff.2 h' h]

/-- A segment is plain or of a crossing. -/
theorem isPlain_or_strand (e : Fin D.numEdges) : D.IsPlain e ∨ ∃ x, D.strand x = e :=
  (em (D.IsPlain e)).imp_right D.not_isPlain_iff.1

/-- A carrier ends where its segment ends. -/
theorem pieceHead_carrier (e : Fin D.numEdges) : D.pieceHead (D.carrier e) = D.head e := by
  rcases D.isPlain_or_strand e with h | ⟨⟨c, l⟩, rfl⟩
  · rw [D.carrier_of_isPlain h]; rfl
  · rw [D.carrier_strand]
    cases l <;> rfl

/-- Different segments have different carriers. -/
theorem carrier_injective : Function.Injective D.carrier := fun e e' h =>
  D.head_injective (by rw [← D.pieceHead_carrier, h, D.pieceHead_carrier])

/-- A carrier occurs in resolutions. -/
theorem isPossible_carrier (e : Fin D.numEdges) : D.IsPossible (D.carrier e) := by
  rcases D.isPlain_or_strand e with h | ⟨x, rfl⟩
  · rw [D.carrier_of_isPlain h]
    exact fun e' he => Sum.inl_injective he ▸ h
  · rw [D.carrier_strand]
    exact fun e' he => by simp at he

/-- A carrier has the colour of its segment in every resolution. -/
theorem pieceThickness_carrier (r : D.State) (e : Fin D.numEdges) :
    D.pieceThickness r (D.carrier e) = D.colour e := by
  rcases D.isPlain_or_strand e with h | ⟨⟨c, l⟩, rfl⟩
  · simp [D.carrier_of_isPlain h, pieceThickness, h]
  · rw [D.carrier_strand]
    cases l <;> rfl

/-- The other pieces of the ladders carry nothing. -/
theorem carrier_ne_inner (e : Fin D.numEdges) (c : Fin D.numCrossings) (i : Fin 6) :
    D.carrier e ≠ .inr (c, Fin.castAdd 2 i) := by
  rcases D.isPlain_or_strand e with h | ⟨⟨c', l⟩, rfl⟩
  · simp [D.carrier_of_isPlain h]
  · rw [D.carrier_strand]
    intro he
    have h' : (bif l then 6 else 7 : Fin 8) = Fin.castAdd 2 i :=
      congrArg Prod.snd (Sum.inr_injective he)
    clear he
    revert h'
    cases l <;> revert i <;> decide

/-- Every piece is a carrier or a piece inside a ladder. -/
theorem exists_carrier_or_inner {x : D.Piece} (hx : D.IsPossible x) :
    (∃ e, D.carrier e = x) ∨ ∃ c i, x = .inr (c, Fin.castAdd 2 i) := by
  rcases x with e | ⟨c, i⟩
  · exact .inl ⟨e, D.carrier_of_isPlain (hx e rfl)⟩
  · obtain h | rfl | rfl : (∃ j : Fin 6, i = Fin.castAdd 2 j) ∨ i = 6 ∨ i = 7 := by
      clear hx; revert i; decide
    · obtain ⟨j, rfl⟩ := h
      exact .inr ⟨c, j, rfl⟩
    · exact .inl ⟨_, D.carrier_strand (c, true)⟩
    · exact .inl ⟨_, D.carrier_strand (c, false)⟩

variable (cuts : Fin D.numEdges → ℕ)

/-- A bit of a cut carrier. -/
abbrev CutBit : Type :=
  Σ e, Fin (cuts e + 1)

/-- A piece inside a ladder or a bit of a carrier. -/
abbrev Bit : Type :=
  Fin D.numCrossings × Fin 6 ⊕ D.CutBit cuts

/-- An inner point of a ladder, or the point at which a bit of a carrier ends. -/
abbrev Spot : Type :=
  Fin D.numCrossings × Fin 4 ⊕ D.CutBit cuts

/-- A spot, the middle of a bit or the centre of a ladder. -/
abbrev Mark : Type :=
  D.Spot cuts ⊕ D.Bit cuts ⊕ Fin D.numCrossings

variable {D cuts}

/-- Bits with one carrier and one number are equal. -/
theorem cutBit_ext {b b' : D.CutBit cuts} (h : b.1 = b'.1) (h' : (b.2 : ℕ) = b'.2) : b = b' := by
  obtain ⟨e, k⟩ := b
  obtain ⟨e', k'⟩ := b'
  obtain rfl : e = e' := h
  exact congrArg (Sigma.mk e) (Fin.ext h')

variable (D cuts)

/-- The piece on which a bit lies. -/
noncomputable def bitPiece : D.Bit cuts → D.Piece :=
  Sum.elim (fun q => .inr (q.1, Fin.castAdd 2 q.2)) fun b => D.carrier b.1

/-- Where a bit begins along its piece. -/
noncomputable def bitLow : D.Bit cuts → ℝ :=
  Sum.elim (fun _ => 0) fun b => ((b.2 : ℕ) : ℝ) / ((cuts b.1 : ℝ) + 1)

/-- Where a bit stops along its piece. -/
noncomputable def bitHigh : D.Bit cuts → ℝ :=
  Sum.elim (fun _ => 1) fun b => (((b.2 : ℕ) : ℝ) + 1) / ((cuts b.1 : ℝ) + 1)

/-- The first end of a bit. -/
noncomputable def bitTail (b : D.Bit cuts) : ℝ × ℝ :=
  AffineMap.lineMap (D.pieceTail (D.bitPiece cuts b)) (D.pieceHead (D.bitPiece cuts b))
    (D.bitLow cuts b)

/-- The last end of a bit. -/
noncomputable def bitHead (b : D.Bit cuts) : ℝ × ℝ :=
  AffineMap.lineMap (D.pieceTail (D.bitPiece cuts b)) (D.pieceHead (D.bitPiece cuts b))
    (D.bitHigh cuts b)

/-- The middle of a bit. -/
noncomputable def bitMiddle (b : D.Bit cuts) : ℝ × ℝ :=
  (1 / 2 : ℝ) • (D.bitTail cuts b + D.bitHead cuts b)

/-- The point of a spot. -/
noncomputable def spotPoint : D.Spot cuts → ℝ × ℝ :=
  Sum.elim (fun q => D.node q.1 (Fin.natAdd 4 q.2)) fun b => D.bitHead cuts (.inr b)

/-- The point of a mark. -/
noncomputable def markPoint : D.Mark cuts → ℝ × ℝ :=
  Sum.elim (D.spotPoint cuts) (Sum.elim (D.bitMiddle cuts) D.ladderMid)

/-- The first bit after the inner end of the segment of a crossing. -/
noncomputable def startBit (x : Fin D.numCrossings × Bool) : D.CutBit cuts :=
  ⟨D.strand x, 0⟩

/-- The bit before a bit along the diagram. -/
noncomputable def cutPrev (b : D.CutBit cuts) : D.CutBit cuts :=
  if (b.2 : ℕ) = 0 then ⟨D.succEdge.symm b.1, Fin.last _⟩ else ⟨b.1, ⟨b.2 - 1, by omega⟩⟩

/-- The spot at which a bit begins. -/
noncomputable def srcSpot : D.Bit cuts → D.Spot cuts :=
  Sum.elim
    (fun q => ![.inr (D.cutPrev cuts (D.startBit cuts (q.1, true))),
      .inr (D.cutPrev cuts (D.startBit cuts (q.1, false))), .inl (q.1, 0), .inl (q.1, 1),
      .inl (q.1, 1), .inl (q.1, 3)] q.2)
    fun b => open Classical in if h : ∃ x, D.startBit cuts x = b then
      .inl (h.choose.1, bif h.choose.2 then 2 else 3) else .inr (D.cutPrev cuts b)

/-- The spot at which a bit stops. -/
noncomputable def tgtSpot : D.Bit cuts → D.Spot cuts :=
  Sum.elim
    (fun q => ![.inl (q.1, 0), .inl (q.1, 1), .inl (q.1, 3), .inl (q.1, 2), .inl (q.1, 0),
      .inl (q.1, 2)] q.2) .inr

/-- Different segments of crossings have different first bits. -/
theorem startBit_injective : Function.Injective (D.startBit cuts) := fun _ _ h =>
  D.strand_injective (congrArg Sigma.fst h)

/-- Where the first bit begins. -/
theorem srcSpot_startBit (x : Fin D.numCrossings × Bool) :
    D.srcSpot cuts (.inr (D.startBit cuts x)) = .inl (x.1, bif x.2 then 2 else 3) := by
  classical
  have h : ∃ y, D.startBit cuts y = D.startBit cuts x := ⟨x, rfl⟩
  rw [srcSpot, Sum.elim_inr, dif_pos h, D.startBit_injective cuts h.choose_spec]

/-- Where another bit begins. -/
theorem srcSpot_of_not_start {b : D.CutBit cuts} (h : ¬ ∃ x, D.startBit cuts x = b) :
    D.srcSpot cuts (.inr b) = .inr (D.cutPrev cuts b) := by
  classical
  rw [srcSpot, Sum.elim_inr, dif_neg h]

/-- A bit is a proper part of its piece. -/
theorem bitLow_lt_bitHigh (b : D.Bit cuts) :
    0 ≤ D.bitLow cuts b ∧ D.bitLow cuts b < D.bitHigh cuts b ∧ D.bitHigh cuts b ≤ 1 := by
  rcases b with q | b
  · simp [bitLow, bitHigh]
  · have : ((b.2 : ℕ) : ℝ) + 1 ≤ (cuts b.1 : ℝ) + 1 := by
      exact_mod_cast b.2.isLt
    refine ⟨div_nonneg (Nat.cast_nonneg _) (by positivity), ?_, (div_le_one (by positivity)).2 this⟩
    exact (div_lt_div_iff_of_pos_right (by positivity)).2 (lt_add_one _)

/-- The piece of a bit occurs in resolutions. -/
theorem isPossible_bitPiece (b : D.Bit cuts) : D.IsPossible (D.bitPiece cuts b) := by
  rcases b with q | b
  · exact fun e he => by simp [bitPiece] at he
  · exact D.isPossible_carrier b.1

/-- A middle in coordinates along the piece. -/
theorem bitMiddle_eq (b : D.Bit cuts) : D.bitMiddle cuts b =
    AffineMap.lineMap (D.pieceTail (D.bitPiece cuts b)) (D.pieceHead (D.bitPiece cuts b))
      ((D.bitLow cuts b + D.bitHigh cuts b) / 2) := by
  simp only [bitMiddle, bitTail, bitHead, AffineMap.lineMap_apply_module]
  module

/-- A middle is inside its piece. -/
theorem bitMiddle_mem (b : D.Bit cuts) : D.bitMiddle cuts b ∈
    openSegment ℝ (D.pieceTail (D.bitPiece cuts b)) (D.pieceHead (D.bitPiece cuts b)) := by
  obtain ⟨h₀, h₁, h₂⟩ := D.bitLow_lt_bitHigh cuts b
  rw [D.bitMiddle_eq, openSegment_eq_image_lineMap]
  exact ⟨_, ⟨by linarith, by linarith⟩, rfl⟩

/-- A bit begins at its first spot. -/
theorem spotPoint_srcSpot (b : D.Bit cuts) :
    D.spotPoint cuts (D.srcSpot cuts b) = D.bitTail cuts b := by
  classical
  have hprev : ∀ b : D.CutBit cuts, D.bitHead cuts (.inr (D.cutPrev cuts b)) =
      if (b.2 : ℕ) = 0 then D.tail b.1 else D.bitTail cuts (.inr b) := by
    intro b
    unfold cutPrev
    split_ifs with h
    · rw [show D.tail b.1 = D.head (D.succEdge.symm b.1) by
        rw [← D.tail_succEdge, Equiv.apply_symm_apply]]
      have : ((cuts (D.succEdge.symm b.1) : ℝ) + 1) / ((cuts (D.succEdge.symm b.1) : ℝ) + 1) = 1 :=
        div_self (by positivity)
      simp [bitHead, bitHigh, bitPiece, this, D.pieceHead_carrier]
    · simp [bitHead, bitTail, bitHigh, bitLow, bitPiece,
        Nat.cast_sub (Nat.one_le_iff_ne_zero.2 h)]
  rcases b with ⟨c, i⟩ | b
  · fin_cases i <;> simp [srcSpot, spotPoint, hprev, startBit, bitTail, bitLow, bitPiece,
      pieceTail, ladderSource, strand, node, ladderNode]
  · by_cases h : ∃ x, D.startBit cuts x = b
    · obtain ⟨⟨c, l⟩, rfl⟩ := h
      rw [D.srcSpot_startBit]
      cases l <;> simp [spotPoint, bitTail, bitLow, bitPiece, startBit, D.carrier_strand,
        pieceTail, ladderSource]
    · rw [D.srcSpot_of_not_start cuts h, spotPoint, Sum.elim_inr, hprev]
      split_ifs with h0
      · rcases D.isPlain_or_strand b.1 with hp | ⟨x, hx⟩
        · simp [bitTail, bitLow, bitPiece, h0, D.carrier_of_isPlain hp, pieceTail]
        · exact absurd ⟨x, cutBit_ext hx (by simp [startBit, h0])⟩ h
      · rfl

/-- A bit stops at its last spot. -/
theorem spotPoint_tgtSpot (b : D.Bit cuts) :
    D.spotPoint cuts (D.tgtSpot cuts b) = D.bitHead cuts b := by
  rcases b with ⟨c, i⟩ | b
  · fin_cases i <;> simp [tgtSpot, spotPoint, bitHead, bitHigh, bitPiece, pieceHead,
      ladderTarget]
  · rfl

/-- A spot on a carrier is the end of its segment or inside it. -/
theorem bitHead_cases (b : D.CutBit cuts) :
    ((b.2 : ℕ) = cuts b.1 ∧ D.bitHead cuts (.inr b) = D.head b.1) ∨
      ((b.2 : ℕ) < cuts b.1 ∧ D.bitHead cuts (.inr b) ∈
        openSegment ℝ (D.pieceTail (D.carrier b.1)) (D.pieceHead (D.carrier b.1))) := by
  rcases (Nat.le_of_lt_succ b.2.isLt).eq_or_lt with h | h
  · exact .inl ⟨h, by simp [bitHead, bitHigh, bitPiece, h, D.pieceHead_carrier,
      div_self (show (cuts b.1 : ℝ) + 1 ≠ 0 by positivity)]⟩
  · refine .inr ⟨h, ?_⟩
    have : ((b.2 : ℕ) : ℝ) + 1 < (cuts b.1 : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ h
    rw [openSegment_eq_image_lineMap]
    exact ⟨_, ⟨div_pos (by positivity) (by positivity), (div_lt_one (by positivity)).2 this⟩, rfl⟩

/-- A spot is never inside a piece other than where it lies. -/
theorem spot_of_mem_openSegment {s : D.Spot cuts} {x : D.Piece} (hx : D.IsPossible x)
    (h : D.spotPoint cuts s ∈ openSegment ℝ (D.pieceTail x) (D.pieceHead x)) :
    ∃ b : D.CutBit cuts, s = .inr b ∧ D.carrier b.1 = x := by
  rcases s with ⟨c, k⟩ | b
  · refine absurd h ?_
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    exacts [D.end_not_mem_openSegment hx (y := .inr (c, 0)) (fun e he => by simp at he) (.inr rfl),
      D.end_not_mem_openSegment hx (y := .inr (c, 1)) (fun e he => by simp at he) (.inr rfl),
      D.end_not_mem_openSegment hx (y := .inr (c, 5)) (fun e he => by simp at he) (.inr rfl),
      D.end_not_mem_openSegment hx (y := .inr (c, 2)) (fun e he => by simp at he) (.inr rfl)]
  · rcases D.bitHead_cases cuts b with ⟨-, hb⟩ | ⟨-, hb⟩
    · exact absurd h (D.end_not_mem_openSegment hx (D.isPossible_carrier b.1)
        (.inr (hb.trans (D.pieceHead_carrier b.1).symm)))
    · exact ⟨b, rfl, (D.eq_of_mem_openSegment hx (D.isPossible_carrier b.1) h
        (openSegment_subset_segment _ _ _ hb)).symm⟩

/-- Different spots are different points. -/
theorem spotPoint_injective : Function.Injective (D.spotPoint cuts) := by
  intro s t h
  have sym : ∀ {b : D.CutBit cuts} {t : D.Spot cuts},
      D.bitHead cuts (.inr b) = D.spotPoint cuts t → (b.2 : ℕ) < cuts b.1 → .inr b = t := by
    intro b t h hb
    obtain ⟨-, hmem⟩ := (D.bitHead_cases cuts b).resolve_left fun h' => hb.ne h'.1
    rw [h] at hmem
    obtain ⟨b', rfl, hc⟩ := D.spot_of_mem_openSegment cuts (D.isPossible_carrier b.1) hmem
    obtain he := D.carrier_injective hc
    refine congrArg Sum.inr (cutBit_ext he.symm ?_)
    have h' : D.bitHead cuts (.inr b) = D.bitHead cuts (.inr b') := h
    simp only [bitHead, bitHigh, bitPiece, Sum.elim_inr, he] at h'
    have := AffineMap.lineMap_injective ℝ (D.pieceTail_ne_pieceHead (D.carrier b.1)) h'
    rw [div_left_inj' (show (cuts b.1 : ℝ) + 1 ≠ 0 by positivity), add_left_inj] at this
    exact_mod_cast this
  rcases s with ⟨c, k⟩ | b <;> rcases t with ⟨c', k'⟩ | b'
  · have h' : D.node c (Fin.natAdd 4 k) = D.node c' (Fin.natAdd 4 k') := h
    obtain ⟨rfl, hk⟩ := D.inner_inj (Fin.le_def.2 (by simp)) h'
    rw [Fin.natAdd_inj] at hk
    rw [hk]
  · rcases D.bitHead_cases cuts b' with ⟨-, hb⟩ | ⟨hb, -⟩
    · exact absurd (show D.node c (Fin.natAdd 4 k) = D.head b'.1 from h.trans hb)
        (D.inner_ne_end c (Fin.le_def.2 (by simp)) b'.1).2
    · exact (sym h.symm hb).symm
  · rcases D.bitHead_cases cuts b with ⟨-, hb⟩ | ⟨hb, -⟩
    · exact absurd (show D.node c' (Fin.natAdd 4 k') = D.head b.1 from h.symm.trans hb)
        (D.inner_ne_end c' (Fin.le_def.2 (by simp)) b.1).2
    · exact sym h hb
  · rcases D.bitHead_cases cuts b with ⟨hk, hb⟩ | ⟨hb, -⟩
    · rcases D.bitHead_cases cuts b' with ⟨hk', hb'⟩ | ⟨hb', -⟩
      · have he := D.head_injective (hb.symm.trans (h.trans hb'))
        exact congrArg Sum.inr (cutBit_ext he (by rw [hk, hk', he]))
      · exact (sym h.symm hb').symm
    · exact sym h hb

/-- Different marks are different points. -/
theorem markPoint_injective : Function.Injective (D.markPoint cuts) := by
  have hspot : ∀ (s : D.Spot cuts) (b : D.Bit cuts),
      D.spotPoint cuts s ≠ D.bitMiddle cuts b := by
    intro s b h
    obtain ⟨b', rfl, hc⟩ := D.spot_of_mem_openSegment cuts (D.isPossible_bitPiece cuts b)
      (h ▸ D.bitMiddle_mem cuts b)
    rcases b with ⟨c, i⟩ | b
    · exact D.carrier_ne_inner _ c i hc
    · have he := D.carrier_injective hc
      rw [D.bitMiddle_eq] at h
      simp only [spotPoint, bitHead, bitHigh, bitLow, bitPiece, Sum.elim_inr, he] at h
      have := AffineMap.lineMap_injective ℝ (D.pieceTail_ne_pieceHead (D.carrier b.1)) h
      field_simp at this
      have h2 : ((2 * (b'.2 : ℕ) + 2 : ℕ) : ℝ) = ((2 * (b.2 : ℕ) + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      have := Nat.cast_injective h2
      omega
  have hmid : ∀ (c : Fin D.numCrossings) (b : D.Bit cuts),
      D.ladderMid c ≠ D.bitMiddle cuts b := fun c b h =>
    D.ladderMid_not_mem_piece c (D.isPossible_bitPiece cuts b)
      (h ▸ openSegment_subset_segment _ _ _ (D.bitMiddle_mem cuts b))
  have hcentre : ∀ (c : Fin D.numCrossings) (s : D.Spot cuts),
      D.ladderMid c ≠ D.spotPoint cuts s := by
    rintro c (⟨c', k⟩ | b) h
    · obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      exacts [D.ladderMid_not_mem_piece c (x := .inr (c', 0)) (fun e he => by simp at he)
          (h ▸ right_mem_segment ℝ _ _),
        D.ladderMid_not_mem_piece c (x := .inr (c', 1)) (fun e he => by simp at he)
          (h ▸ right_mem_segment ℝ _ _),
        D.ladderMid_not_mem_piece c (x := .inr (c', 5)) (fun e he => by simp at he)
          (h ▸ right_mem_segment ℝ _ _),
        D.ladderMid_not_mem_piece c (x := .inr (c', 2)) (fun e he => by simp at he)
          (h ▸ right_mem_segment ℝ _ _)]
    · refine D.ladderMid_not_mem_piece c (D.isPossible_carrier b.1) (h ▸ ?_)
      rcases D.bitHead_cases cuts b with ⟨-, hb⟩ | ⟨-, hb⟩
      · exact (show D.spotPoint cuts (.inr b) = _ from
          hb.trans (D.pieceHead_carrier b.1).symm) ▸ right_mem_segment ℝ _ _
      · exact openSegment_subset_segment _ _ _ hb
  have hbit : Function.Injective (D.bitMiddle cuts) := by
    intro b b' h
    have he := D.eq_of_mem_openSegment (D.isPossible_bitPiece cuts b)
      (D.isPossible_bitPiece cuts b') (D.bitMiddle_mem cuts b)
      (h ▸ openSegment_subset_segment _ _ _ (D.bitMiddle_mem cuts b'))
    rw [D.bitMiddle_eq, D.bitMiddle_eq, ← he] at h
    have ht := AffineMap.lineMap_injective ℝ (D.pieceTail_ne_pieceHead (D.bitPiece cuts b)) h
    rcases b with ⟨c, i⟩ | b <;> rcases b' with ⟨c', i'⟩ | b'
    · obtain ⟨rfl, hi⟩ := Prod.ext_iff.1 (Sum.inr_injective he)
      exact congrArg (fun j => Sum.inl (c, j)) (Fin.castAdd_inj.1 hi)
    · exact absurd he.symm (D.carrier_ne_inner _ c i)
    · exact absurd he (D.carrier_ne_inner _ c' i')
    · have he' := D.carrier_injective he
      refine congrArg Sum.inr (cutBit_ext he' ?_)
      simp only [bitLow, bitHigh, Sum.elim_inr, he'] at ht
      field_simp at ht
      exact_mod_cast (by linarith : ((b.2 : ℕ) : ℝ) = (b'.2 : ℕ))
  rintro (s | b | c) (t | b' | c') h <;> simp only [markPoint, Sum.elim_inl, Sum.elim_inr] at h
  · rw [D.spotPoint_injective cuts h]
  · exact absurd h (hspot s b')
  · exact absurd h.symm (hcentre c' s)
  · exact absurd h.symm (hspot t b)
  · rw [hbit h]
  · exact absurd h.symm (hmid c' b)
  · exact absurd h (hcentre c t)
  · exact absurd h (hmid c b')
  · by_contra hne
    exact D.ladderMid_ne_corner c (D.quad_quad c c' (fun e => hne (by rw [e]))
      ⟨D.ladderMid_mem_hull c, h ▸ D.ladderMid_mem_hull c'⟩).1

end DrawnDiagram

end GlFoam
