import Canon.Lemmas.BorderedKnot.Invariance.Words
import Canon.Lemmas.Links2.Proofs.BorderedKnot.NextLine
import Canon.Published2.BridgeMove

/-!
# The rows of a word of pieces

The proofs read a marked sliced diagram as a word of pieces with their positions.  Officially it
consists of rows and of the directions of the strands between them.  Here the rows and the
directions are recovered from the word of pieces.

## Main definitions

* `Published2.Links.BridgeMove.rowsBelow`, `Published2.Links.BridgeMove.linesBelow`: the rows of a
  word of pieces below a given line, and the lines between them.

## Main results

* `Published2.Links.BridgeMove.diagram_eq`: a diagram is recovered from its pieces.
* `Published2.Links.BridgeMove.isReplacement_iff`: rows replaced in a diagram are pieces replaced in
  its word.
-/

open BorderedKnot Diagram Diagram.Sliced BorderedKnot.StateSum
open Published2.BridgeMove Published2.Links.BorderedKnot

namespace Published2.Links.BridgeMove

/-- The row of the piece `x` below a line with `n` points. -/
def pieceRow (x : Piece) (n : ℕ) : List Elementary :=
  pad (x.2.1 - 1) (n - (x.2.1 - 1) - x.1.ends true) [x.1]

/-- The rows of a word of pieces below the line `l`. -/
def rowsBelow : List Piece → List Bool → List (List Elementary)
  | [], _ => []
  | x :: w, l => pieceRow x l.length :: rowsBelow w ((x.nextLine l).getD [])

/-- The line `l` and the lines below the pieces of a word that stands below it. -/
def linesBelow : List Piece → List Bool → List (List Bool)
  | [], l => [l]
  | x :: w, l => l :: linesBelow w ((x.nextLine l).getD [])

/-- A word carries directions at its maxima only. -/
def IsPlain (w : List Piece) : Prop := ∀ x ∈ w, x.1 ≠ .max → x.2.2 = false

variable {v w : List Piece} {l m : List Bool} {x : Piece}

/-- There is one row for each piece. -/
@[simp] theorem length_rowsBelow : ∀ (w : List Piece) (l : List Bool),
    (rowsBelow w l).length = w.length
  | [], _ => rfl
  | _ :: w, _ => congrArg (· + 1) (length_rowsBelow w _)

/-- The rows of two words. -/
theorem rowsBelow_append (h : lineAfter v l = some m) :
    rowsBelow (v ++ w) l = rowsBelow v l ++ rowsBelow w m := by
  induction v generalizing l with
  | nil => obtain rfl : l = m := Option.some.inj h; rfl
  | cons x v ih =>
    rw [lineAfter_cons, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, h⟩ := h
    simp [rowsBelow, hn, ih h]

/-- The lines below the first of two words. -/
theorem take_linesBelow (h : lineAfter v l = some m) :
    (linesBelow (v ++ w) l).take (v.length + 1) = linesBelow v l := by
  induction v generalizing l with
  | nil => cases w <;> rfl
  | cons x v ih =>
    rw [lineAfter_cons, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, h⟩ := h
    simp [linesBelow, hn, ih h]

/-- The lines below the second of two words. -/
theorem drop_linesBelow (h : lineAfter v l = some m) :
    (linesBelow (v ++ w) l).drop v.length = linesBelow w m := by
  induction v generalizing l with
  | nil => obtain rfl : l = m := Option.some.inj h; rfl
  | cons x v ih =>
    rw [lineAfter_cons, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, h⟩ := h
    simp [linesBelow, hn, ih h]

/-- The ends of a row with one piece. -/
theorem simpleEnds_pad (a b : ℕ) (e : Elementary) (side : Bool) :
    simpleEnds (pad a b [e]) side = a + e.ends side + b := by
  have hid : Elementary.id.ends side = 1 := rfl
  simp [simpleEnds, pad, hid, Nat.add_assoc]

/-- The row of a piece is determined by the line above it. -/
theorem eq_pieceRow {s : List Elementary} (hs : IsRowOf x s m) (ho : orientedRow s l m = true) :
    s = pieceRow x l.length := by
  obtain ⟨-, -, ⟨q, rfl⟩, -⟩ := hs
  have := (length_of_orientedRow ho).1
  rw [show x.row ++ List.replicate q .id = pad (x.2.1 - 1) q [x.1] from rfl,
    simpleEnds_pad] at this
  rw [pieceRow, this, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  rfl

/-- The row of a piece that fits. -/
theorem isRowOf_pieceRow (h : x.nextLine l = some m) : IsRowOf x (pieceRow x l.length) m ∧
    orientedRow (pieceRow x l.length) l m = true := by
  obtain ⟨s, hs, ho, -⟩ := nextLine_eq_some_iff.1 h
  exact eq_pieceRow hs ho ▸ ⟨hs, ho⟩

/-- The piece of a row. -/
theorem pieceKind_pad (a b : ℕ) (e : Elementary) : pieceKind (pad a b [e]) = e := by
  by_cases he : e = .id
  · subst he
    simp [pieceKind, pad]
  · simp [pieceKind, pad, List.find?_append, he]

/-- The position of the piece of a row. -/
theorem pieceIndex_pad (a b : ℕ) {e : Elementary} (he : e ≠ .id) :
    pieceIndex (pad a b [e]) = a + 1 := by
  have h : (List.replicate a Elementary.id).findIdx (fun e => decide (e ≠ .id)) = a := by
    rw [List.findIdx_eq_length.2] <;> simp
  simp only [pieceIndex, pad, List.append_assoc, List.findIdx_append, h, List.length_replicate,
    lt_irrefl, if_false]
  simp [List.findIdx_cons, he]

/-- A row with one piece is read as that piece. -/
theorem pieceOfRow_of_isRowOf {s : List Elementary} (h : IsRowOf x s m)
    (hx : x.1 ≠ .max → x.2.2 = false) : pieceOfRow s m = x := by
  obtain ⟨e, c, u⟩ := x
  obtain ⟨he, hc, ⟨q, rfl⟩, hu⟩ := h
  simp only at he hc hu hx
  rw [show Piece.row (e, c, u) ++ List.replicate q .id = pad (c - 1) q [e] from rfl, pieceOfRow,
    pieceKind_pad, pieceIndex_pad _ _ he, Nat.sub_add_cancel hc]
  by_cases hm : e = .max
  · simp [hm, List.getD_eq_getElem?_getD, hu hm]
  · simpa [hm] using hx hm

/-- A directed row with one piece is the row of the piece that is read off. -/
theorem isRowOf_pieceOfRow {s : List Elementary} (hc : s.countP (fun e => e ≠ .id) = 1)
    (h : orientedRow s l m = true) : IsRowOf (pieceOfRow s m) s m := by
  obtain ⟨q, he, hs⟩ := exists_eq_replicate hc
  have hlen := (length_of_orientedRow h).2
  refine ⟨(pieceKind_eq_turnPiece s).trans_ne he, Nat.le_add_left 1 _, ⟨q, ?_⟩, fun hm => ?_⟩
  · conv_lhs => rw [hs]
    simp [Piece.row, pieceOfRow, pieceKind_eq_turnPiece, pieceIndex_eq_turnAt]
  · have hm' : pieceKind s = .max := hm
    rw [hs, ← pieceKind_eq_turnPiece, hm', ← List.singleton_append, ← List.append_assoc] at hlen
    rw [show List.replicate (turnAt s) .id ++ [.max] ++ List.replicate q .id =
      pad (turnAt s) q [.max] from rfl, simpleEnds_pad] at hlen
    simp only [pieceOfRow, hm', if_true, pieceIndex_eq_turnAt, Nat.add_sub_cancel]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
      simp [Elementary.ends] at hlen; omega)]
    rfl

/-- The first line below which a word stands. -/
theorem linesBelow_eq_cons (w : List Piece) (l : List Bool) :
    linesBelow w l = l :: (linesBelow w l).tail := by
  cases w <;> rfl

/-- The rows and lines of a word that fits, and the pieces read off from them. -/
theorem rowsBelow_spec (h : lineAfter w l = some m) :
    IsOrientation (rowsBelow w l) (linesBelow w l) ∧
      IsSliced (rowsBelow w l) m.length l.length ∧
      (∀ s ∈ rowsBelow w l, s.countP (fun e => e ≠ .id) = 1) ∧
      (IsPlain w →
        ((rowsBelow w l).zip (linesBelow w l).tail).map (fun r => pieceOfRow r.1 r.2) = w) := by
  induction w generalizing l with
  | nil =>
    obtain rfl : l = m := Option.some.inj h
    exact ⟨trivial, rfl, by simp [rowsBelow], fun _ => rfl⟩
  | cons x w ih =>
    rw [lineAfter_cons, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, h⟩ := h
    obtain ⟨h1, h2, h3, h4⟩ := ih h
    obtain ⟨hx, ho⟩ := isRowOf_pieceRow hn
    obtain ⟨ht, hb⟩ := length_of_orientedRow ho
    simp only [rowsBelow, linesBelow, hn, Option.getD_some, List.tail_cons]
    rw [linesBelow_eq_cons w n]
    refine ⟨⟨ho, linesBelow_eq_cons w n ▸ h1⟩, ⟨ht.symm, hb ▸ h2⟩, ?_, fun hp => ?_⟩
    · rw [List.forall_mem_cons]
      refine ⟨?_, h3⟩
      simp [pieceRow, pad, List.countP_append, List.countP_replicate, hx.1]
    · rw [List.zip_cons_cons, List.map_cons, h4 fun y hy => hp y (List.mem_cons_of_mem _ hy),
        pieceOfRow_of_isRowOf hx (hp x List.mem_cons_self)]

/-- Directed rows are those of the pieces read off from them. -/
theorem map_pieceOfRow_spec : ∀ {l : List Bool} {s : List (List Elementary)} {o : List (List Bool)},
    (∀ r ∈ s, r.countP (fun e => e ≠ .id) = 1) → IsOrientation s (l :: o) →
      rowsBelow ((s.zip o).map fun r => pieceOfRow r.1 r.2) l = s ∧
        linesBelow ((s.zip o).map fun r => pieceOfRow r.1 r.2) l = l :: o ∧
        lineAfter ((s.zip o).map fun r => pieceOfRow r.1 r.2) l = (l :: o).getLast?
  | _, [], [], _, _ => ⟨rfl, rfl, rfl⟩
  | _, [], _ :: _, _, h => absurd h (by simp [IsOrientation])
  | _, _ :: _, [], _, h => absurd h (by simp [IsOrientation])
  | l, r :: s, b :: o, hc, ⟨h, h'⟩ => by
    have hr := isRowOf_pieceOfRow (hc r List.mem_cons_self) h
    have hn : (pieceOfRow r b).nextLine l = some b := nextLine_eq_some_iff.2 ⟨r, hr, h, trivial⟩
    obtain ⟨h1, h2, h3⟩ := map_pieceOfRow_spec (fun r hr => hc r (List.mem_cons_of_mem _ hr)) h'
    simp only [List.zip_cons_cons, List.map_cons, rowsBelow, linesBelow, lineAfter_cons, hn,
      Option.getD_some, Option.bind_some, h1, h2, h3, ← eq_pieceRow hr h,
      List.getLast?_cons_cons, and_self]

/-- The piece of the marked minimum. -/
abbrev lastPiece : Piece := (.min, 1, false)

variable (D : MarkedSlicedDiagram)

/-- The pieces of a diagram, the marked minimum included. -/
theorem map_pieceOfRow_eq :
    ((D.word.zip D.dir.tail).map fun r => pieceOfRow r.1 r.2) = D.pieces ++ [lastPiece] := by
  obtain ⟨a, W, h, hW⟩ := D.exists_slabWord_eq_cons
  have h' := D.map_slabPiece_slabWord
  rw [h, List.map_cons, hW] at h'
  rw [← List.reverse_inj, ← h', List.reverse_append]
  rfl

/-- **A diagram is recovered from its pieces.** -/
theorem diagram_eq : D.word = rowsBelow (D.pieces ++ [lastPiece]) [] ∧
    D.dir = linesBelow (D.pieces ++ [lastPiece]) [] ∧
    lineAfter (D.pieces ++ [lastPiece]) [] = some [] ∧ IsPlain (D.pieces ++ [lastPiece]) := by
  obtain ⟨o, ho⟩ : ∃ o, D.dir = [] :: o := by
    have := D.dir_boundary.1
    have hl := length_eq_of_isOrientation D.oriented
    match h : D.dir with
    | [] => simp [h] at hl
    | l :: o => exact ⟨o, by rw [h] at this; rw [← show l = [] from this]⟩
  have h := map_pieceOfRow_spec D.closed.2 (ho ▸ D.oriented)
  have he := map_pieceOfRow_eq D
  rw [ho, List.tail_cons] at he
  rw [he] at h
  refine ⟨h.1.symm, ho.trans h.2.1.symm, h.2.2.trans ?_, fun x hx hm => ?_⟩
  · have := D.dir_boundary.2
    rw [ho] at this
    rcases List.eq_nil_or_concat o with rfl | ⟨o, b, rfl⟩
    · rfl
    · simpa [List.getLast?_cons] using this
  · rw [← he] at hx
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
    exact if_neg hm

/-- A word that carries directions at its maxima only is determined by its rows and lines. -/
theorem eq_of_rowsBelow_eq {l' m' : List Bool} (hv : lineAfter v l = some m)
    (hw : lineAfter w l' = some m') (hpv : IsPlain v) (hpw : IsPlain w)
    (h : rowsBelow v l = rowsBelow w l') (h' : linesBelow v l = linesBelow w l') : v = w := by
  rw [← (rowsBelow_spec hv).2.2.2 hpv, ← (rowsBelow_spec hw).2.2.2 hpw, h, h']

/-- Some consecutive rows of a diagram are those of some consecutive pieces. -/
theorem exists_pieces_eq {A N B : List (List Elementary)} (h : D.word = A ++ N ++ B) :
    ∃ v x w k m, D.pieces ++ [lastPiece] = v ++ x ++ w ∧
      (lineAfter v [] = some k ∧ lineAfter x k = some m ∧ lineAfter w m = some []) ∧
        (rowsBelow v [] = A ∧ rowsBelow x k = N ∧ rowsBelow w m = B) ∧
          linesBelow v [] = D.dir.take (A.length + 1) ∧
            linesBelow w m = D.dir.drop (A.length + N.length) ∧ IsPlain v ∧ IsPlain w := by
  obtain ⟨h1, h2, h3, hp⟩ := diagram_eq D
  have hlen : (D.pieces ++ [lastPiece]).length = A.length + N.length + B.length := by
    rw [← length_rowsBelow _ [], ← h1, h, List.length_append, List.length_append]
  generalize D.pieces ++ [lastPiece] = P at *
  obtain ⟨v, P, rfl, hv⟩ : ∃ v P', P = v ++ P' ∧ v.length = A.length :=
    ⟨_, _, (List.take_append_drop A.length P).symm, List.length_take_of_le (by omega)⟩
  rw [List.length_append] at hlen
  obtain ⟨x, w, rfl, hx⟩ : ∃ x w, P = x ++ w ∧ x.length = N.length :=
    ⟨_, _, (List.take_append_drop N.length P).symm, List.length_take_of_le (by omega)⟩
  have h3' := h3
  simp only [lineAfter_append, Option.bind_eq_some_iff] at h3'
  obtain ⟨k, hk, m, hm, hw⟩ := h3'
  have hvx : lineAfter (v ++ x) [] = some m := by rw [lineAfter_append, hk, Option.bind_some, hm]
  rw [rowsBelow_append hk, rowsBelow_append hm, h, List.append_assoc] at h1
  obtain ⟨hA, h1⟩ := List.append_inj h1 (by simp [hv])
  obtain ⟨hN, hB⟩ := List.append_inj h1 (by simp [hx])
  refine ⟨v, x, w, k, m, (List.append_assoc ..).symm, ⟨hk, hm, hw⟩, ⟨hA.symm, hN.symm, hB.symm⟩,
    ?_, ?_, fun y hy => hp y (by simp [hy]), fun y hy => hp y (by simp [hy])⟩
  · rw [h2, ← hv, take_linesBelow hk]
  · rw [h2, ← hv, ← hx, ← List.length_append, ← List.append_assoc, drop_linesBelow hvx]

/-- **Rows replaced in a diagram are pieces replaced.** -/
theorem isReplacement_iff {D D' : MarkedSlicedDiagram} {M M' B : List (List Elementary)} :
    IsReplacement M M' B D D' ↔ ∃ v x y w k m l r,
      D.pieces ++ [lastPiece] = v ++ x ++ w ∧ D'.pieces ++ [lastPiece] = v ++ y ++ w ∧
        lineAfter v [] = some k ∧ lineAfter x k = some m ∧ lineAfter y k = some m ∧
          rowsBelow x k = M.map (pad l r) ∧ rowsBelow y k = M'.map (pad l r) ∧
            rowsBelow w m = B := by
  constructor
  · rintro ⟨A, l, r, h, h', ht, hd⟩
    obtain ⟨v, x, w, k, m, e, ⟨hk, hm, hw⟩, ⟨hA, hM, hB⟩, hv1, hw1, hv2, hw2⟩ :=
      exists_pieces_eq D h
    obtain ⟨v', y, w', k', m', e', ⟨hk', hm', hw'⟩, ⟨hA', hM', hB'⟩, hv1', hw1', hv2', hw2'⟩ :=
      exists_pieces_eq D' h'
    rw [List.length_map] at hw1 hw1'
    obtain rfl := eq_of_rowsBelow_eq hk hk' hv2 hv2' (hA.trans hA'.symm)
      (by rw [hv1, hv1', ht])
    obtain rfl := eq_of_rowsBelow_eq hw hw' hw2 hw2' (hB.trans hB'.symm) (by rw [hw1, hw1', hd])
    obtain rfl : k = k' := Option.some.inj (hk.symm.trans hk')
    rw [hd, ← hw1', linesBelow_eq_cons, linesBelow_eq_cons w m'] at hw1
    obtain rfl : m = m' := (List.cons.inj hw1).1
    exact ⟨v, x, y, w, k, m, l, r, e, e', hk, hm, hm', hM, hM', hB⟩
  · rintro ⟨v, x, y, w, k, m, l, r, h, h', hv, hx, hy, hM, hM', hB⟩
    obtain ⟨h1, h2, -⟩ := diagram_eq D
    obtain ⟨h1', h2', -⟩ := diagram_eq D'
    have hvx : lineAfter (v ++ x) [] = some m := by rw [lineAfter_append, hv, Option.bind_some, hx]
    have hvy : lineAfter (v ++ y) [] = some m := by rw [lineAfter_append, hv, Option.bind_some, hy]
    have hl : x.length = M.length := by simpa using congrArg List.length hM
    have hl' : y.length = M'.length := by simpa using congrArg List.length hM'
    rw [h] at h1 h2
    rw [h'] at h1' h2'
    refine ⟨rowsBelow v [], l, r, ?_, ?_, ?_, ?_⟩
    · rw [h1, rowsBelow_append hvx, rowsBelow_append hv, hM, hB]
    · rw [h1', rowsBelow_append hvy, rowsBelow_append hv, hM', hB]
    · rw [h2, h2', length_rowsBelow, List.append_assoc, List.append_assoc, take_linesBelow hv,
        take_linesBelow hv]
    · rw [h2, h2', length_rowsBelow, ← hl, ← hl', ← List.length_append, ← List.length_append,
        drop_linesBelow hvx, drop_linesBelow hvy]

end Published2.Links.BridgeMove
