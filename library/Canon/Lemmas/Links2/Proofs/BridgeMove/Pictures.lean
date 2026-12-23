import Canon.Lemmas.Links2.Proofs.BridgeMove.Rows

/-!
# The pictures of moves of pieces

The proofs list the local moves on words of pieces with their positions.  Drawn as rows, each of
them is one of the official pictures of bridge moves and Reidemeister moves.

## Main results

* `Published2.Links.BridgeMove.exists_picture`: the picture of a move.
* `Published2.Links.BridgeMove.isMarkedMove_of_wordMove`: a move of words between two diagrams is an
  official move.
-/

open BorderedKnot Diagram Diagram.Sliced
open Published2.BridgeMove

namespace Published2.Links.BridgeMove

/-- The crossing of the given kind: `true` for the positive one. -/
def crossing (p : Bool) : Elementary := if p then .crossPos else .crossNeg

/-- It is a crossing. -/
theorem crossing_isCross (p : Bool) : (crossing p).isCross = true := by cases p <;> rfl

/-- A crossing has two ends on each side. -/
theorem crossing_ends (p b : Bool) : (crossing p).ends b = 2 := by cases p <;> cases b <;> rfl

/-- The two crossings are different. -/
theorem crossing_ne (p : Bool) : crossing p ≠ crossing (!p) := by cases p <;> simp [crossing]

/-- Vertical strands added twice. -/
theorem pad_pad (l r a b : ℕ) (s : List Elementary) :
    pad l r (pad a b s) = pad (l + a) (b + r) s := by
  simp only [pad, List.replicate_add, List.append_assoc]

/-- The row of a piece between vertical strands. -/
theorem pieceRow_eq {e : Elementary} {c n l r a b : ℕ} {u : Bool} (h1 : c = l + a + 1)
    (h2 : n = l + a + e.ends true + b + r) : pieceRow (e, c, u) n = pad l r (pad a b [e]) := by
  rw [pad_pad, pieceRow]
  subst h1 h2
  congr 1
  · simp
    omega

variable {x y : List Piece} {k m : List Bool}

/-- The rows of two pieces. -/
theorem exists_rowsBelow_pair {x y : Piece} (h : lineAfter [x, y] k = some m) :
    ∃ n : ℕ, rowsBelow [x, y] k = [pieceRow x k.length, pieceRow y n] ∧
      (1 ≤ x.2.1 ∧ x.2.1 + x.1.ends true ≤ k.length + 1 ∧
        n + x.1.ends true = k.length + x.1.ends false) ∧
      (1 ≤ y.2.1 ∧ y.2.1 + y.1.ends true ≤ n + 1 ∧
        m.length + y.1.ends true = n + y.1.ends false) := by
  rw [lineAfter_cons, Option.bind_eq_some_iff] at h
  obtain ⟨n, hn, h⟩ := h
  rw [lineAfter_cons, Option.bind_eq_some_iff] at h
  obtain ⟨n', hn', h⟩ := h
  obtain rfl : n' = m := Option.some.inj h
  obtain ⟨-, h1, h2, h3, -⟩ := Piece.nextLine_spec hn
  obtain ⟨-, h4, h5, h6, -⟩ := Piece.nextLine_spec hn'
  exact ⟨n.length, by simp [rowsBelow, hn], ⟨h1, h2, h3⟩, h4, h5, h6⟩

/-- The rows of some crossings. -/
theorem rowsBelow_crossings {w : List (Bool × ℕ)}
    (h : lineAfter (w.map fun q => Piece.crossing q.1 q.2) k = some m) :
    rowsBelow (w.map fun q => Piece.crossing q.1 q.2) k =
        w.map (fun q => pieceRow (crossing q.1, q.2, false) k.length) ∧
      ∀ q ∈ w, 1 ≤ q.2 ∧ q.2 + 1 ≤ k.length := by
  induction w generalizing k with
  | nil => exact ⟨rfl, by simp⟩
  | cons q w ih =>
    rw [List.map_cons, lineAfter_cons, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, h⟩ := h
    obtain ⟨-, h1, h2, h3, -⟩ := Piece.nextLine_spec hn
    rw [show (Piece.crossing q.1 q.2).1 = crossing q.1 from rfl, crossing_ends] at h2 h3
    rw [crossing_ends] at h3
    obtain ⟨ih, ih'⟩ := ih h
    rw [show n.length = k.length by omega] at ih ih'
    simp only [List.map_cons, rowsBelow, hn, Option.getD_some, ih]
    exact ⟨rfl, List.forall_mem_cons.2 ⟨⟨h1, by simp only [Piece.crossing] at h2; omega⟩, ih'⟩⟩

/-- **The picture of a move of pieces.** -/
theorem exists_picture (h : PieceMove x y) (hx : lineAfter x k = some m)
    (hy : lineAfter y k = some m) : ∃ M M' l r, rowsBelow x k = M.map (pad l r) ∧
      rowsBelow y k = M'.map (pad l r) ∧ ((BridgePicture M M' ∨ BridgePicture M' M) ∨
        ReidemeisterPicture M M' ∨ ReidemeisterPicture M' M) := by
  have hmax : Elementary.max.ends true = 0 ∧ Elementary.max.ends false = 2 := ⟨rfl, rfl⟩
  have hmin : Elementary.min.ends true = 2 ∧ Elementary.min.ends false = 0 := ⟨rfl, rfl⟩
  have hcr := crossing_ends
  cases h with
  | commute e e' c d u u' hd he he' =>
    obtain ⟨n, hx, ⟨h1, h2, h3⟩, h4, h5, h6⟩ := exists_rowsBelow_pair hx
    obtain ⟨n', hy, ⟨h1', h2', h3'⟩, h4', h5', h6'⟩ := exists_rowsBelow_pair hy
    simp only at *
    refine ⟨_, _, c - 1, n + 1 - d - e'.ends true, hx.trans ?_, hy.trans ?_,
      .inl (.inl (.commutation e e' (d - c - e.ends false)))⟩
    · rw [List.map_cons, List.map_cons, List.map_nil, ← pieceRow_eq (u := u) (c := c)
        (n := k.length), ← pieceRow_eq (u := u') (c := d) (n := n)] <;> omega
    · rw [List.map_cons, List.map_cons, List.map_nil, ← pieceRow_eq (u := u')
        (c := d + e.ends true - e.ends false) (n := k.length),
        ← pieceRow_eq (u := u) (c := c) (n := n')] <;> omega
  | zig c u =>
    obtain ⟨n, hx, ⟨h1, h2, h3⟩, h4, h5, h6⟩ := exists_rowsBelow_pair hx
    simp only at *
    exact ⟨_, _, c - 1, k.length - c, hx.trans (congrArg₂ (fun a b => [a, b])
      (pieceRow_eq (a := 1) (b := 0) (by omega) (by omega))
      (pieceRow_eq (a := 0) (b := 1) (by omega) (by omega))), rfl, .inl (.inr .pair')⟩
  | zag c u =>
    obtain ⟨n, hx, ⟨h1, h2, h3⟩, h4, h5, h6⟩ := exists_rowsBelow_pair hx
    simp only at *
    exact ⟨_, _, c - 1, k.length - c, hx.trans (congrArg₂ (fun a b => [a, b])
      (pieceRow_eq (a := 0) (b := 1) (by omega) (by omega))
      (pieceRow_eq (a := 1) (b := 0) (by omega) (by omega))), rfl, .inl (.inr .pair)⟩
  | tridentMax p c u =>
    obtain ⟨n, hx, ⟨h1, h2, h3⟩, h4, h5, h6⟩ := exists_rowsBelow_pair hx
    obtain ⟨n', hy, ⟨h1', h2', h3'⟩, h4', h5', h6'⟩ := exists_rowsBelow_pair hy
    rw [show (Piece.crossing _ _).1 = crossing _ from rfl, hcr] at h5 h5'
    simp only [Piece.crossing] at h1 h2 h3 h4 h5 h1' h2' h3' h4' h5'
    exact ⟨_, _, c - 1, k.length - c, hx.trans (congrArg₂ (fun a b => [a, b])
      (pieceRow_eq (a := 1) (b := 0) (by omega) (by omega))
      (pieceRow_eq (e := crossing p) (a := 0) (b := 1) (by omega) (by rw [hcr]; omega))),
      hy.trans (congrArg₂ (fun a b => [a, b])
      (pieceRow_eq (a := 0) (b := 1) (by omega) (by omega))
      (pieceRow_eq (e := crossing (!p)) (a := 1) (b := 0) (by omega) (by rw [hcr]; omega))),
      .inl (.inl (.tridentMax _ _ (crossing_isCross p) (crossing_isCross _) (crossing_ne p)))⟩
  | tridentMin p c =>
    obtain ⟨n, hx, ⟨h1, h2, h3⟩, h4, h5, h6⟩ := exists_rowsBelow_pair hx
    obtain ⟨n', hy, ⟨h1', h2', h3'⟩, h4', h5', h6'⟩ := exists_rowsBelow_pair hy
    rw [show (Piece.crossing _ _).1 = crossing _ from rfl, hcr] at h2 h2' h3 h3'
    rw [hcr] at h3 h3'
    simp only [Piece.crossing] at h1 h2 h3 h4 h5 h1' h2' h3' h4' h5'
    exact ⟨[[crossing p, .id], [.id, .min]], [[.id, crossing (!p)], [.min, .id]], c - 1,
      k.length - c - 2, hx.trans (congrArg₂ (fun a b => [a, b])
      (pieceRow_eq (e := crossing p) (a := 0) (b := 1) (by omega) (by rw [hcr]; omega))
      (pieceRow_eq (a := 1) (b := 0) (by omega) (by omega))),
      hy.trans (congrArg₂ (fun a b => [a, b])
      (pieceRow_eq (e := crossing (!p)) (a := 1) (b := 0) (by omega) (by rw [hcr]; omega))
      (pieceRow_eq (a := 0) (b := 1) (by omega) (by omega))),
      .inl (.inl (.tridentMin _ _ (crossing_isCross p) (crossing_isCross _) (crossing_ne p)))⟩
  | curl p c u =>
    obtain ⟨n, hx, ⟨h1, h2, h3⟩, h4, h5, h6⟩ := exists_rowsBelow_pair hx
    rw [show (Piece.crossing _ _).1 = crossing _ from rfl, hcr] at h5
    simp only [Piece.crossing] at h1 h2 h3 h4 h5
    exact ⟨[[.max], [crossing p]], [[.max]], c - 1, k.length + 1 - c,
      hx.trans (congrArg₂ (fun a b => [a, b])
      (pieceRow_eq (a := 0) (b := 0) (by omega) (by omega))
      (pieceRow_eq (e := crossing p) (a := 0) (b := 0) (by omega) (by rw [hcr]; omega))),
      congrArg (fun a => [a]) (pieceRow_eq (a := 0) (b := 0) (by omega) (by omega)),
      .inr (.inr (.firstMax _ (crossing_isCross p)))⟩
  | cancel p c =>
    obtain ⟨hx, h⟩ := rowsBelow_crossings (w := [(p, c), (!p, c)]) hx
    obtain ⟨h1, h2⟩ := h (p, c) (by simp)
    simp only at h1 h2
    exact ⟨[[crossing p], [crossing (!p)]], [], c - 1, k.length - c - 1,
      hx.trans (congrArg₂ (fun a b => [a, b])
      (pieceRow_eq (e := crossing p) (a := 0) (b := 0) (by omega) (by rw [hcr]; omega))
      (pieceRow_eq (e := crossing (!p)) (a := 0) (b := 0) (by omega) (by rw [hcr]; omega))), rfl,
      .inr (.inr (.second _ _ (crossing_isCross p) (crossing_isCross _) (crossing_ne p)))⟩
  | braid c =>
    obtain ⟨hx, h⟩ := rowsBelow_crossings (w := [(true, c), (true, c + 1), (true, c)]) hx
    obtain ⟨hy, -⟩ := rowsBelow_crossings (w := [(true, c + 1), (true, c), (true, c + 1)]) hy
    obtain ⟨h1, h2⟩ := h (true, c + 1) (by simp)
    obtain ⟨h3, -⟩ := h (true, c) (by simp)
    simp only at h1 h2 h3
    have ha : pieceRow (crossing true, c, false) k.length =
        pad (c - 1) (k.length - c - 2) [.crossPos, .id] :=
      pieceRow_eq (e := crossing true) (a := 0) (b := 1) (by omega) (by rw [hcr]; omega)
    have hb : pieceRow (crossing true, c + 1, false) k.length =
        pad (c - 1) (k.length - c - 2) [.id, .crossPos] :=
      pieceRow_eq (e := crossing true) (a := 1) (b := 0) (by omega) (by rw [hcr]; omega)
    refine ⟨_, _, c - 1, k.length - c - 2, hx.trans ?_, hy.trans ?_,
      .inr (.inl (.third .crossPos .crossPos .crossPos rfl rfl rfl (.inl rfl)))⟩
    · simp [ha, hb]
    · simp [ha, hb]

/-- **Moves of words are moves of diagrams**: if a move of words leads from the pieces of a diagram
to those of another one, then the second diagram is obtained from the first by an official move. -/
theorem isMarkedMove_of_wordMove {D D' : MarkedSlicedDiagram} (h : WordMove D.pieces D'.pieces) :
    IsMarkedMove D D' := by
  obtain ⟨-, -, hD, -⟩ := diagram_eq D
  obtain ⟨-, -, hD', -⟩ := diagram_eq D'
  generalize hP : D.pieces = P at *
  generalize hP' : D'.pieces = P' at *
  cases h with
  | @inside x y h v w =>
    simp only [List.append_assoc, lineAfter_append v, lineAfter_append x, lineAfter_append y,
      Option.bind_eq_some_iff] at hD hD'
    obtain ⟨k, hk, m, hm, hw⟩ := hD
    obtain ⟨k', hk', m', hm', -⟩ := hD'
    obtain rfl : k = k' := Option.some.inj (hk.symm.trans hk')
    obtain rfl : m = m' := h.line_eq hm hm'
    obtain ⟨M, M', l, r, hM, hM', h⟩ := exists_picture h hm hm'
    have hB : rowsBelow (w ++ [lastPiece]) m ≠ [] := fun h => by
      simpa using congrArg List.length h
    have hR : IsReplacement M M' (rowsBelow (w ++ [lastPiece]) m) D D' :=
      isReplacement_iff.2 ⟨v, x, y, w ++ [lastPiece], k, m, l, r, by simp [hP], by simp [hP'],
        hk, hm, hm', hM, hM', rfl⟩
    exact h.elim (fun h => .inl ⟨M, M', _, h, hB, hR⟩) fun h => .inr (.inl ⟨M, M', _, h, hB, hR⟩)
  | closing p =>
    obtain ⟨a, ha⟩ := D.isMarkedWord_pieces
    rw [hP] at ha
    refine .inr (.inr ⟨crossing p, crossing_isCross p, .inl (isReplacement_iff.2 ⟨P, [lastPiece],
      [Piece.crossing p 1, lastPiece], [], [a, !a], [], 0, 0, by simp [hP], by simp [hP'], ha,
      ?_, ?_, ?_, ?_, rfl⟩)⟩)
    all_goals cases a <;> cases p <;> rfl

end Published2.Links.BridgeMove
