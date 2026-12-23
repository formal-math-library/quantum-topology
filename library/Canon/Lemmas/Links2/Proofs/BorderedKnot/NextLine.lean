/-
The lines below words of pieces and the official orientations of sliced diagrams.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Lines
import Canon.Lemmas.BorderedKnot.StateSum.Row

/-!
# Lines below a word of pieces

In the proofs a word of pieces takes the directions of the strands above it to those below it.
Officially a sliced diagram consists of rows, and an orientation of it lists the directions on all
lines between the rows. A piece is a row with vertical strands beside it, and the line below a
piece or a word is the last line of an orientation of these rows.

## Main results

* `Published2.Links.BorderedKnot.nextLine_eq_some_iff`: the line below a piece;
* `Published2.Links.BorderedKnot.lineAfter_eq_some_iff`: the line below a word of pieces.
-/

open BorderedKnot BorderedKnot.StateSum Diagram Diagram.Sliced

namespace Published2.Links.BorderedKnot

/-- The row `s` with the directions `b` below it is the piece `x` among vertical strands. -/
def IsRowOf (x : Piece) (s : List Elementary) (b : List Bool) : Prop :=
  x.1 ≠ .id ∧ 1 ≤ x.2.1 ∧ (∃ q, s = x.row ++ List.replicate q .id) ∧
    (x.1 = .max → b[x.2.1 - 1]? = some x.2.2)

/-- A row of vertical strands keeps the directions. -/
private theorem orientedRow_replicate_iff {q : ℕ} {t b : List Bool} :
    orientedRow (List.replicate q .id) t b = true ↔ t = b ∧ t.length = q := by
  refine ⟨eq_of_orientedRow_replicate, ?_⟩
  rintro ⟨rfl, rfl⟩
  induction t with
  | nil => rfl
  | cons x t ih => simpa [List.replicate_succ, orientedRow] using ih

/-- Vertical strands on the left of a row keep the directions. -/
private theorem orientedRow_append_iff {p : ℕ} {s : List Elementary} {t b : List Bool} :
    orientedRow (List.replicate p .id ++ s) t b = true ↔
      ∃ a t' b', a.length = p ∧ t = a ++ t' ∧ b = a ++ b' ∧ orientedRow s t' b' = true := by
  induction p generalizing t b with
  | zero => simp
  | succ p ih =>
    rw [List.replicate_succ, List.cons_append]
    constructor
    · intro h
      match t, b with
      | x :: t, y :: b =>
        simp only [orientedRow, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, h⟩ := h
        obtain ⟨a, t', b', rfl, rfl, rfl, h'⟩ := ih.1 h
        exact ⟨x :: a, t', b', rfl, rfl, rfl, h'⟩
      | [], _ => simp [orientedRow] at h
      | _ :: _, [] => simp [orientedRow] at h
    · rintro ⟨_ | ⟨x, a⟩, t', b', ha, rfl, rfl, h⟩
      · simp at ha
      · simpa [orientedRow] using ih.2 ⟨a, t', b', by simpa using ha, rfl, rfl, h⟩

/-- The directions of a piece and of the vertical strands on its right. -/
private theorem orientedRow_cons_iff {e : Elementary} (he : e ≠ .id) {q : ℕ} {t b : List Bool} :
    orientedRow (e :: List.replicate q .id) t b = true ↔ ∃ r, r.length = q ∧ match e with
      | .max => ∃ x, t = r ∧ b = x :: (!x) :: r
      | .min => ∃ x, t = x :: (!x) :: r ∧ b = r
      | _ => ∃ x y, t = x :: y :: r ∧ b = y :: x :: r := by
  cases e with
  | id => exact absurd rfl he
  | max =>
    rcases b with _ | ⟨x, _ | ⟨y, b⟩⟩
    · simp [orientedRow]
    · simp [orientedRow]
    · simp only [orientedRow, Bool.and_eq_true, bne_iff_ne, orientedRow_replicate_iff]
      constructor
      · rintro ⟨h, rfl, rfl⟩
        exact ⟨t, rfl, x, rfl, by rw [Bool.eq_not.2 h.symm]⟩
      · rintro ⟨r, rfl, x', rfl, h⟩
        simp only [List.cons.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp
  | min =>
    rcases t with _ | ⟨x, _ | ⟨y, t⟩⟩
    · simp [orientedRow]
    · simp [orientedRow]
    · simp only [orientedRow, Bool.and_eq_true, bne_iff_ne, orientedRow_replicate_iff]
      constructor
      · rintro ⟨h, rfl, rfl⟩
        exact ⟨t, rfl, x, by rw [Bool.eq_not.2 h.symm], rfl⟩
      · rintro ⟨r, rfl, x', h, rfl⟩
        simp only [List.cons.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp
  | crossPos | crossNeg =>
    rcases t with _ | ⟨x, _ | ⟨y, t⟩⟩ <;> rcases b with _ | ⟨x', _ | ⟨y', b⟩⟩ <;>
      try simp [orientedRow]; done
    simp only [orientedRow, Bool.and_eq_true, beq_iff_eq, orientedRow_replicate_iff]
    constructor
    · rintro ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      exact ⟨t, rfl, x, y, rfl, rfl⟩
    · rintro ⟨r, rfl, a, b, h, h'⟩
      simp only [List.cons.injEq] at h h'
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨rfl, rfl, rfl⟩ := h'
      simp

/-- The lines above and below a piece. -/
private theorem nextLine_eq_some {e : Elementary} {c : ℕ} {u : Bool} {l m : List Bool} :
    Piece.nextLine (e, c, u) l = some m ↔ e ≠ .id ∧ 1 ≤ c ∧ ∃ a r, a.length = c - 1 ∧ match e with
      | .max => l = a ++ r ∧ m = a ++ u :: (!u) :: r
      | .min => ∃ x, l = a ++ x :: (!x) :: r ∧ m = a ++ r
      | _ => ∃ x y, l = a ++ x :: y :: r ∧ m = a ++ y :: x :: r := by
  have hl := List.take_append_drop (c - 1) l
  have htake {x y : Bool} {r : List Bool} (h : l.drop (c - 1) = x :: y :: r) :
      (l.take (c - 1)).length = c - 1 := List.length_take_of_le (by
    have := congrArg List.length h
    simp only [List.length_drop, List.length_cons] at this
    omega)
  cases e with
  | id => simp [Piece.nextLine]
  | max =>
    simp only [Piece.nextLine, Option.ite_none_right_eq_some, Option.some.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, rfl⟩
      exact ⟨by simp, h1, _, _, List.length_take_of_le (by omega), hl.symm, rfl⟩
    · rintro ⟨-, h1, a, r, ha, rfl, rfl⟩
      simp [← ha]
      omega
  | min =>
    simp only [Piece.nextLine]
    constructor
    · intro h
      rcases hd : l.drop (c - 1) with _ | ⟨x, _ | ⟨y, r⟩⟩ <;> rw [hd] at h <;>
        simp only [Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at h
      obtain ⟨⟨h1, rfl⟩, rfl⟩ := h
      exact ⟨by simp, h1, _, r, htake hd, x, (hd ▸ hl).symm, rfl⟩
    · rintro ⟨-, h1, a, r, ha, x, rfl, rfl⟩
      rw [List.drop_left' ha, List.take_left' ha]
      exact if_pos ⟨h1, rfl⟩
  | crossPos | crossNeg =>
    simp only [Piece.nextLine]
    constructor
    · intro h
      rcases hd : l.drop (c - 1) with _ | ⟨x, _ | ⟨y, r⟩⟩ <;> rw [hd] at h <;>
        simp only [Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at h
      obtain ⟨h1, rfl⟩ := h
      exact ⟨by simp, h1, _, r, htake hd, x, y, (hd ▸ hl).symm, rfl⟩
    · rintro ⟨-, h1, a, r, ha, x, y, rfl, rfl⟩
      rw [List.drop_left' ha, List.take_left' ha]
      exact if_pos h1

/-- **The line below a piece**: it is `m` if and only if the row of the piece, with vertical strands
on its right, is oriented by the lines `l` and `m`. -/
theorem nextLine_eq_some_iff {x : Piece} {l m : List Bool} :
    x.nextLine l = some m ↔ ∃ s, IsRowOf x s m ∧ IsOrientation [s] [l, m] := by
  obtain ⟨e, c, u⟩ := x
  rw [nextLine_eq_some]
  constructor
  · rintro ⟨he, hc, a, r, ha, h⟩
    obtain ⟨t, b, rfl, rfl, hr, hu⟩ : ∃ t b, l = a ++ t ∧ m = a ++ b ∧
        orientedRow (e :: List.replicate r.length .id) t b = true ∧
          (e = .max → b[0]? = some u) := by
      simp only [orientedRow_cons_iff he]
      cases e with
      | id => exact absurd rfl he
      | max => exact ⟨_, _, h.1, h.2, ⟨r, rfl, u, rfl, rfl⟩, fun _ => rfl⟩
      | min =>
        obtain ⟨x, hl, hm⟩ := h
        exact ⟨_, _, hl, hm, ⟨r, rfl, x, rfl, rfl⟩, by simp⟩
      | crossPos | crossNeg =>
        obtain ⟨x, y, hl, hm⟩ := h
        exact ⟨_, _, hl, hm, ⟨r, rfl, x, y, rfl, rfl⟩, by simp⟩
    refine ⟨_, ⟨he, hc, ⟨r.length, rfl⟩, fun h => ?_⟩, ?_, trivial⟩
    · rw [← hu h, ← ha, List.getElem?_append_right le_rfl, Nat.sub_self]
    · rw [Piece.row, List.append_assoc, orientedRow_append_iff]
      exact ⟨a, t, b, ha, rfl, rfl, hr⟩
  · rintro ⟨_, ⟨he, hc, ⟨q, rfl⟩, hu⟩, h, -⟩
    rw [Piece.row, List.append_assoc, orientedRow_append_iff] at h
    obtain ⟨a, t, b, ha, rfl, rfl, h⟩ := h
    obtain ⟨r, rfl, h'⟩ := (orientedRow_cons_iff he).1 h
    refine ⟨he, hc, a, r, ha, ?_⟩
    cases e with
    | id => exact absurd rfl he
    | max =>
      obtain ⟨x, rfl, rfl⟩ := h'
      have := hu rfl
      rw [← ha, List.getElem?_append_right le_rfl, Nat.sub_self] at this
      cases this
      exact ⟨rfl, rfl⟩
    | min =>
      obtain ⟨x, rfl, rfl⟩ := h'
      exact ⟨x, rfl, rfl⟩
    | crossPos | crossNeg =>
      obtain ⟨x, y, rfl, rfl⟩ := h'
      exact ⟨x, y, rfl, rfl⟩

/-- **The line below a word of pieces**: it is `m` if and only if the rows of the pieces have an
orientation with first line `l` and last line `m`. -/
theorem lineAfter_eq_some_iff {w : List Piece} {l m : List Bool} :
    lineAfter w l = some m ↔ ∃ s o, IsOrientation s (l :: o) ∧
      List.Forall₂ (fun x r => IsRowOf x r.1 r.2) w (s.zip o) ∧ (l :: o).getLast? = some m := by
  induction w generalizing l with
  | nil =>
    rw [lineAfter_nil]
    constructor
    · rintro h
      exact ⟨[], [], trivial, .nil, h⟩
    · rintro ⟨_ | ⟨r, s⟩, _ | ⟨b, o⟩, h, hf, hm⟩
      · exact hm
      · exact absurd h (by simp [IsOrientation])
      · exact absurd h (by simp [IsOrientation])
      · exact absurd hf (by simp)
  | cons x w ih =>
    rw [lineAfter_cons, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨b, hb, hm⟩
      obtain ⟨r, hr, h⟩ := nextLine_eq_some_iff.1 hb
      obtain ⟨s, o, ho, hf, hm⟩ := ih.1 hm
      exact ⟨r :: s, b :: o, ⟨h.1, ho⟩, .cons hr hf, by rwa [List.getLast?_cons_cons]⟩
    · rintro ⟨_ | ⟨r, s⟩, _ | ⟨b, o⟩, h, hf, hm⟩
      · exact absurd hf (by simp)
      · exact absurd hf (by simp)
      · exact absurd hf (by simp)
      · obtain ⟨hr, hf⟩ := List.forall₂_cons.1 hf
        exact ⟨b, nextLine_eq_some_iff.2 ⟨r, hr, h.1, trivial⟩,
          ih.2 ⟨s, o, h.2, hf, by rwa [List.getLast?_cons_cons] at hm⟩⟩

end Published2.Links.BorderedKnot
