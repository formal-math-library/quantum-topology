/-
The levels that put a small ring round a vertical strand of a parenthesised diagram.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.LevelRows
import Canon.Lemmas.NonAssocWordSubst
import Mathlib.Tactic.FinCases

/-!
# The levels of a ring round a strand

At a cut with the bracketing `t` a ring round the strand at the point `p` takes six levels: a
maximum on the right of the strand, a move of brackets, two positive crossings, the move back and
a minimum.  The five new cuts have two points more.

* `Kontsevich.Level.Shape.splitLeaf`: a bracketing with a leaf replaced by a pair.
* `Kontsevich.Level.Shape.ringShapes`: the six levels.
* `Kontsevich.Level.Shape.ringShapes_brackets`: they join up.
* `Kontsevich.Level.Shape.orientedRow_ringShape`: their directions, with the strand and the left
  side of the ring directed downwards.
* `Kontsevich.Level.Shape.midPlace`, `Kontsevich.Level.Shape.simpleThrough_ringShape`: how the
  old strands pass through them.
* `Kontsevich.Level.Shape.ringPath`, `Kontsevich.Level.Shape.simpleThrough_ringShape_sides`: how the ring
  passes through them.
-/

namespace Kontsevich.Level.Shape

open Diagram (Elementary simpleThrough)
open Diagram.Sliced (orientedRow)

/-- A bracketing with the leaf `i` replaced by a pair. -/
def splitLeaf : FreeMagma Unit → ℕ → FreeMagma Unit
  | .of a, _ => .of a * .of a
  | .mul x y, i =>
    if i < x.length then splitLeaf x i * y else x * splitLeaf y (i - x.length)

/-- A bracketing with a leaf replaced by a pair has one leaf more. -/
theorem length_splitLeaf (t : FreeMagma Unit) (i : ℕ) : (splitLeaf t i).length = t.length + 1 := by
  induction t generalizing i with
  | ih1 a => rfl
  | ih2 x y hx hy =>
    have hl : (x * y).length = x.length + y.length := rfl
    show (if i < x.length then splitLeaf x i * y else x * splitLeaf y (i - x.length)).length = _
    split_ifs
    · show (splitLeaf x i).length + y.length = _
      rw [hx, hl]
      omega
    · show x.length + (splitLeaf y (i - x.length)).length = _
      rw [hy, hl]
      omega

/-- Putting the one-letter word at a leaf changes nothing. -/
theorem substAt_of (t : FreeMagma Unit) (i : ℕ) :
    NonAssocWord.substAt (NonAssocWord.of ()) t i = (t : NonAssocWord Unit) := by
  induction t generalizing i with
  | ih1 a =>
    show (if i = 0 then _ else _) = _
    split_ifs <;> rfl
  | ih2 x y hx hy =>
    show (if i < x.length then _ else _) = _
    rw [hx, hy]
    split_ifs <;> rfl

/-- Putting a word at either leaf of the pair is putting it beside a letter at the old leaf. -/
theorem substAt_splitLeaf (u : NonAssocWord Unit) (t : FreeMagma Unit) {i : ℕ} (hi : i < t.length) :
    NonAssocWord.substAt u (splitLeaf t i) i =
        NonAssocWord.substAt (u * NonAssocWord.of ()) t i ∧
      NonAssocWord.substAt u (splitLeaf t i) (i + 1) =
        NonAssocWord.substAt (NonAssocWord.of () * u) t i := by
  induction t generalizing i with
  | ih1 a =>
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    exact ⟨rfl, rfl⟩
  | ih2 x y hx hy =>
    have hl : (x * y).length = x.length + y.length := rfl
    have e : ∀ (x' y' : FreeMagma Unit) (w : NonAssocWord Unit) (n : ℕ),
        NonAssocWord.substAt w (x' * y') n =
          if n < x'.length then NonAssocWord.substAt w x' n * (y' : NonAssocWord Unit)
          else (x' : NonAssocWord Unit) * NonAssocWord.substAt w y' (n - x'.length) :=
      fun _ _ _ _ => rfl
    have es : splitLeaf (x * y) i =
        if i < x.length then splitLeaf x i * y else x * splitLeaf y (i - x.length) := rfl
    rw [es]
    by_cases h : i < x.length
    · obtain ⟨h1, h2⟩ := hx h
      have := length_splitLeaf x i
      simp only [if_pos h, e, if_pos (show i < (splitLeaf x i).length by omega),
        if_pos (show i + 1 < (splitLeaf x i).length by omega), h1, h2]
      exact ⟨trivial, trivial⟩
    · obtain ⟨h1, h2⟩ := hy (i := i - x.length) (by omega)
      simp only [if_neg h, e, if_neg (show ¬ i + 1 < x.length by omega),
        show i + 1 - x.length = i - x.length + 1 by omega, h1, h2]
      exact ⟨trivial, trivial⟩

/-- The six levels of a ring round the strand at the point `p` of a cut with the bracketing `t`:
a maximum, a move, two positive crossings, the move back and a minimum. -/
def ringShape (t : FreeMagma Unit) (p : ℕ) (hp : p < t.length) : Fin 6 → Level.Shape :=
  ![.cap (splitLeaf t p) (p + 1) (hi := by rw [length_splitLeaf]; omega),
    .move false t p (.of ()) (.of ()) (.of ()) (hi := hp),
    .crossing true (splitLeaf t p) p (hi := by rw [length_splitLeaf]; omega),
    .crossing true (splitLeaf t p) p (hi := by rw [length_splitLeaf]; omega),
    .move true t p (.of ()) (.of ()) (.of ()) (hi := hp),
    .cup (splitLeaf t p) (p + 1) (hi := by rw [length_splitLeaf]; omega)]

/-- The six levels of a ring, from the top down. -/
def ringShapes (t : FreeMagma Unit) (p : ℕ) (hp : p < t.length) : List Level.Shape :=
  List.ofFn (ringShape t p hp)

variable (t : FreeMagma Unit) (p : ℕ) (hp : p < t.length)

/-- The levels of a ring join up, and begin and end at the bracketing `t`. -/
theorem ringShapes_brackets :
    (ringShapes t p hp).map above ++ [(t : NonAssocWord Unit)] =
      (t : NonAssocWord Unit) :: (ringShapes t p hp).map below := by
  obtain ⟨-, e0⟩ := substAt_splitLeaf 1 t hp
  obtain ⟨e1, e2⟩ := substAt_splitLeaf pair t hp
  simp only [mul_one, substAt_of] at e0
  rw [ringShapes]
  simp only [ringShape, List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, List.map_cons, List.map_nil, List.cons_append, List.nil_append, above,
    below, e0, e1, e2, if_true, if_false, Bool.false_eq_true]
  rfl

/-- The numbers of points on the cuts of the levels of a ring. -/
theorem length_ringShape (a : Fin 6) :
    (ringShape t p hp a).above.length = (if a = 0 then t.length else t.length + 2) ∧
      (ringShape t p hp a).below.length = if a = 5 then t.length else t.length + 2 := by
  have hs := length_splitLeaf t p
  have h1 : ((.of () : FreeMagma Unit)).length = 1 := rfl
  obtain ⟨c1, c2⟩ := width_cap (splitLeaf t p) (p + 1) (by omega)
  obtain ⟨u1, u2⟩ := width_cup (splitLeaf t p) (p + 1) (by omega)
  obtain ⟨x1, x2⟩ := width_crossing true (splitLeaf t p) p (by omega)
  obtain ⟨m1, m2⟩ := width_move false t p (.of ()) (.of ()) (.of ()) hp
  obtain ⟨n1, n2⟩ := width_move true t p (.of ()) (.of ()) (.of ()) hp
  fin_cases a <;> simp [ringShape] <;> omega

/-- The directions along the five new cuts: the strand and the left side of the ring downwards,
the right side upwards, all others as before. -/
def ringDirs (s : List Bool) (p : ℕ) : List Bool :=
  s.take p ++ [false, false, true] ++ s.drop (p + 1)

/-- A run of vertical strands at the left of a row keeps its directions. -/
theorem _root_.Diagram.orientedRow_replicate_append_self (A : List Bool) (r : List Elementary)
    (x y : List Bool) :
    orientedRow (List.replicate A.length .id ++ r) (A ++ x) (A ++ y) = orientedRow r x y := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    rw [List.length_cons, List.replicate_succ, List.cons_append, List.cons_append,
      List.cons_append, orientedRow]
    simp [ih]

/-- A row of vertical strands keeps its directions. -/
theorem _root_.Diagram.orientedRow_replicate_self (A : List Bool) :
    orientedRow (List.replicate A.length .id) A A = true := by
  have h := Diagram.orientedRow_replicate_append_self A [] [] []
  simpa [orientedRow] using h

/-- The directions fit the levels of a ring when the strand goes down. -/
theorem orientedRow_ringShape {s : List Bool} (hs : s.length = t.length)
    (hdown : s.getD p false = false) (a : Fin 6) :
    orientedRow (ringShape t p hp a).row (if a = 0 then s else ringDirs s p)
      (if a = 5 then s else ringDirs s p) = true := by
  have hps : p < s.length := by omega
  have hlen := length_splitLeaf t p
  set A := s.take p with hA
  set B := s.drop (p + 1) with hB
  have hAl : A.length = p := by simp [hA]; omega
  have hBl : B.length = t.length - 1 - p := by simp [hB]; omega
  have hsplit : s = A ++ [false] ++ B := by
    conv_lhs => rw [← List.take_append_drop p s, List.drop_eq_getElem_cons hps]
    rw [List.getD_eq_getElem _ _ hps] at hdown
    simp [hA, hB, hdown]
  have hd : ringDirs s p = A ++ [false, false, true] ++ B := rfl
  have hring : (ringDirs s p).length = t.length + 2 := by
    rw [hd]
    simp
    omega
  have hAf : (A ++ [false]).length = p + 1 := by simp [hAl]
  have hcap : orientedRow (List.replicate (A ++ [false]).length .id ++
      (Elementary.max :: List.replicate B.length .id)) ((A ++ [false]) ++ B)
      ((A ++ [false]) ++ ([false, true] ++ B)) = true := by
    rw [Diagram.orientedRow_replicate_append_self]
    show ((false != true) && orientedRow (List.replicate B.length .id) B B) = true
    simp [Diagram.orientedRow_replicate_self]
  have hcup : orientedRow (List.replicate (A ++ [false]).length .id ++
      (Elementary.min :: List.replicate B.length .id)) ((A ++ [false]) ++ ([false, true] ++ B))
      ((A ++ [false]) ++ B) = true := by
    rw [Diagram.orientedRow_replicate_append_self]
    show ((false != true) && orientedRow (List.replicate B.length .id) B B) = true
    simp [Diagram.orientedRow_replicate_self]
  have hcr : orientedRow (List.replicate A.length .id ++
      (Elementary.crossPos :: List.replicate ([true] ++ B).length .id))
      (A ++ ([false, false] ++ ([true] ++ B))) (A ++ ([false, false] ++ ([true] ++ B))) = true := by
    rw [Diagram.orientedRow_replicate_append_self]
    show ((false == false) && (false == false) &&
      orientedRow (List.replicate ([true] ++ B).length .id) ([true] ++ B) ([true] ++ B)) = true
    simp only [BEq.rfl, Bool.true_and]
    exact Diagram.orientedRow_replicate_self _
  rw [hAf, hBl] at hcap hcup
  rw [hAl, show ([true] ++ B).length = t.length - p by simp; omega] at hcr
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hcap hcup hcr hd hsplit
  have h1 : ((.of () : FreeMagma Unit)).length = 1 := rfl
  obtain ⟨m1, -⟩ := width_move false t p (.of ()) (.of ()) (.of ()) hp
  obtain ⟨n1, -⟩ := width_move true t p (.of ()) (.of ()) (.of ()) hp
  fin_cases a <;> simp [ringShape, row, hlen]
  · rw [hd, show t.length - (p + 1) = t.length - 1 - p by omega]
    conv_lhs => arg 2; rw [hsplit]
    exact hcap
  · refine (congrArg (fun m => orientedRow (List.replicate m Elementary.id) _ _) ?_).trans
      (Diagram.orientedRow_replicate_self _)
    show (move false t p (.of ()) (.of ()) (.of ()) (hi := hp)).above.length = _
    omega
  · rw [hd]
    exact hcr
  · rw [hd]
    exact hcr
  · refine (congrArg (fun m => orientedRow (List.replicate m Elementary.id) _ _) ?_).trans
      (Diagram.orientedRow_replicate_self _)
    show (move true t p (.of ()) (.of ()) (.of ()) (hi := hp)).above.length = _
    omega
  · rw [hd, show t.length - (p + 1) = t.length - 1 - p by omega]
    conv_lhs => arg 3; rw [hsplit]
    exact hcup

/-- The place on the new cut `a`, counted from `0`, of the point `b` of the old cut. -/
def midPlace (p a b : ℕ) : ℕ :=
  if b < p then b else if b = p then (if a = 2 then p + 1 else p) else b + 2

/-- The places of an old point on the cuts above and below the levels of a ring. -/
def passPlace (p : ℕ) : ℕ → ℕ → ℕ
  | 0, b => b
  | 6, b => b
  | a + 1, b => midPlace p a b

/-- The old strands pass through the levels of a ring. -/
theorem simpleThrough_ringShape (b : ℕ) (hb : b < t.length) (a : Fin 6) :
    simpleThrough (ringShape t p hp a).row (true, passPlace p a b) =
        (false, passPlace p (a + 1) b) ∧
      simpleThrough (ringShape t p hp a).row (false, passPlace p (a + 1) b) =
        (true, passPlace p a b) := by
  obtain ⟨hw, -⟩ := length_ringShape t p hp a
  have key : ¬ (ringShape t p hp a).IsCupEnd (passPlace p a b) ∧
      passPlace p a b < (ringShape t p hp a).above.length ∧
      (ringShape t p hp a).thru (passPlace p a b) = passPlace p (a + 1) b := by
    rw [hw]
    fin_cases a <;> simp [ringShape, passPlace, midPlace, IsCupEnd, thru] <;>
      (try split_ifs) <;> omega
  obtain ⟨h1, -, -⟩ := simpleThrough_row key.2.1 key.1
  rw [key.2.2] at h1
  refine ⟨h1, ?_⟩
  rw [← h1]
  exact Diagram.simpleThrough_simpleThrough_of_lt (simpleEnds_row.1.symm ▸ key.2.1)

/-- The cuts and places of the ring from the top, down its left side and up its right side. -/
def ringPath (p : ℕ) : List (ℕ × ℕ) :=
  [(0, p + 1), (1, p + 1), (2, p), (3, p + 1), (4, p + 1),
    (4, p + 2), (3, p + 2), (2, p + 2), (1, p + 2), (0, p + 2)]

/-- The right side of the ring turns over the maximum into the left one, and the left side under
the minimum into the right one. -/
theorem simpleThrough_ringShape_turn :
    simpleThrough (ringShape t p hp 0).row (false, p + 2) = (false, p + 1) ∧
      simpleThrough (ringShape t p hp 5).row (true, p + 1) = (true, p + 2) :=
  ⟨(simpleThrough_row_cap (splitLeaf t p) (p + 1)).2,
    (simpleThrough_row_cup (splitLeaf t p) (p + 1)).1⟩

/-- The two sides of the ring pass through the moves and the crossings. -/
theorem simpleThrough_ringShape_sides {a : Fin 6} (h0 : a ≠ 0) (h5 : a ≠ 5) :
    simpleThrough (ringShape t p hp a).row (true, if a = 3 then p else p + 1) =
        (false, if a = 2 then p else p + 1) ∧
      simpleThrough (ringShape t p hp a).row (false, p + 2) = (true, p + 2) := by
  obtain ⟨hw, -⟩ := length_ringShape t p hp a
  rw [if_neg h0] at hw
  have key : (¬ (ringShape t p hp a).IsCupEnd (if a = 3 then p else p + 1) ∧
      (ringShape t p hp a).thru (if a = 3 then p else p + 1) = if a = 2 then p else p + 1) ∧
      ¬ (ringShape t p hp a).IsCupEnd (p + 2) ∧ (ringShape t p hp a).thru (p + 2) = p + 2 := by
    fin_cases a <;> simp [ringShape, IsCupEnd, thru] at h0 h5 ⊢
  obtain ⟨h, -, -⟩ := simpleThrough_row (p := if a = 3 then p else p + 1)
    (by rw [hw]; split_ifs <;> omega) key.1.1
  obtain ⟨h', -, -⟩ := simpleThrough_row (p := p + 2) (by rw [hw]; omega) key.2.1
  rw [key.1.2] at h
  rw [key.2.2] at h'
  refine ⟨h, ?_⟩
  rw [← h']
  exact Diagram.simpleThrough_simpleThrough_of_lt (by rw [simpleEnds_row.1, hw]; omega)

end Kontsevich.Level.Shape
