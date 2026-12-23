/-
The pieces, directions and strands of the row of a level.
-/
import Canon.Kontsevich.Combinatorial.Diagram
import Canon.Lemmas.Diagram.SlicedCycle
import Canon.Lemmas.Diagram.SlicedOrientable
import Canon.Lemmas.Kontsevich.Combinatorial.LevelSteps

/-!
# The row of a level

The row of elementary pieces of a level of a decomposed parenthesised diagram joins every point
`p` of the cut above that is not an end of a minimum to the point `Kontsevich.Level.Shape.thru l p` of
the cut below, and the two ends of a maximum or of a minimum to each other; directions on the two
cuts that fit the row agree along the strands that go through and are opposite at the ends of a
maximum or minimum.

* `Kontsevich.Level.Shape.thru`, `Kontsevich.Level.Shape.IsCupEnd`, `Kontsevich.Level.Shape.IsCapEnd`.
* `Kontsevich.Level.Shape.simpleEnds_row`, `simpleThrough_row`, `exists_thru_eq`, `dirs_of_orientedRow`.
-/

open Diagram (Elementary simpleEnds simpleThrough)
open Diagram.Sliced (orientedRow)

namespace Kontsevich

namespace Level.Shape

/-- The point of the cut below a level to which the strand from the point `p` of the cut above
goes. -/
def thru : Level.Shape → ℕ → ℕ
  | .crossing _ _ i, p => if p = i then i + 1 else if p = i + 1 then i else p
  | .cap _ i, p => if p < i then p else p + 2
  | .cup _ i, p => if p < i then p else p - 2
  | .move .., p => p

/-- The points of the cut above a level that are ends of its minimum. -/
def IsCupEnd : Level.Shape → ℕ → Prop
  | .cup _ i, p => p = i ∨ p = i + 1
  | _, _ => False

/-- The points of the cut below a level that are ends of its maximum. -/
def IsCapEnd : Level.Shape → ℕ → Prop
  | .cap _ i, q => q = i ∨ q = i + 1
  | _, _ => False

end Level.Shape

end Kontsevich

namespace Diagram

/-- A run of vertical strands at the left of a row passes its strands down. -/
theorem simpleThrough_replicate_left (i : ℕ) (s : List Elementary) (side : Bool) (a : ℕ)
    (ha : a < i) : simpleThrough (List.replicate i .id ++ s) (side, a) = (!side, a) := by
  induction i generalizing a with
  | zero => omega
  | succ i ih =>
    rw [List.replicate_succ, List.cons_append, simpleThrough]
    by_cases h : a < Elementary.ends .id side
    · rw [if_pos h]
      obtain rfl : a = 0 := by simp [Elementary.ends] at h; omega
      simp [Elementary.through]
    · rw [if_neg h]
      simp only [Elementary.ends] at h ⊢
      rw [ih (a - 1) (by omega)]
      simp only [Prod.mk.injEq, true_and]
      omega

/-- Behind a run of vertical strands the row acts shifted. -/
theorem simpleThrough_replicate_right (i : ℕ) (s : List Elementary) (side : Bool) (a : ℕ) :
    simpleThrough (List.replicate i .id ++ s) (side, i + a) =
      ((simpleThrough s (side, a)).1, i + (simpleThrough s (side, a)).2) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.replicate_succ, List.cons_append, simpleThrough]
    have h : ¬ (i + 1 + a < Elementary.ends .id side) := by simp [Elementary.ends]
    rw [if_neg h]
    simp only [Elementary.ends]
    rw [show i + 1 + a - 1 = i + a by omega, ih]
    simp only [Prod.mk.injEq, true_and]
    omega

/-- The ends of a run of vertical strands and of a row. -/
theorem simpleEnds_replicate_append (i : ℕ) (s : List Elementary) (side : Bool) :
    simpleEnds (List.replicate i .id ++ s) side = i + simpleEnds s side := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.replicate_succ, List.cons_append, simpleEnds_cons, ih]
    simp only [Elementary.ends]
    omega

/-- The ends of a run of vertical strands. -/
theorem simpleEnds_replicate (i : ℕ) (side : Bool) :
    simpleEnds (List.replicate i .id) side = i := by
  simpa [simpleEnds] using simpleEnds_replicate_append i [] side

/-- Behind a piece the row is shifted by the ends of the piece. -/
theorem simpleThrough_cons_replicate (e : Elementary) (r : ℕ) (side : Bool)
    (a : ℕ) (ha : a < r) :
    simpleThrough (e :: List.replicate r .id) (side, e.ends side + a) =
      (!side, e.ends (!side) + a) := by
  rw [simpleThrough, if_neg (by simp)]
  simp only [Nat.add_sub_cancel_left]
  rw [← List.append_nil (List.replicate r Elementary.id),
      simpleThrough_replicate_left r [] side a ha]
  simp [Nat.add_comm]

/-- Directions that fit a run of vertical strands and a row agree on the run. -/
theorem orientedRow_replicate_append {i : ℕ} {s : List Elementary} {t b : List Bool}
    (h : orientedRow (List.replicate i .id ++ s) t b = true) :
    (∀ p < i, t.getD p false = b.getD p false) ∧
      ∃ t' b', orientedRow s t' b' = true ∧ t.length = i + t'.length ∧
        b.length = i + b'.length ∧
        (∀ p, t.getD (i + p) false = t'.getD p false) ∧
        ∀ p, b.getD (i + p) false = b'.getD p false := by
  induction i generalizing t b with
  | zero =>
    exact ⟨fun p hp => absurd hp (Nat.not_lt_zero p),
      t, b, by simpa using h, by simp, by simp, by simp, by simp⟩
  | succ i ih =>
    rw [List.replicate_succ, List.cons_append] at h
    rcases t with _ | ⟨x, t⟩
    · simp [orientedRow] at h
    rcases b with _ | ⟨y, b⟩
    · simp [orientedRow] at h
    simp only [orientedRow, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hxy, h⟩ := h
    obtain ⟨h1, t', b', h2, h3, h4, h5, h6⟩ := ih h
    refine ⟨fun p hp => ?_, t', b', h2, by simp [h3]; omega, by simp [h4]; omega,
      fun p => ?_, fun p => ?_⟩
    · cases p with
      | zero => simpa using hxy
      | succ p => simpa using h1 p (by omega)
    · rw [show i + 1 + p = (i + p) + 1 by omega, List.getD_cons_succ]
      exact h5 p
    · rw [show i + 1 + p = (i + p) + 1 by omega, List.getD_cons_succ]
      exact h6 p

/-- Directions that fit a run of vertical strands agree. -/
theorem orientedRow_replicate {r : ℕ} {t b : List Bool}
    (h : orientedRow (List.replicate r .id) t b = true) :
    t.length = r ∧ b.length = r ∧ ∀ p, t.getD p false = b.getD p false := by
  rw [← List.append_nil (List.replicate r Elementary.id)] at h
  obtain ⟨h1, t', b', h2, h3, h4, -, -⟩ := orientedRow_replicate_append h
  rcases t' with _ | _ <;> rcases b' with _ | _ <;> simp [orientedRow] at h2
  simp only [List.length_nil, add_zero] at h3 h4
  refine ⟨h3, h4, fun p => ?_⟩
  by_cases hp : p < r
  · exact h1 p hp
  · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]

end Diagram

namespace Kontsevich

namespace Level.Shape

open Diagram

/-- The ends of the row of a level are the points of its cuts. -/
theorem simpleEnds_row {l : Level.Shape} :
    simpleEnds l.row true = l.above.length ∧ simpleEnds l.row false = l.below.length := by
  cases l with
  | @crossing pos t i hp =>
    obtain ⟨e1, e2⟩ := width_crossing pos t i hp
    have hp' : i < t.length := hp
    simp only [row, List.append_assoc, List.singleton_append, simpleEnds_replicate_append,
      simpleEnds_cons, simpleEnds_replicate]
    cases pos <;> simp [Elementary.ends] <;> omega
  | @cap t i hp =>
    obtain ⟨e1, e2⟩ := width_cap t i hp
    have hp' : i < t.length := hp
    simp only [row, List.append_assoc, List.singleton_append, simpleEnds_replicate_append,
      simpleEnds_cons, simpleEnds_replicate, Elementary.ends]
    omega
  | @cup t i hp =>
    obtain ⟨e1, e2⟩ := width_cup t i hp
    have hp' : i < t.length := hp
    simp only [row, List.append_assoc, List.singleton_append, simpleEnds_replicate_append,
      simpleEnds_cons, simpleEnds_replicate, Elementary.ends]
    omega
  | @move rev t i A B C hp =>
    obtain ⟨e1, e2⟩ := width_move rev t i A B C hp
    simp only [row_move, simpleEnds_replicate, width, true_and]
    omega

/-- A strand through a level arrives below at `thru`, off the maximum. -/
theorem simpleThrough_row {l : Level.Shape} {p : ℕ} (hpw : p < l.above.length)
    (hne : ¬ l.IsCupEnd p) :
    simpleThrough l.row (true, p) = (false, l.thru p) ∧ l.thru p < l.below.length ∧
      ¬ l.IsCapEnd (l.thru p) := by
  cases l with
  | @crossing pos t i hp =>
    obtain ⟨e1, e2⟩ := width_crossing pos t i hp
    have hp' : i < t.length := hp
    refine ⟨?_, by simp only [thru]; split_ifs <;> omega, id⟩
    simp only [row, List.append_assoc, List.singleton_append, thru]
    rcases lt_or_ge p i with h | h
    · rw [simpleThrough_replicate_left _ _ _ _ h, if_neg (by omega), if_neg (by omega)]
      rfl
    · obtain ⟨a, rfl⟩ : ∃ a, p = i + a := ⟨p - i, by omega⟩
      rw [simpleThrough_replicate_right]
      rcases lt_or_ge a 2 with ha | ha
      · rw [simpleThrough, if_pos (by cases pos <;> simpa [Elementary.ends] using ha)]
        rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
          cases pos <;> simp [Elementary.through]
      · obtain ⟨c, rfl⟩ : ∃ c, a = 2 + c := ⟨a - 2, by omega⟩
        have h2 : ∀ s : Bool, (if pos then Elementary.crossPos else .crossNeg).ends s = 2 := by
          intro s; cases pos <;> simp [Elementary.ends]
        have h3 := simpleThrough_cons_replicate (if pos then Elementary.crossPos else .crossNeg)
          (t.length - 1 - i) true c (by omega)
        rw [h2, h2] at h3
        rw [h3, if_neg (by omega), if_neg (by omega)]
        rfl
  | @cap t i hp =>
    obtain ⟨e1, e2⟩ := width_cap t i hp
    have hp' : i < t.length := hp
    refine ⟨?_, by simp only [thru]; split_ifs <;> omega,
      by simp only [IsCapEnd, thru]; split_ifs <;> omega⟩
    simp only [row, List.append_assoc, List.singleton_append, thru]
    rcases lt_or_ge p i with h | h
    · rw [simpleThrough_replicate_left _ _ _ _ h, if_pos h]
      rfl
    · obtain ⟨a, rfl⟩ : ∃ a, p = i + a := ⟨p - i, by omega⟩
      have h3 := simpleThrough_cons_replicate Elementary.max (t.length - 1 - i) true a (by omega)
      simp only [Elementary.ends, Bool.not_true, Nat.zero_add] at h3
      rw [simpleThrough_replicate_right, h3, if_neg (by omega)]
      simp only [Prod.mk.injEq, true_and]
      omega
  | @cup t i hp =>
    obtain ⟨e1, e2⟩ := width_cup t i hp
    have hp' : i < t.length := hp
    simp only [IsCupEnd] at hne
    refine ⟨?_, by simp only [thru]; split_ifs <;> omega, id⟩
    simp only [row, List.append_assoc, List.singleton_append, thru]
    rcases lt_or_ge p i with h | h
    · rw [simpleThrough_replicate_left _ _ _ _ h, if_pos h]
      rfl
    · obtain ⟨a, rfl⟩ : ∃ a, p = i + 2 + a := ⟨p - i - 2, by omega⟩
      have h3 := simpleThrough_cons_replicate Elementary.min (t.length - 1 - i) true a (by omega)
      simp only [Elementary.ends, Bool.not_true, Nat.zero_add] at h3
      rw [Nat.add_assoc, simpleThrough_replicate_right, h3, if_neg (by omega)]
      simp only [Prod.mk.injEq, true_and]
      omega
  | @move rev t i A B C hp =>
    obtain ⟨e1, e2⟩ := width_move rev t i A B C hp
    refine ⟨?_, by simp only [thru]; omega, id⟩
    simp only [row_move, width, thru]
    rw [← List.append_nil (List.replicate _ Elementary.id),
      simpleThrough_replicate_left _ _ _ _ hpw]
    rfl

/-- Every point below a level off its maximum is reached by a strand through it. -/
theorem exists_thru_eq {l : Level.Shape} {q : ℕ} (hqw : q < l.below.length)
    (hne : ¬ l.IsCapEnd q) : ∃ p < l.above.length, ¬ l.IsCupEnd p ∧ l.thru p = q := by
  cases l with
  | @crossing pos t i hp =>
    obtain ⟨e1, e2⟩ := width_crossing pos t i hp
    have hp' : i < t.length := hp
    refine ⟨if q = i then i + 1 else if q = i + 1 then i else q, by split_ifs <;> omega, id, ?_⟩
    simp only [thru]
    split_ifs <;> omega
  | @cap t i hp =>
    obtain ⟨e1, e2⟩ := width_cap t i hp
    have hp' : i < t.length := hp
    simp only [IsCapEnd] at hne
    refine ⟨if q < i then q else q - 2, by split_ifs <;> omega, id, ?_⟩
    simp only [thru]
    split_ifs <;> omega
  | @cup t i hp =>
    obtain ⟨e1, e2⟩ := width_cup t i hp
    have hp' : i < t.length := hp
    refine ⟨if q < i then q else q + 2, by split_ifs <;> omega,
      by simp only [IsCupEnd]; split_ifs <;> omega, ?_⟩
    simp only [thru]
    split_ifs <;> omega
  | @move rev t i A B C hp =>
    obtain ⟨e1, e2⟩ := width_move rev t i A B C hp
    exact ⟨q, by omega, id, rfl⟩

/-- The two ends of a maximum are joined. -/
theorem simpleThrough_row_cap (t : FreeMagma Unit) (i : ℕ) {hi : i < t.length} :
    simpleThrough (cap t i (hi := hi)).row (false, i) = (false, i + 1) ∧
      simpleThrough (cap t i (hi := hi)).row (false, i + 1) = (false, i) := by
  simp only [row, List.append_assoc, List.singleton_append]
  constructor
  · have h0 := simpleThrough_replicate_right i
      (Elementary.max :: List.replicate (t.length - 1 - i) .id) false 0
    simp only [Nat.add_zero] at h0
    rw [h0, simpleThrough, if_pos (by simp [Elementary.ends])]
    simp [Elementary.through]
  · rw [simpleThrough_replicate_right, simpleThrough, if_pos (by simp [Elementary.ends])]
    simp [Elementary.through]

/-- The two ends of a minimum are joined. -/
theorem simpleThrough_row_cup (t : FreeMagma Unit) (i : ℕ) {hi : i < t.length} :
    simpleThrough (cup t i (hi := hi)).row (true, i) = (true, i + 1) ∧
      simpleThrough (cup t i (hi := hi)).row (true, i + 1) = (true, i) := by
  simp only [row, List.append_assoc, List.singleton_append]
  constructor
  · have h0 := simpleThrough_replicate_right i
      (Elementary.min :: List.replicate (t.length - 1 - i) .id) true 0
    simp only [Nat.add_zero] at h0
    rw [h0, simpleThrough, if_pos (by simp [Elementary.ends])]
    simp [Elementary.through]
  · rw [simpleThrough_replicate_right, simpleThrough, if_pos (by simp [Elementary.ends])]
    simp [Elementary.through]

/-- Directions that fit the row of a level: as many as points, equal along the strands that go
through, opposite at the ends of a maximum and of a minimum. -/
theorem dirs_of_orientedRow {l : Level.Shape} {t b : List Bool}
    (h : orientedRow l.row t b = true) :
    t.length = l.above.length ∧ b.length = l.below.length ∧
      (∀ p < l.above.length, ¬ l.IsCupEnd p → b.getD (l.thru p) false = t.getD p false) ∧
      (∀ tr i hi, l = .cap tr i (hi := hi) → b.getD (i + 1) false = !b.getD i false) ∧
      ∀ tr i hi, l = .cup tr i (hi := hi) → t.getD (i + 1) false = !t.getD i false := by
  cases l with
  | @crossing pos tr i hp =>
    obtain ⟨e1, e2⟩ := width_crossing pos tr i hp
    have hp' : i < tr.length := hp
    simp only [row, List.append_assoc, List.singleton_append] at h
    obtain ⟨h1, t', b', h2, h3, h4, h5, h6⟩ := orientedRow_replicate_append h
    rcases t' with _ | ⟨x₀, _ | ⟨x₁, t''⟩⟩ <;>
      rcases b' with _ | ⟨y₀, _ | ⟨y₁, b''⟩⟩ <;>
      cases pos <;> simp [orientedRow] at h2
    all_goals
      obtain ⟨⟨hx, hy⟩, h2⟩ := h2
      obtain ⟨r1, r2, r3⟩ := orientedRow_replicate h2
      simp only [List.length_cons] at h3 h4
      refine ⟨by omega, by omega, fun p hpw _ => ?_, fun _ _ _ e => (nomatch e),
        fun _ _ _ e => (nomatch e)⟩
      simp only [thru]
      rcases lt_or_ge p i with hlt | hge
      · rw [if_neg (by omega), if_neg (by omega)]
        exact (h1 p hlt).symm
      · obtain ⟨a, rfl⟩ : ∃ a, p = i + a := ⟨p - i, by omega⟩
        rcases a with _ | _ | a
        · rw [if_pos (by omega), h5 0, h6 1]
          simpa using hx.symm
        · rw [if_neg (by omega), if_pos (by omega), show (i : ℕ) = i + 0 from rfl]
          rw [h6 0, h5 1]
          simpa using hy.symm
        · rw [if_neg (by omega), if_neg (by omega), h5, h6]
          simp only [List.getD_cons_succ]
          exact (r3 a).symm
  | @cap tr i hp =>
    obtain ⟨e1, e2⟩ := width_cap tr i hp
    have hp' : i < tr.length := hp
    simp only [row, List.append_assoc, List.singleton_append] at h
    obtain ⟨h1, t', b', h2, h3, h4, h5, h6⟩ := orientedRow_replicate_append h
    rcases b' with _ | ⟨y₀, _ | ⟨y₁, b''⟩⟩ <;> simp [orientedRow] at h2
    obtain ⟨hy, h2⟩ := h2
    obtain ⟨r1, r2, r3⟩ := orientedRow_replicate h2
    simp only [List.length_cons] at h4
    refine ⟨by omega, by omega, fun p hpw _ => ?_, fun tr' i' _ e => ?_,
      fun _ _ _ e => (nomatch e)⟩
    · simp only [thru]
      rcases lt_or_ge p i with hlt | hge
      · rw [if_pos hlt]
        exact (h1 p hlt).symm
      · obtain ⟨a, rfl⟩ : ∃ a, p = i + a := ⟨p - i, by omega⟩
        rw [if_neg (by omega), h5, show i + a + 2 = i + (a + 1 + 1) by omega, h6]
        simp only [List.getD_cons_succ]
        exact (r3 a).symm
    · cases e
      rw [h6 1, show (i : ℕ) = i + 0 from rfl, h6 0]
      revert hy
      cases y₀ <;> cases y₁ <;> simp
  | @cup tr i hp =>
    obtain ⟨e1, e2⟩ := width_cup tr i hp
    have hp' : i < tr.length := hp
    simp only [row, List.append_assoc, List.singleton_append] at h
    obtain ⟨h1, t', b', h2, h3, h4, h5, h6⟩ := orientedRow_replicate_append h
    rcases t' with _ | ⟨x₀, _ | ⟨x₁, t''⟩⟩ <;> simp [orientedRow] at h2
    obtain ⟨hx, h2⟩ := h2
    obtain ⟨r1, r2, r3⟩ := orientedRow_replicate h2
    simp only [List.length_cons] at h3
    refine ⟨by omega, by omega, fun p hpw hne => ?_, fun _ _ _ e => (nomatch e),
      fun tr' i' _ e => ?_⟩
    · simp only [IsCupEnd] at hne
      simp only [thru]
      rcases lt_or_ge p i with hlt | hge
      · rw [if_pos hlt]
        exact (h1 p hlt).symm
      · obtain ⟨a, rfl⟩ : ∃ a, p = i + (a + 1 + 1) := ⟨p - i - 2, by omega⟩
        rw [if_neg (by omega), h5, show i + (a + 1 + 1) - 2 = i + a by omega, h6]
        simp only [List.getD_cons_succ]
        exact (r3 a).symm
    · cases e
      rw [h5 1, show (i : ℕ) = i + 0 from rfl, h5 0]
      revert hx
      cases x₀ <;> cases x₁ <;> simp
  | @move rev tr i A B C hp =>
    obtain ⟨e1, e2⟩ := width_move rev tr i A B C hp
    simp only [row_move] at h
    obtain ⟨r1, r2, r3⟩ := orientedRow_replicate h
    simp only [width] at r1 r2
    exact ⟨by omega, by omega, fun p _ _ => (r3 p).symm, fun _ _ _ e => (nomatch e),
      fun _ _ _ e => (nomatch e)⟩

end Level.Shape

end Kontsevich
