/-
Passages of a line of unit squares over a graph.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.WordPassages
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.SuccPred.IntervalSucc

/-!
# Passages over a graph

A line that never goes to the left is the graph of its heights at the columns of the grid.  Another
line passes over it with a given sign exactly when the heights of the two lines differ enough over
the same distance of columns.

## Main definitions

* `Words.edgeSide`: the side of a graph on which an edge lies.
* `Words.IsGraph`: a line that goes to the right, with its heights.
* `Words.IsLevel`: steps to another column.

## Main results

* `Words.IsGraph.passes_iff`: passages over a graph by heights.
-/

namespace FurtherProofs.GraphManifold.Words

/-! ### Graphs -/

/-- The side of the graph of `c` on which an edge of a square lies. -/
def edgeSide (c : ℤ → ℤ) (x y : ℤ) (f : ZMod 4) : ℤ :=
  if f = 3 then if c (x + 1) < y then 1 else if y < c (x + 1) then -1 else 0
  else if f = 1 then if c x < y then 1 else if y < c x then -1 else 0
  else if f = 2 then
    if c x ≤ y ∧ c (x + 1) ≤ y then 1 else if y < c x ∧ y < c (x + 1) then -1 else 0
  else if c x < y ∧ c (x + 1) < y then 1 else if y ≤ c x ∧ y ≤ c (x + 1) then -1 else 0

/-- The four directions. -/
theorem direction_cases (f : ZMod 4) : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 := by
  revert f; decide

section

variable (c : ℤ → ℤ) (x y : ℤ)

/-- The lower edge. -/
theorem edgeSide_zero : edgeSide c x y 0 =
    if c x < y ∧ c (x + 1) < y then 1 else if y ≤ c x ∧ y ≤ c (x + 1) then -1 else 0 := rfl

/-- The left edge. -/
theorem edgeSide_one : edgeSide c x y 1 =
    if c x < y then 1 else if y < c x then -1 else 0 := rfl

/-- The upper edge. -/
theorem edgeSide_two : edgeSide c x y 2 =
    if c x ≤ y ∧ c (x + 1) ≤ y then 1 else if y < c x ∧ y < c (x + 1) then -1 else 0 := rfl

/-- The right edge. -/
theorem edgeSide_three : edgeSide c x y 3 =
    if c (x + 1) < y then 1 else if y < c (x + 1) then -1 else 0 := rfl

/-- An edge of two squares has one side. -/
theorem edgeSide_step (f : ZMod 4) :
    edgeSide c (x + stepX f) (y + stepY f) (f + 2) = edgeSide c x y f := by
  rcases direction_cases f with rfl | rfl | rfl | rfl
  · show edgeSide c (x + 0) (y + -1) 2 = _
    simp only [edgeSide_zero, edgeSide_two, add_zero]
    split_ifs <;> omega
  · show edgeSide c (x + -1) (y + 0) 3 = _
    simp only [edgeSide_one, edgeSide_three, add_zero, neg_add_cancel_right]
  · show edgeSide c (x + 0) (y + 1) 0 = _
    simp only [edgeSide_zero, edgeSide_two, add_zero]
    split_ifs <;> omega
  · show edgeSide c (x + 1) (y + 0) 1 = _
    simp only [edgeSide_one, edgeSide_three, add_zero]

variable {c x y}

/-- The sides of the edges of a square through which the graph passes. -/
theorem edgeSide_eq {s d : ZMod 4}
    (hs : s = 1 ∧ c x = y ∨ s = 0 ∧ c x < y ∨ s = 2 ∧ y < c x)
    (hd : d = 3 ∧ c (x + 1) = y ∨ d = 2 ∧ y < c (x + 1) ∨ d = 0 ∧ c (x + 1) < y) (h : d ≠ s)
    (f : ZMod 4) : edgeSide c x y f = -1 * turn s d f := by
  rcases hs with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
    rcases hd with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
    first
    | exact absurd rfl h
    | rcases direction_cases f with rfl | rfl | rfl | rfl <;>
        simp only [edgeSide_zero, edgeSide_one, edgeSide_two, edgeSide_three] <;>
        split_ifs <;> first | omega | decide

/-- If the edges of a square lie on different sides of the graph, then the square lies on it. -/
theorem mem_of_edgeSide_ne {f g : ZMod 4} (h : edgeSide c x y f ≠ edgeSide c x y g) :
    c x ≤ y ∧ y ≤ c (x + 1) ∨ c (x + 1) ≤ y ∧ y ≤ c x := by
  by_contra hn
  have key : ∀ f, edgeSide c x y f = if c x < y then 1 else -1 := fun f => by
    rcases direction_cases f with rfl | rfl | rfl | rfl <;>
      simp only [edgeSide_zero, edgeSide_one, edgeSide_two, edgeSide_three] <;>
      split_ifs <;> omega
  exact h ((key f).trans (key g).symm)

end

/-- Integers that grow by at most one take all values between. -/
theorem exists_eq_of_le {f : ℤ → ℤ} (h : ∀ n, f (n + 1) ≤ f n + 1) {k a b : ℤ} (hab : a ≤ b)
    (ha : f a ≤ k) (hb : k ≤ f b) : ∃ n, a ≤ n ∧ n ≤ b ∧ f n = k := by
  obtain ⟨d, rfl⟩ := Int.le.dest hab
  induction d with
  | zero => exact ⟨a, le_rfl, by simp, le_antisymm ha (by simpa using hb)⟩
  | succ d ih =>
    by_cases hk : k ≤ f (a + d)
    · obtain ⟨n, h1, h2, h3⟩ := ih (by omega) hk
      exact ⟨n, h1, by push_cast; omega, h3⟩
    · refine ⟨a + (d + 1 : ℕ), by omega, le_rfl, ?_⟩
      have := h (a + d)
      rw [Nat.cast_succ, ← add_assoc] at hb ⊢
      omega

/-- The line `b` through the squares `(u m, v m)` goes to the right, crossing the column `k` in the
height `c k`. -/
structure IsGraph (c : ℤ → ℤ) (b : ℤ → ZMod 4) (u v : ℤ → ℤ) : Prop where
  isWalk : IsWalk b u v
  isReducedLine : IsReducedLine b
  ne_one (m : ℤ) : b m ≠ 1
  height (m : ℤ) (h : b m = 3) : c (u m + 1) = v m
  exists_column (k : ℤ) : ∃ m, b m = 3 ∧ u m + 1 = k

namespace IsGraph

variable {c : ℤ → ℤ} {b : ℤ → ZMod 4} {u v : ℤ → ℤ} (h : IsGraph c b u v)

include h

/-- The line never goes to the left. -/
theorem le_succ (m : ℤ) : u m ≤ u (m + 1) := by
  have key : ∀ d : ZMod 4, d ≠ 1 → 0 ≤ stepX d := by decide
  rw [h.isWalk.x_succ]
  have := key _ (h.ne_one m)
  omega

/-- The line never goes to the left. -/
theorem mono {m m' : ℤ} (hm : m ≤ m') : u m ≤ u m' :=
  monotone_int_of_le_succ h.le_succ hm

/-- The line goes on towards the height of the next column. -/
theorem next (m : ℤ) : b m = 3 ∧ c (u m + 1) = v m ∨ b m = 2 ∧ v m < c (u m + 1) ∨
    b m = 0 ∧ c (u m + 1) < v m := by
  have key : ∀ (d : ℕ) (m : ℤ), b (m + d) = 3 → u (m + d) = u m →
      (b m = 2 → v m < v (m + d)) ∧ (b m = 0 → v (m + d) < v m) := by
    intro d
    induction d with
    | zero => intro m h1 _; simp at h1; simp [h1]; decide
    | succ d ih =>
      intro m h1 h2
      rw [Nat.cast_succ, add_comm (d : ℤ), ← add_assoc] at h1 h2 ⊢
      have h5 := h.mono (show m + 1 ≤ m + 1 + d by omega)
      have h6 := h.le_succ m
      have h9 := h.isReducedLine m
      have h3 : b (m + 1) = 3 → d = 0 := fun e => by
        by_contra hd
        have e1 := h.isWalk.of_three e
        have e2 := h.mono (show m + 1 + 1 ≤ m + 1 + d by omega)
        omega
      obtain ⟨h7, h8⟩ := ih (m + 1) h1 (by omega)
      refine ⟨fun e => ?_, fun e => ?_⟩ <;> rw [e] at h9 <;>
        [have h4 := (h.isWalk.of_two e).2; have h4 := (h.isWalk.of_zero e).2] <;>
        rcases direction_cases (b (m + 1)) with e' | e' | e' | e' <;>
        first
        | exact absurd e' h9
        | exact absurd e' (h.ne_one _)
        | (have := h3 e'; subst this; rw [Nat.cast_zero, add_zero]; omega)
        | (have := h7 e'; omega)
        | (have := h8 e'; omega)
  obtain ⟨m', h1, h2⟩ := h.exists_column (u m + 1)
  have hm : m ≤ m' := by
    by_contra hm
    have e1 := h.isWalk.of_three h1
    have e2 := h.mono (show m' + 1 ≤ m by omega)
    omega
  obtain ⟨d, rfl⟩ := Int.le.dest hm
  have h3 := h.height _ h1
  rw [h2] at h3
  obtain ⟨h4, h5⟩ := key d m h1 (by omega)
  rw [h3]
  rcases direction_cases (b m) with e | e | e | e
  · exact Or.inr (Or.inr ⟨e, h5 e⟩)
  · exact absurd e (h.ne_one m)
  · exact Or.inr (Or.inl ⟨e, h4 e⟩)
  · exact Or.inl ⟨e, h3.symm.trans (h.height m e)⟩

/-- The line comes from the height of the last column. -/
theorem prev (m : ℤ) : b m = 3 ∧ c (u (m + 1)) = v (m + 1) ∨
    b m = 2 ∧ c (u (m + 1)) < v (m + 1) ∨ b m = 0 ∧ v (m + 1) < c (u (m + 1)) := by
  have key : ∀ (d : ℕ) (m : ℤ), b (m - d) = 3 → u (m - d + 1) = u (m + 1) →
      (b m = 2 → v (m - d) < v (m + 1)) ∧ (b m = 0 → v (m + 1) < v (m - d)) := by
    intro d
    induction d with
    | zero =>
      intro m h1 _
      rw [Nat.cast_zero, sub_zero] at h1
      rw [h1]
      exact ⟨fun e => absurd e (by decide), fun e => absurd e (by decide)⟩
    | succ d ih =>
      intro m h1 h2
      have e0 : m - ((d + 1 : ℕ) : ℤ) = m - 1 - d := by push_cast; ring
      rw [e0] at h1 h2 ⊢
      have h5 := h.mono (show m - 1 - d + 1 ≤ m by omega)
      have h6 := h.le_succ m
      have h9 := h.isReducedLine (m - 1)
      have h3 : b (m - 1) = 3 → d = 0 := fun e => by
        by_contra hd
        have e1 := h.isWalk.of_three e
        have e2 := h.mono (show m - 1 - d + 1 ≤ m - 1 by omega)
        rw [sub_add_cancel] at e1
        omega
      obtain ⟨h7, h8⟩ := ih (m - 1) h1 (by rw [sub_add_cancel]; omega)
      rw [sub_add_cancel] at h7 h8 h9
      refine ⟨fun e => ?_, fun e => ?_⟩ <;> rw [e] at h9 <;>
        [have h4 := (h.isWalk.of_two e).2; have h4 := (h.isWalk.of_zero e).2] <;>
        rcases direction_cases (b (m - 1)) with e' | e' | e' | e' <;>
        first
        | (rw [e'] at h9; exact absurd rfl h9)
        | exact absurd e' (h.ne_one _)
        | (have := h3 e'; subst this; have := (h.isWalk.of_three e').2
           rw [sub_add_cancel] at this; rw [Nat.cast_zero, sub_zero]; omega)
        | (have := h7 e'; omega)
        | (have := h8 e'; omega)
  obtain ⟨m', h1, h2⟩ := h.exists_column (u (m + 1))
  have h0 := h.isWalk.of_three h1
  have hm : m' ≤ m := by
    by_contra hm
    have e2 := h.mono (show m + 1 ≤ m' by omega)
    omega
  obtain ⟨d, hd⟩ := Int.le.dest hm
  obtain rfl : m' = m - d := by omega
  have h3 := h.height _ h1
  rw [h2] at h3
  obtain ⟨h4, h5⟩ := key d m h1 (by omega)
  rw [h3]
  rcases direction_cases (b m) with e | e | e | e
  · exact Or.inr (Or.inr ⟨e, h5 e⟩)
  · exact absurd e (h.ne_one m)
  · exact Or.inr (Or.inl ⟨e, h4 e⟩)
  · have h6 := h.height m e
    have h7 := h.isWalk.of_three e
    rw [← h7.1, h3] at h6
    exact Or.inl ⟨e, by rw [h6, h7.2]⟩

/-- The sides of the graph are the sides of the line. -/
theorem isSide : IsSide (-1) (edgeSide c) b u v where
  isWalk := h.isWalk
  step := edgeSide_step c
  eq m f := by
    have h1 := h.prev (m - 1)
    rw [sub_add_cancel] at h1
    have h2 := h.isReducedLine (m - 1)
    rw [sub_add_cancel] at h2
    refine edgeSide_eq ?_ (h.next m) h2 f
    rcases h1 with ⟨e, h1⟩ | ⟨e, h1⟩ | ⟨e, h1⟩ <;> rw [e]
    · exact Or.inl ⟨by decide, h1⟩
    · exact Or.inr (Or.inl ⟨by decide, h1⟩)
    · exact Or.inr (Or.inr ⟨by decide, h1⟩)
  exists_eq {x y f g} hne := by
    obtain ⟨m, hm, rfl⟩ := h.exists_column x
    obtain ⟨m', hm', hx⟩ := h.exists_column (u m + 1 + 1)
    have h1 := h.isWalk.of_three hm
    have hlt : m + 1 ≤ m' := by
      by_contra hlt
      have := h.mono (show m' ≤ m by omega)
      omega
    have h2 := h.height m hm
    have h3 := h.height m' hm'
    rw [hx] at h3
    have hstep : ∀ n, v (n + 1) ≤ v n + 1 ∧ -v (n + 1) ≤ -v n + 1 := fun n => by
      have key : ∀ d : ZMod 4, stepY d ≤ 1 ∧ -stepY d ≤ 1 := by decide
      have := key (b n)
      rw [h.isWalk.y_succ]
      omega
    obtain ⟨n, h4, h5, h6⟩ : ∃ n, m + 1 ≤ n ∧ n ≤ m' ∧ v n = y := by
      rcases mem_of_edgeSide_ne hne with h7 | h7
      · exact exists_eq_of_le (fun n => (hstep n).1) hlt (by omega) (by omega)
      · obtain ⟨n, h8, h9, h10⟩ := exists_eq_of_le (f := fun n => -v n) (k := -y)
          (fun n => (hstep n).2) hlt (by omega) (by omega)
        exact ⟨n, h8, h9, by omega⟩
    have h7 := h.mono h4
    have h8 := h.mono h5
    exact ⟨n, by omega, h6⟩

omit h in
/-- Translated graphs. -/
theorem translate (h : IsGraph c b u v) (s r : ℤ) :
    IsGraph (fun k => c (k + s) + r) b (fun m => u m - s) fun m => v m + r where
  isWalk := ⟨fun n => by rw [h.isWalk.x_succ]; ring, fun n => by rw [h.isWalk.y_succ]; ring⟩
  isReducedLine := h.isReducedLine
  ne_one := h.ne_one
  height m hm := by
    rw [← h.height m hm]
    congr 2
    ring
  exists_column k := by
    obtain ⟨m, h1, h2⟩ := h.exists_column (k + s)
    exact ⟨m, h1, by omega⟩

end IsGraph

/-! ### Columns -/

/-- The step leads from one column of squares to the next. -/
def IsLevel (d : ZMod 4) : Prop :=
  d = 1 ∨ d = 3

section

variable {c : ℤ → ℤ} {a : ℤ → ZMod 4} {x y : ℤ → ℤ}

/-- A line that goes away from the graph on one side stays there until the next column. -/
theorem exists_isLevel_of_away {σ : ℤ} {e : ZMod 4} (he : σ = 1 ∧ e = 2 ∨ σ = -1 ∧ e = 0)
    (ha : IsWalk a x y) (hr : IsReducedLine a) {n : ℤ} (hn : a n = e)
    (hs : edgeSide c (x n) (y n) (a n) = σ) {d : ℕ} (hd : IsLevel (a (n + d))) :
    ∃ k : ℕ, IsLevel (a (n + k)) ∧
      ∀ i : ℕ, i ≤ k → edgeSide c (x (n + i)) (y (n + i)) (a (n + i)) = σ := by
  induction d generalizing n with
  | zero => exact ⟨0, hd, fun i hi => by obtain rfl : i = 0 := by omega
                                         simpa using hs⟩
  | succ d ih =>
    rw [Nat.cast_succ, add_comm (d : ℤ), ← add_assoc] at hd
    have h1 : ∀ f, f ≠ e + 2 → edgeSide c (x (n + 1)) (y (n + 1)) f = σ := fun f hf => by
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨h2, h3⟩ := ha.of_two hn
        rw [hn, edgeSide_two] at hs
        rw [h2, h3]
        rcases direction_cases f with rfl | rfl | rfl | rfl
        · exact absurd rfl hf
        all_goals
          simp only [edgeSide_one, edgeSide_two, edgeSide_three]
          split_ifs at hs ⊢ <;> omega
      · obtain ⟨h2, h3⟩ := ha.of_zero hn
        rw [hn, edgeSide_zero] at hs
        rw [h2, h3]
        rcases direction_cases f with rfl | rfl | rfl | rfl
        on_goal 3 => exact absurd rfl hf
        all_goals
          simp only [edgeSide_one, edgeSide_zero, edgeSide_three]
          split_ifs at hs ⊢ <;> omega
    have h2 := h1 (a (n + 1)) (hn ▸ hr n)
    have h3 : IsLevel (a (n + 1)) ∨ a (n + 1) = e := by
      have key : ∀ e f : ZMod 4, e = 2 ∨ e = 0 → f ≠ e + 2 → (f = 1 ∨ f = 3) ∨ f = e := by decide
      exact key _ _ (he.imp And.right And.right) (hn ▸ hr n)
    rcases h3 with h3 | h3
    · refine ⟨1, by simpa using h3, fun i hi => ?_⟩
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · simpa using hs
      · simpa using h2
    · obtain ⟨k, h4, h5⟩ := ih h3 h2 hd
      refine ⟨k + 1, ?_, fun i hi => ?_⟩
      · rwa [Nat.cast_succ, add_comm (k : ℤ), ← add_assoc]
      · rcases i with - | i
        · simpa using hs
        · rw [Nat.cast_succ, add_comm (i : ℤ), ← add_assoc]
          exact h5 i (by omega)

/-- The side of a step read backwards. -/
theorem edgeSide_backwards (ha : IsWalk a x y) (n : ℤ) :
    edgeSide c (x (1 - n)) (y (1 - n)) (backwards a n) = edgeSide c (x (-n)) (y (-n)) (a (-n)) := by
  rw [backwards, show 1 - n = -n + 1 by ring, ha.x_succ, ha.y_succ, edgeSide_step]

/-- A step on one side of the graph is joined on this side to a step to another column. -/
theorem exists_isLevel {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (ha : IsWalk a x y) (hr : IsReducedLine a)
    (hl : ∀ n, (∃ d : ℕ, IsLevel (a (n + d))) ∧ ∃ d : ℕ, IsLevel (a (n - d))) {n : ℤ}
    (hs : edgeSide c (x n) (y n) (a n) = σ) :
    ∃ n', IsLevel (a n') ∧
      ∀ i, n ≤ i ∧ i ≤ n' ∨ n' ≤ i ∧ i ≤ n → edgeSide c (x i) (y i) (a i) = σ := by
  obtain ⟨e, he⟩ : ∃ e : ZMod 4, σ = 1 ∧ e = 2 ∨ σ = -1 ∧ e = 0 := by
    rcases hσ with rfl | rfl
    · exact ⟨2, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩
  have h1 : IsLevel (a n) ∨ a n = e ∨ a n + 2 = e := by
    have key : ∀ e f : ZMod 4, e = 2 ∨ e = 0 → (f = 1 ∨ f = 3) ∨ f = e ∨ f + 2 = e := by decide
    exact key _ _ (he.imp And.right And.right)
  rcases h1 with h1 | h1 | h1
  · exact ⟨n, h1, fun i hi => by obtain rfl : i = n := by omega
                                 exact hs⟩
  · obtain ⟨d, hd⟩ := (hl n).1
    obtain ⟨k, hk, hk'⟩ := exists_isLevel_of_away he ha hr h1 hs hd
    refine ⟨n + k, hk, fun i hi => ?_⟩
    obtain ⟨j, rfl⟩ := Int.le.dest (show n ≤ i by omega)
    exact hk' j (by omega)
  · obtain ⟨d, hd⟩ := (hl n).2
    have key : ∀ f : ZMod 4, f = 1 ∨ f = 3 ↔ f + 2 = 1 ∨ f + 2 = 3 := by decide
    obtain ⟨k, hk, hk'⟩ := exists_isLevel_of_away (c := c) he ha.backwards hr.backwards
      (n := -n) (d := d) (by rwa [backwards, neg_neg])
      (by rw [edgeSide_backwards ha, neg_neg]; exact hs)
      (by rw [backwards, neg_add, neg_neg]; exact (key _).1 hd)
    rw [backwards, neg_add, neg_neg] at hk
    refine ⟨n - k, (key _).2 hk, fun i hi => ?_⟩
    obtain ⟨j, hj⟩ := Int.le.dest (show i ≤ n by omega)
    obtain rfl : i = n - j := by omega
    have := hk' j (by omega)
    rw [edgeSide_backwards ha, neg_add, neg_neg] at this
    exact this

/-- The side of a step to another column. -/
theorem edgeSide_of_isLevel (ha : IsWalk a x y) {n : ℤ} (h : IsLevel (a n)) :
    edgeSide c (x n) (y n) (a n) =
      if c (max (x n) (x (n + 1))) < y n then 1
      else if y n < c (max (x n) (x (n + 1))) then -1 else 0 := by
  rcases h with h | h
  · rw [(ha.of_one h).1, h, edgeSide_one, max_eq_left (by omega)]
  · rw [(ha.of_three h).1, h, edgeSide_three, max_eq_right (by omega)]

end

/-- **Passages over a graph.**  A line passes over a graph with the sign `σ` exactly when its
heights at two columns differ by more than two from those of the graph at two columns with the same
distance. -/
theorem IsGraph.passes_iff {c : ℤ → ℤ} {b : ℤ → ZMod 4} {u v : ℤ → ℤ} (h : IsGraph c b u v)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {a : ℤ → ZMod 4} {x y : ℤ → ℤ}
    (ha : IsWalk a x y) (hr : IsReducedLine a)
    (hl : ∀ n, (∃ d : ℕ, IsLevel (a (n + d))) ∧ ∃ d : ℕ, IsLevel (a (n - d))) :
    Passes σ a b ↔ ∃ n n', n < n' ∧ IsLevel (a n) ∧ IsLevel (a n') ∧ ∃ s,
      σ * (c (s + (max (x n') (x (n' + 1)) - max (x n) (x (n + 1)))) - c s) + 2 ≤
        σ * (y n' - y n) := by
  constructor
  · intro hp
    obtain ⟨s, r, n, n', hn, h1, h2⟩ : ∃ s r n n', n < n' ∧
        edgeSide (fun k => c (k + s) + r) (x n) (y n) (a n) = -σ ∧
        edgeSide (fun k => c (k + s) + r) (x n') (y n') (a n') = σ := by
      rcases hp with ⟨n, m, T, hp⟩ | ⟨n, m, T, hp⟩
      · refine ⟨u (m + 1) - x (n + 1), y (n + 1) - v (m + 1), n, n + T + 1, by omega, ?_⟩
        obtain ⟨h1, h2⟩ := (h.translate (u (m + 1) - x (n + 1)) (y (n + 1) - v (m + 1))).isSide
          |>.of_isPassage hσ ha hp (by simp) (by simp)
        exact ⟨by rw [h1]; ring, by rw [h2]; ring⟩
      · refine ⟨u (-m) - x (n + 1), y (n + 1) - v (-m), n, n + T + 1, by omega, ?_⟩
        obtain ⟨h1, h2⟩ := (h.translate (u (-m) - x (n + 1)) (y (n + 1) - v (-m))).isSide.backwards
          |>.of_isPassage (by omega) ha hp (by simp) (by simp)
        exact ⟨by rw [h1]; ring, by rw [h2]; ring⟩
    obtain ⟨k, hk, hk'⟩ := exists_isLevel (by omega) ha hr hl h1
    obtain ⟨k', hk2, hk2'⟩ := exists_isLevel hσ ha hr hl h2
    have hlt : k < k' := by
      by_contra hlt
      rcases le_or_gt n' k with h3 | h3
      · have := hk' n' (by omega)
        omega
      · have h4 := hk' k (by omega)
        have := hk2' k (by omega)
        omega
    have h3 := hk' k (by omega)
    have h4 := hk2' k' (by omega)
    rw [edgeSide_of_isLevel ha hk] at h3
    rw [edgeSide_of_isLevel ha hk2] at h4
    refine ⟨k, k', hlt, hk, hk2, max (x k) (x (k + 1)) + s, ?_⟩
    rw [show max (x k) (x (k + 1)) + s + (max (x k') (x (k' + 1)) - max (x k) (x (k + 1))) =
      max (x k') (x (k' + 1)) + s by ring]
    rcases hσ with rfl | rfl <;> split_ifs at h3 h4 <;> omega
  · rintro ⟨n, n', hn, h1, h2, s, h3⟩
    have h4 := h.translate (s - max (x n) (x (n + 1))) (y n + σ - c s)
    refine h4.isSide.passes hσ (Or.inr rfl) (fun x y f => ?_) ha hr h.isReducedLine hn ?_ ?_
    · rcases direction_cases f with rfl | rfl | rfl | rfl <;>
        simp only [edgeSide_zero, edgeSide_one, edgeSide_two, edgeSide_three] <;>
        split_ifs <;> simp
    · rw [edgeSide_of_isLevel ha h1, add_sub_cancel]
      rcases hσ with rfl | rfl <;> split_ifs <;> omega
    · rw [edgeSide_of_isLevel ha h2, show max (x n') (x (n' + 1)) + (s - max (x n) (x (n + 1))) =
        s + (max (x n') (x (n' + 1)) - max (x n) (x (n + 1))) by ring]
      rcases hσ with rfl | rfl <;> split_ifs <;> omega

end FurtherProofs.GraphManifold.Words
