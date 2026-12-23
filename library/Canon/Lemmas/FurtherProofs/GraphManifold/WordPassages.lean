/-
Passages of one line of unit squares over another.
-/
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring

/-!
# Passages of lines

A closed curve in the punctured torus is a cyclic word in the four directions down, left, up and
right, written `0`, `1`, `2` and `3`.  Here such words are read periodically, as lines through the
unit squares of the plane.  Two lines meet essentially where they go the same way for some steps and
come from and go to different sides of each other.

## Main definitions

* `Words.IsPassage`: the first line passes from one side of the second to the other.
* `Words.Passes`: there is a passage with a given sign, the second line being read in any direction.
* `Words.IsSide`: a function on the edges of the squares that tells the sides of a line.

## Main results

* `Words.IsSide.of_isPassage`: a passage leads from one side to the other.
* `Words.IsSide.passes`: a line that comes from one side to the other passes.
-/

namespace FurtherProofs.GraphManifold.Words

/-- The horizontal part of a step. -/
def stepX (d : ZMod 4) : ℤ :=
  if d = 3 then 1 else if d = 1 then -1 else 0

/-- The vertical part of a step. -/
def stepY (d : ZMod 4) : ℤ :=
  if d = 2 then 1 else if d = 0 then -1 else 0

/-- The orientation of three directions. -/
def turn (a b c : ZMod 4) : ℤ :=
  if b = a ∨ c = a ∨ b = c then 0 else if (b - a).val < (c - a).val then 1 else -1

/-- The squares `(x n, y n)` are passed in the directions `a n`. -/
structure IsWalk (a : ℤ → ZMod 4) (x y : ℤ → ℤ) : Prop where
  x_succ (n : ℤ) : x (n + 1) = x n + stepX (a n)
  y_succ (n : ℤ) : y (n + 1) = y n + stepY (a n)

namespace IsWalk

variable {a : ℤ → ZMod 4} {x y : ℤ → ℤ} (h : IsWalk a x y) {n : ℤ}

include h

/-- A step down. -/
theorem of_zero (e : a n = 0) : x (n + 1) = x n ∧ y (n + 1) = y n - 1 := by
  rw [h.x_succ, h.y_succ, e]; exact ⟨add_zero _, rfl⟩

/-- A step to the left. -/
theorem of_one (e : a n = 1) : x (n + 1) = x n - 1 ∧ y (n + 1) = y n := by
  rw [h.x_succ, h.y_succ, e]; exact ⟨rfl, add_zero _⟩

/-- A step up. -/
theorem of_two (e : a n = 2) : x (n + 1) = x n ∧ y (n + 1) = y n + 1 := by
  rw [h.x_succ, h.y_succ, e]; exact ⟨add_zero _, rfl⟩

/-- A step to the right. -/
theorem of_three (e : a n = 3) : x (n + 1) = x n + 1 ∧ y (n + 1) = y n := by
  rw [h.x_succ, h.y_succ, e]; exact ⟨rfl, add_zero _⟩

end IsWalk

/-- No step is taken back at once. -/
def IsReducedLine (a : ℤ → ZMod 4) : Prop :=
  ∀ n, a (n + 1) ≠ a n + 2

/-- The line read backwards. -/
def backwards (a : ℤ → ZMod 4) (n : ℤ) : ZMod 4 :=
  a (-n) + 2

/-- After the steps `n` and `m` the two lines go the same way for `T` steps, and there the first one
passes from one side of the second to the other. -/
structure IsPassage (σ : ℤ) (a b : ℤ → ZMod 4) (n m : ℤ) (T : ℕ) : Prop where
  eq (t : ℕ) (h : t < T) : a (n + 1 + t) = b (m + 1 + t)
  start : turn (a n + 2) (a (n + 1)) (b m + 2) = -σ
  finish : turn (a (n + T) + 2) (a (n + T + 1)) (b (m + T + 1)) = σ

/-- Some passage of the first line over the second has the sign `σ`. -/
def Passes (σ : ℤ) (a b : ℤ → ZMod 4) : Prop :=
  (∃ n m T, IsPassage σ a b n m T) ∨ ∃ n m T, IsPassage (-σ) a (backwards b) n m T

/-- Exchange of the last two directions. -/
theorem turn_swap (a b c : ZMod 4) : turn a c b = -turn a b c := by
  revert a b c; decide

/-- Exchange of the first and the last direction. -/
theorem turn_reverse (a b c : ZMod 4) : turn c b a = -turn a b c := by
  revert a b c; decide

/-- Two ways through a square cross with the same sign, seen from either of them. -/
theorem turn_alternate {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (s d s' d' : ZMod 4) :
    turn s d s' = -σ ∧ turn s d d' = σ ↔ turn s' d' s = σ ∧ turn s' d' d = -σ := by
  rcases hσ with rfl | rfl <;> revert s d s' d' <;> decide

/-- Opposite directions. -/
theorem add_two_add_two (d : ZMod 4) : d + 2 + 2 = d := by
  revert d; decide

/-- A reduced line is reduced backwards. -/
theorem IsReducedLine.backwards {a : ℤ → ZMod 4} (h : IsReducedLine a) :
    IsReducedLine (backwards a) := fun n e => by
  refine h (-n - 1) ?_
  rw [Words.backwards, Words.backwards, add_two_add_two, neg_add'] at e
  rw [sub_add_cancel, e]

/-- The squares of a line read backwards. -/
theorem IsWalk.backwards {a : ℤ → ZMod 4} {x y : ℤ → ℤ} (h : IsWalk a x y) :
    IsWalk (backwards a) (fun n => x (1 - n)) fun n => y (1 - n) where
  x_succ n := by
    have h1 := h.x_succ (-n)
    have key : ∀ d : ZMod 4, stepX (d + 2) = -stepX d := by decide
    rw [show 1 - (n + 1) = -n by ring, Words.backwards, key, show 1 - n = -n + 1 by ring, h1]
    ring
  y_succ n := by
    have h1 := h.y_succ (-n)
    have key : ∀ d : ZMod 4, stepY (d + 2) = -stepY d := by decide
    rw [show 1 - (n + 1) = -n by ring, Words.backwards, key, show 1 - n = -n + 1 by ring, h1]
    ring

/-- `P x y f` is a side of the edge in direction `f` of the square `(x, y)` with respect to the
line `b` through the squares `(u m, v m)`. -/
structure IsSide (κ : ℤ) (P : ℤ → ℤ → ZMod 4 → ℤ) (b : ℤ → ZMod 4) (u v : ℤ → ℤ) : Prop where
  isWalk : IsWalk b u v
  step (x y : ℤ) (f : ZMod 4) : P (x + stepX f) (y + stepY f) (f + 2) = P x y f
  eq (m : ℤ) (f : ZMod 4) : P (u m) (v m) f = κ * turn (b (m - 1) + 2) (b m) f
  exists_eq {x y : ℤ} {f g : ZMod 4} (h : P x y f ≠ P x y g) : ∃ m, u m = x ∧ v m = y

/-- The sides of a line read backwards are exchanged. -/
theorem IsSide.backwards {κ : ℤ} {P : ℤ → ℤ → ZMod 4 → ℤ} {b : ℤ → ZMod 4} {u v : ℤ → ℤ}
    (h : IsSide κ P b u v) :
    IsSide (-κ) P (backwards b) (fun n => u (1 - n)) fun n => v (1 - n) where
  isWalk := h.isWalk.backwards
  step := h.step
  eq m f := by
    have key : ∀ a b f : ZMod 4, turn (a + 2) b f = - turn b (a + 2) f := by decide
    rw [h.eq, show 1 - m - 1 = -m by ring, Words.backwards, Words.backwards, key,
      show -(m - 1) = 1 - m by ring, add_two_add_two]
    ring
  exists_eq h' := by
    obtain ⟨m, hm⟩ := h.exists_eq h'
    exact ⟨1 - m, by simpa using hm⟩

/-- A passage leads from one side to the other. -/
theorem IsSide.of_isPassage {κ σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {P : ℤ → ℤ → ZMod 4 → ℤ}
    {a b : ℤ → ZMod 4} {x y u v : ℤ → ℤ} (h : IsSide κ P b u v) (ha : IsWalk a x y) {n m : ℤ}
    {T : ℕ} (hp : IsPassage σ a b n m T) (hx : x (n + 1) = u (m + 1)) (hy : y (n + 1) = v (m + 1)) :
    P (x n) (y n) (a n) = κ * σ ∧
      P (x (n + T + 1)) (y (n + T + 1)) (a (n + T + 1)) = -(κ * σ) := by
  have hrun : ∀ t : ℕ, t ≤ T → x (n + 1 + t) = u (m + 1 + t) ∧ y (n + 1 + t) = v (m + 1 + t) := by
    intro t ht
    induction t with
    | zero => simpa using ⟨hx, hy⟩
    | succ t ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      have h3 := hp.eq t (by omega)
      rw [Nat.cast_succ, ← add_assoc, ← add_assoc, ha.x_succ, ha.y_succ, h.isWalk.x_succ,
        h.isWalk.y_succ, h1, h2, h3]
      exact ⟨rfl, rfl⟩
  have h1 := hp.start
  have h2 := hp.finish
  constructor
  · rw [← h.step, ← ha.x_succ, ← ha.y_succ, hx, hy, h.eq, add_sub_cancel_right]
    congr 1
    rcases T with - | T
    · simp only [Nat.cast_zero, add_zero] at h2
      exact ((turn_alternate hσ _ _ _ _).1 ⟨h1, h2⟩).1
    · have h3 := hp.eq 0 (Nat.succ_pos T)
      simp only [Nat.cast_zero, add_zero] at h3
      rw [← h3, turn_reverse, h1, neg_neg]
  · have h4 := hrun T le_rfl
    rw [add_right_comm, add_right_comm m] at h4
    rw [h4.1, h4.2, h.eq, add_sub_cancel_right, ← mul_neg]
    congr 1
    rcases T with - | T
    · simp only [Nat.cast_zero, add_zero] at h2 ⊢
      exact ((turn_alternate hσ _ _ _ _).1 ⟨h1, h2⟩).2
    · have h3 := hp.eq T (Nat.lt_succ_self T)
      have e : n + ((T + 1 : ℕ) : ℤ) = n + 1 + T := by push_cast; ring
      have e' : m + ((T + 1 : ℕ) : ℤ) = m + 1 + T := by push_cast; ring
      rw [e, e'] at h2 ⊢
      rw [← h3, turn_swap, h2]

/-- A line that leaves the one side and comes to the other passes, if it goes along with the other
line at first. -/
theorem IsSide.isPassage {κ σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hκ : κ = 1 ∨ κ = -1)
    {P : ℤ → ℤ → ZMod 4 → ℤ}
    {a b : ℤ → ZMod 4} {x y u v : ℤ → ℤ} (h : IsSide κ P b u v) (ha : IsWalk a x y)
    (hr : IsReducedLine a) (hr' : IsReducedLine b) {n m : ℤ} {T : ℕ}
    (h1 : P (x n) (y n) (a n) = κ * σ)
    (h2 : P (x (n + T + 1)) (y (n + T + 1)) (a (n + T + 1)) = -(κ * σ))
    (h0 : ∀ t : ℕ, t < T → P (x (n + 1 + t)) (y (n + 1 + t)) (a (n + 1 + t)) = 0)
    (hx : x (n + 1) = u (m + 1)) (hy : y (n + 1) = v (m + 1))
    (h3 : 0 < T → a (n + 1) = b (m + 1)) : IsPassage σ a b n m T := by
  have hcancel : ∀ {s t : ℤ}, κ * s = κ * t → s = t := fun {s t} e => by
    rcases hκ with rfl | rfl <;> omega
  have hrun : ∀ t : ℕ, t ≤ T → (x (n + 1 + t) = u (m + 1 + t) ∧ y (n + 1 + t) = v (m + 1 + t)) ∧
      (t < T → a (n + 1 + t) = b (m + 1 + t)) := by
    intro t ht
    induction t with
    | zero => simpa using ⟨⟨hx, hy⟩, h3⟩
    | succ t ih =>
      obtain ⟨⟨e1, e2⟩, e3⟩ := ih (by omega)
      have e3 := e3 (by omega)
      have e4 : x (n + 1 + (t + 1 : ℕ)) = u (m + 1 + (t + 1 : ℕ)) ∧
          y (n + 1 + (t + 1 : ℕ)) = v (m + 1 + (t + 1 : ℕ)) := by
        rw [Nat.cast_succ, ← add_assoc, ← add_assoc, ha.x_succ, ha.y_succ, h.isWalk.x_succ,
          h.isWalk.y_succ, e1, e2, e3]
        exact ⟨rfl, rfl⟩
      refine ⟨e4, fun ht' => ?_⟩
      have e5 := h0 (t + 1) ht'
      rw [e4.1, e4.2, h.eq] at e5
      have e6 := hcancel (e5.trans (mul_zero κ).symm)
      have e7 := hr (n + 1 + t)
      have e9 := hr' (m + 1 + t)
      have e8 : m + 1 + ((t + 1 : ℕ) : ℤ) - 1 = m + 1 + t := by push_cast; ring
      rw [e8] at e6
      rw [add_assoc, ← Nat.cast_succ, e3] at e7
      rw [add_assoc, ← Nat.cast_succ] at e9
      have key : ∀ s d f : ZMod 4, turn s d f = 0 → d ≠ s → f ≠ s → f = d := by decide
      exact key _ _ _ e6 e9 e7
  have e1 : turn (b m + 2) (b (m + 1)) (a n + 2) = σ := by
    rw [← h.step, ← ha.x_succ, ← ha.y_succ, hx, hy, h.eq, add_sub_cancel_right] at h1
    exact hcancel h1
  have e2 : turn (b (m + T) + 2) (b (m + T + 1)) (a (n + T + 1)) = -σ := by
    have h4 := (hrun T le_rfl).1
    rw [add_right_comm, add_right_comm m] at h4
    rw [h4.1, h4.2, h.eq, add_sub_cancel_right, ← mul_neg] at h2
    exact hcancel h2
  refine ⟨fun t ht => (hrun t ht.le).2 ht, ?_, ?_⟩
  · rcases T with - | T
    · simp only [Nat.cast_zero, add_zero] at e2
      exact ((turn_alternate hσ _ _ _ _).2 ⟨e1, e2⟩).1
    · rw [h3 (Nat.succ_pos T), turn_reverse, e1]
  · rcases T with - | T
    · simp only [Nat.cast_zero, add_zero] at e2 ⊢
      exact ((turn_alternate hσ _ _ _ _).2 ⟨e1, e2⟩).2
    · have h3 := (hrun T (Nat.le_succ T)).2 (Nat.lt_succ_self T)
      have e : n + ((T + 1 : ℕ) : ℤ) = n + 1 + T := by push_cast; ring
      have e' : m + ((T + 1 : ℕ) : ℤ) = m + 1 + T := by push_cast; ring
      rw [e, e'] at e2 ⊢
      rw [h3, turn_swap, e2, neg_neg]

/-- **A line that comes from one side to the other passes**, and the two lines have the square in
common at which this begins. -/
theorem IsSide.exists_isPassage {κ σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hκ : κ = 1 ∨ κ = -1)
    {P : ℤ → ℤ → ZMod 4 → ℤ} (hP : ∀ x y f, P x y f = 1 ∨ P x y f = -1 ∨ P x y f = 0)
    {a b : ℤ → ZMod 4} {x y u v : ℤ → ℤ} (h : IsSide κ P b u v) (ha : IsWalk a x y)
    (hr : IsReducedLine a) (hr' : IsReducedLine b) {n n' : ℤ} (hn : n < n')
    (h1 : P (x n) (y n) (a n) = κ * σ) (h2 : P (x n') (y n') (a n') = -(κ * σ)) :
    (∃ n m T, IsPassage σ a b n m T ∧ y (n + 1) = v (m + 1)) ∨
      ∃ n m T, IsPassage (-σ) a (Words.backwards b) n m T ∧ y (n + 1) = v (-m) := by
  obtain ⟨d, rfl⟩ := Int.le.dest (Int.add_one_le_of_lt hn)
  induction d using Nat.strong_induction_on generalizing n with
  | _ d ih =>
  by_cases h0 : ∀ t : ℕ, t < d → P (x (n + 1 + t)) (y (n + 1 + t)) (a (n + 1 + t)) = 0
  swap
  · push Not at h0
    obtain ⟨t, ht, h0⟩ := h0
    obtain ⟨e, rfl⟩ : ∃ e, d = t + 1 + e := ⟨d - (t + 1), by omega⟩
    have hκσ : κ * σ = 1 ∨ κ * σ = -1 := by
      rcases hσ with rfl | rfl <;> rcases hκ with rfl | rfl <;> decide
    have h3 : P (x (n + 1 + t)) (y (n + 1 + t)) (a (n + 1 + t)) = κ * σ ∨
        P (x (n + 1 + t)) (y (n + 1 + t)) (a (n + 1 + t)) = -(κ * σ) := by
      have := hP (x (n + 1 + t)) (y (n + 1 + t)) (a (n + 1 + t))
      omega
    rcases h3 with h3 | h3
    · refine ih e (by omega) (n := n + 1 + t) h3 (by omega) ?_
      have e1 : n + 1 + ((t + 1 + e : ℕ) : ℤ) = n + 1 + t + 1 + e := by push_cast; ring
      rwa [e1] at h2
    · exact ih t (by omega) h1 (by omega) h3
  have hne : P (x (n + 1)) (y (n + 1)) (a n + 2) ≠ P (x (n + 1)) (y (n + 1)) (a (n + 1)) := by
    rw [ha.x_succ, ha.y_succ, h.step, h1, ← ha.x_succ, ← ha.y_succ]
    have hκσ : κ * σ ≠ 0 := by
      rcases hσ with rfl | rfl <;> rcases hκ with rfl | rfl <;> decide
    rcases d with - | d
    · simp only [Nat.cast_zero, add_zero] at h2
      rw [h2]
      omega
    · have := h0 0 (Nat.succ_pos d)
      simp only [Nat.cast_zero, add_zero] at this
      rwa [this]
  obtain ⟨m, hm, hm'⟩ := h.exists_eq hne
  obtain ⟨m, rfl⟩ : ∃ m₀, m = m₀ + 1 := ⟨m - 1, by ring⟩
  rw [add_right_comm] at h2
  by_cases hd : 0 < d → a (n + 1) = b (m + 1)
  · exact Or.inl ⟨n, m, d, h.isPassage hσ hκ ha hr hr' h1 h2 h0 hm.symm hm'.symm hd, hm'.symm⟩
  · push Not at hd
    have h3 := h0 0 hd.1
    simp only [Nat.cast_zero, add_zero] at h3
    rw [← hm, ← hm', h.eq, add_sub_cancel_right] at h3
    have h4 : a (n + 1) = b m + 2 := by
      have key : ∀ s d f : ZMod 4, turn s d f = 0 → d ≠ s → f ≠ d → f = s := by decide
      refine key _ _ _ ?_ (hr' m) hd.2
      rcases hκ with rfl | rfl <;> omega
    refine Or.inr ⟨n, -m - 1, d, h.backwards.isPassage (by omega) (by omega) ha hr hr'.backwards
      (by rw [h1]; ring) (by rw [h2]; ring) h0 ?_ ?_ fun _ => ?_, ?_⟩
    · rw [← hm]; congr 1; ring
    · rw [← hm']; congr 1; ring
    · rw [h4, Words.backwards]; congr 2; ring
    · rw [← hm']; congr 1; ring

/-- A line that comes from one side to the other passes. -/
theorem IsSide.passes {κ σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hκ : κ = 1 ∨ κ = -1)
    {P : ℤ → ℤ → ZMod 4 → ℤ} (hP : ∀ x y f, P x y f = 1 ∨ P x y f = -1 ∨ P x y f = 0)
    {a b : ℤ → ZMod 4} {x y u v : ℤ → ℤ} (h : IsSide κ P b u v) (ha : IsWalk a x y)
    (hr : IsReducedLine a) (hr' : IsReducedLine b) {n n' : ℤ} (hn : n < n')
    (h1 : P (x n) (y n) (a n) = κ * σ) (h2 : P (x n') (y n') (a n') = -(κ * σ)) :
    Passes σ a b :=
  (h.exists_isPassage hσ hκ hP ha hr hr' hn h1 h2).imp (fun ⟨n, m, T, h, _⟩ => ⟨n, m, T, h⟩)
    fun ⟨n, m, T, h, _⟩ => ⟨n, m, T, h⟩

end FurtherProofs.GraphManifold.Words
