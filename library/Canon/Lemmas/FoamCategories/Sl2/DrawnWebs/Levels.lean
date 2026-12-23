/-
The heights of a row of bricks that is crossed by labelled strands.
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic.Ring

/-!
# The heights of a row

A row of bricks is crossed by strands at increasing integral positions. The heights of its bricks
change there by the labels of the strands.

* `FoamCat.Sl2.level`: the heights.
* `FoamCat.Sl2.level_ne_iff`: they change exactly at the strands.
-/

namespace FoamCat.Sl2

/-- The heights of the bricks of a row that is crossed by strands with the labels `t` at the
positions `X`: a strand changes the heights on its right by its label. -/
def level : (ℤ → ℤ) → List ℤ → ℤ → ℤ
  | _, [], _ => 0
  | X, c :: t, i => (if X 0 ≤ i then c else 0) + level (fun k => X (k + 1)) t i

variable {X X' : ℤ → ℤ} {t u v : List ℤ} {i : ℤ}

/-- Without strands the heights are zero. -/
@[simp] theorem level_nil : level X [] i = 0 := rfl

/-- The first strand. -/
theorem level_cons {c : ℤ} : level X (c :: t) i =
    (if X 0 ≤ i then c else 0) + level (fun k => X (k + 1)) t i := rfl

/-- Further strands. -/
theorem level_append :
    level X (u ++ v) i = level X u i + level (fun k => X (k + u.length)) v i := by
  induction u generalizing X with
  | nil => simp
  | cons c u ih =>
    rw [List.cons_append, level_cons, level_cons, ih, add_assoc]
    simp [add_assoc]

/-- Only the positions of the strands matter. -/
theorem level_congr (h : ∀ k : ℕ, k < t.length → X k = X' k) : level X t i = level X' t i := by
  induction t generalizing X X' with
  | nil => rfl
  | cons c t ih =>
    rw [level_cons, level_cons, ih (X' := fun k => X' (k + 1)) fun k hk => by
      exact_mod_cast h (k + 1) (by simpa using hk)]
    have := h 0 (by simp)
    rw [Nat.cast_zero] at this
    rw [this]

/-- On the left of all strands the height is zero. -/
theorem level_of_lt (hX : StrictMono X) (h : i < X 0) : level X t i = 0 := by
  induction t generalizing X with
  | nil => rfl
  | cons c t ih =>
    rw [level_cons, if_neg h.not_ge, ih (X := fun k => X (k + 1)) (fun _ _ h => hX (by omega))
      (h.trans (hX (by omega))), add_zero]

/-- The height changes at the strands. -/
theorem level_ne_iff (hX : StrictMono X) (ht : ∀ c ∈ t, c ≠ 0) :
    level X t (i - 1) ≠ level X t i ↔ ∃ k : ℕ, k < t.length ∧ i = X k := by
  induction t generalizing X with
  | nil => simp
  | cons c t ih =>
    have hX' : StrictMono fun k => X (k + 1) := fun _ _ h => hX (by omega)
    rw [level_cons, level_cons]
    rcases eq_or_ne i (X 0) with rfl | h
    · have h₁ : X 0 < X (0 + 1) := hX (by omega)
      rw [level_of_lt hX' h₁, level_of_lt hX' (show X 0 - 1 < X (0 + 1) by omega),
        if_neg (by omega), if_pos le_rfl]
      exact iff_of_true (by simpa using (ht c (by simp)).symm) ⟨0, by simp⟩
    · have e : X 0 ≤ i - 1 ↔ X 0 ≤ i := by omega
      rw [if_congr e rfl rfl, Ne, add_right_inj, ← Ne, ih hX' fun c hc => ht c (by simp [hc])]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨k + 1, by simpa using hk, by push_cast; rfl⟩
      · rintro ⟨k, hk, rfl⟩
        obtain - | k := k
        · simp at h
        · exact ⟨k, by simpa using hk, by push_cast; rfl⟩

/-- At a strand the height changes by its label. -/
theorem level_sub (hX : StrictMono X) {k : ℕ} {c : ℤ} (hc : t[k]? = some c) :
    level X t (X k) - level X t (X k - 1) = c := by
  induction t generalizing X k with
  | nil => simp at hc
  | cons c' t ih =>
    have hX' : StrictMono fun k => X (k + 1) := fun _ _ h => hX (by omega)
    rw [level_cons, level_cons]
    obtain - | k := k
    · obtain rfl : c' = c := by simpa using hc
      have h₁ : X 0 < X (0 + 1) := hX (by omega)
      rw [Nat.cast_zero, level_of_lt hX' h₁,
        level_of_lt hX' (show X 0 - 1 < X (0 + 1) by omega), if_pos le_rfl, if_neg (by omega)]
      ring
    · have h₁ : X 0 < X (k + 1 : ℕ) := hX (by omega)
      rw [if_pos h₁.le, if_pos (by omega), add_sub_add_left_eq_sub]
      exact_mod_cast ih hX' (by simpa using hc)

/-- The height changes by the labels of the strands. -/
theorem natAbs_level_sub_le (hX : StrictMono X) {n : ℕ} (ht : ∀ c ∈ t, c.natAbs ≤ n) (i : ℤ) :
    (level X t i - level X t (i - 1)).natAbs ≤ n := by
  induction t generalizing X with
  | nil => simp
  | cons c t ih =>
    have hX' : StrictMono fun k => X (k + 1) := fun _ _ h => hX (by omega)
    rw [level_cons, level_cons]
    rcases eq_or_ne i (X 0) with rfl | h
    · have h₁ : X 0 < X (0 + 1) := hX (by omega)
      rw [level_of_lt hX' h₁, level_of_lt hX' (show X 0 - 1 < X (0 + 1) by omega), if_pos le_rfl,
        if_neg (by omega)]
      simpa using ht c (by simp)
    · rw [if_congr (show X 0 ≤ i - 1 ↔ X 0 ≤ i by omega) rfl rfl, add_sub_add_left_eq_sub]
      exact ih hX' fun c hc => ht c (by simp [hc])

end FoamCat.Sl2
