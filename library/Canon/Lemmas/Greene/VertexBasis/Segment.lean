/-
Indicator vectors of segments of indices.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.SplitIfs

/-!
# Segments

The vectors of the standard and vertex bases of a changemaker lattice are small combinations of
indicator vectors of segments `[a, b)` of indices; their pairings are lengths of overlaps.

## Main definitions

* `Greene.seg a b`: the indicator of `[a, b)`; `Greene.unit c` is `seg c (c + 1)`.

## Main statements

* `Greene.seg_dotProduct_seg`: the pairing of two segments.
* `Greene.dotProduct_unit`: pairing with `unit c` reads off the entry at `c`.
-/

namespace Greene

open Finset Matrix

variable {n : ℕ}

/-- The indicator vector of the indices in `[a, b)`. -/
def seg (a b : ℕ) : Fin (n + 1) → ℤ := fun i => if a ≤ (i : ℕ) ∧ (i : ℕ) < b then 1 else 0

/-- The unit vector of the index `c`. -/
def unit (c : ℕ) : Fin (n + 1) → ℤ := fun i => if (i : ℕ) = c then 1 else 0

/-- A segment as a value at an index. -/
theorem seg_apply (a b : ℕ) (i : Fin (n + 1)) :
    seg a b i = if a ≤ (i : ℕ) ∧ (i : ℕ) < b then 1 else 0 := rfl

/-- A unit vector as a value at an index. -/
theorem unit_apply (c : ℕ) (i : Fin (n + 1)) : unit c i = if (i : ℕ) = c then 1 else 0 := rfl

/-- Pairing with a unit vector reads off an entry. -/
theorem dotProduct_unit (x : Fin (n + 1) → ℤ) {c : ℕ} (hc : c ≤ n) :
    x ⬝ᵥ unit c = x ⟨c, Nat.lt_succ_of_le hc⟩ := by
  simp only [dotProduct, unit]
  rw [sum_eq_single ⟨c, Nat.lt_succ_of_le hc⟩]
  · simp
  · intro i _ hi
    rw [if_neg fun e => hi (Fin.ext e), mul_zero]
  · simp

/-- The pairing of a segment with a unit vector. -/
theorem seg_dotProduct_unit (a b : ℕ) {c : ℕ} (hc : c ≤ n) :
    (seg a b : Fin (n + 1) → ℤ) ⬝ᵥ unit c = if a ≤ c ∧ c < b then 1 else 0 := by
  rw [dotProduct_unit _ hc, seg_apply]

/-- The pairing of a unit vector with a segment. -/
theorem unit_dotProduct_seg {c : ℕ} (hc : c ≤ n) (a b : ℕ) :
    (unit c : Fin (n + 1) → ℤ) ⬝ᵥ seg a b = if a ≤ c ∧ c < b then 1 else 0 := by
  rw [dotProduct_comm, seg_dotProduct_unit a b hc]

/-- The pairing of two unit vectors. -/
theorem unit_dotProduct_unit (c : ℕ) {d : ℕ} (hd : d ≤ n) :
    (unit c : Fin (n + 1) → ℤ) ⬝ᵥ unit d = if d = c then 1 else 0 := by
  rw [dotProduct_unit _ hd, unit_apply]

/-- The pairing of two segments. -/
theorem seg_dotProduct_seg {a b c d : ℕ} (hb : b ≤ n + 1) :
    (seg a b : Fin (n + 1) → ℤ) ⬝ᵥ seg c d = ((min b d - max a c : ℕ) : ℤ) := by
  have h : ∀ i : Fin (n + 1), seg a b i * seg c d i =
      if max a c ≤ (i : ℕ) ∧ (i : ℕ) < min b d then 1 else 0 := fun i => by
    simp only [seg_apply, max_le_iff, lt_min_iff]
    split_ifs with h1 h2 h3 <;> simp_all
  simp only [dotProduct, h]
  rw [Fin.sum_univ_eq_sum_range fun i => if max a c ≤ i ∧ i < min b d then (1 : ℤ) else 0,
    sum_ite, sum_const_zero, add_zero, sum_const, nsmul_one]
  have : (range (n + 1)).filter (fun i => max a c ≤ i ∧ i < min b d) =
      Ico (max a c) (min b d) := by
    ext i
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [this, Nat.card_Ico]

/-- A segment grows by a unit vector. -/
theorem seg_succ {a b : ℕ} (hab : a ≤ b) :
    (seg a (b + 1) : Fin (n + 1) → ℤ) = seg a b + unit b := by
  funext i
  simp only [Pi.add_apply, seg_apply, unit_apply]
  split_ifs <;> omega

/-- A segment of length one is a unit vector. -/
theorem seg_self_succ (a : ℕ) : (seg a (a + 1) : Fin (n + 1) → ℤ) = unit a := by
  funext i
  simp only [seg_apply, unit_apply]
  split_ifs <;> omega

end Greene
