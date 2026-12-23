/-
Farey neighbours below three numbers.
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Farey neighbours below three numbers

Three numbers in the unit interval lie above one of the triples that belong to two neighbours in a
Farey sequence if no fraction of small denominator separates the first of them from one minus the
second.  This follows from an inequality on the integral parts of all their multiples.

## Main results

* `FurtherProofs.GraphManifold.exists_farey_neighbours`: neighbours on both sides of a number.
* `FurtherProofs.GraphManifold.exists_farey_corner_of_forall_le`,
  `FurtherProofs.GraphManifold.exists_farey_corner`: neighbours below three numbers.
-/

namespace FurtherProofs.GraphManifold

/-- Each number of the unit interval lies between two Farey neighbours of order `N`. -/
theorem exists_farey_neighbours {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) {N : ℕ} (hN : 1 ≤ N) :
    ∃ x m x' m' : ℕ, 0 < m ∧ m ≤ N ∧ 0 < m' ∧ m' ≤ N ∧ N < m + m' ∧ x' * m = x * m' + 1 ∧
      x ≤ m * a ∧ m' * a < x' := by
  induction N, hN using Nat.le_induction with
  | base => exact ⟨0, 1, 1, 1, by simp [h0, h1]⟩
  | succ N hN ih =>
    obtain ⟨x, m, x', m', hm, hmN, hm', hmN', hs, he, hx, hx'⟩ := ih
    rcases (Nat.succ_le_of_lt hs).lt_or_eq with h | h
    · exact ⟨x, m, x', m', hm, by omega, hm', by omega, h, he, hx, hx'⟩
    · rcases le_or_gt (x + x' : ℝ) ((m + m') * a) with h2 | h2
      · exact ⟨x + x', m + m', x', m', by omega, by omega, hm', by omega, by omega, by linarith,
          by push_cast; exact h2, hx'⟩
      · exact ⟨x, m, x + x', m + m', hm, by omega, by omega, by omega, by omega, by linarith, hx,
          by push_cast; exact h2⟩

/-- **Three numbers above a corner.**  Let `c` be the smallest of three numbers in the unit interval
and let `1 - b ≤ y / n` for all fractions with `a < y / n` and `c < 1 / n`.  Then there are Farey
neighbours `x / m` and `x' / m'` in the open unit interval with `x / m ≤ a`, `1 - x' / m' ≤ b` and
`1 / (m + m') ≤ c`. -/
theorem exists_farey_corner_of_forall_le {a b c : ℝ} (hc : 0 < c) (hca : c ≤ a) (hcb : c ≤ b)
    (ha : a < 1) (h : ∀ n y : ℕ, n * c < 1 → n * a < y → (n - y : ℝ) ≤ n * b) :
    ∃ x m x' m' : ℕ, 0 < x ∧ x' < m' ∧ x' * m = x * m' + 1 ∧ x ≤ m * a ∧ m' - x' ≤ m' * b ∧
      1 ≤ (m + m') * c := by
  obtain ⟨N, hN, hN'⟩ : ∃ N : ℕ, N * c < 1 ∧ 1 ≤ (N + 1) * c := by
    have h0 := Nat.ceil_pos.2 (one_div_pos.2 hc)
    refine ⟨⌈1 / c⌉₊ - 1, ?_, ?_⟩
    · exact (lt_div_iff₀ hc).1 (Nat.lt_ceil.1 (Nat.sub_lt h0 one_pos))
    · rw [Nat.cast_sub h0, Nat.cast_one, sub_add_cancel]
      exact (div_le_iff₀ hc).1 (Nat.le_ceil _)
  rcases lt_or_ge N 2 with hN2 | hN2
  · have hN2 : (N : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hN2
    have h1 : 1 ≤ 2 * c := hN'.trans (by gcongr; linarith)
    exact ⟨1, 2, 2, 3, by norm_num, by norm_num, by norm_num, by push_cast; linarith,
      by push_cast; linarith, by push_cast; linarith⟩
  obtain ⟨x, m, x', m', hm, hmN, hm', hmN', hs, he, hx, hx'⟩ :=
    exists_farey_neighbours (hc.le.trans hca) ha (one_le_two.trans hN2)
  have hb := h m' x' ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 hmN') hc.le).trans_lt hN) hx'
  have hs' : (N + 1 : ℝ) ≤ m + m' := by exact_mod_cast hs
  have hmc : 1 ≤ (m + m') * c := hN'.trans (by gcongr)
  have hxm : x < m := by
    have h1 : (x : ℝ) < m := hx.trans_lt (mul_lt_of_lt_one_right (Nat.cast_pos.2 hm) ha)
    exact_mod_cast h1
  rcases x.eq_zero_or_pos with rfl | hx0
  · -- `a` is smaller than `1 / N`
    obtain ⟨rfl, rfl⟩ : x' = 1 ∧ m = 1 := mul_eq_one.1 (by simpa using he)
    obtain rfl : m' = N := by omega
    refine ⟨1, m' + 1, 1, m', one_pos, hN2, by ring, ?_, hb, ?_⟩
    · push_cast
      exact hN'.trans (by gcongr)
    · push_cast
      nlinarith
  rcases (show x' ≤ m' by nlinarith).lt_or_eq with h1 | rfl
  · exact ⟨x, m, x', m', hx0, h1, he, hx, hb, hmc⟩
  · -- `a` is at least `1 - 1 / N`
    obtain ⟨rfl, h2⟩ : x' = 1 ∧ m - x = 1 := mul_eq_one.1 (by
      rw [Nat.mul_sub, he, mul_comm x', Nat.add_sub_cancel_left])
    obtain rfl : m = N := by omega
    obtain rfl : m = x + 1 := by omega
    refine ⟨x, x + 1, x + 1, x + 2, hx0, by omega, by ring, hx, ?_, ?_⟩
    · push_cast at hN' ⊢
      nlinarith
    · push_cast at hN' ⊢
      nlinarith

/-- Three numbers lie above a corner if the integral parts of `n a`, `n b`, `n c` have a sum of at
least `n - 1` for all `n`. -/
theorem exists_farey_corner {a b c : ℝ} (hc : 0 < c) (hca : c ≤ a) (hcb : c ≤ b) (ha : a < 1)
    (h : ∀ n : ℕ, 0 < n → (n : ℤ) - 1 ≤ ⌊n * a⌋ + ⌊n * b⌋ + ⌊n * c⌋) :
    ∃ x m x' m' : ℕ, 0 < x ∧ x' < m' ∧ x' * m = x * m' + 1 ∧ x ≤ m * a ∧ m' - x' ≤ m' * b ∧
      1 ≤ (m + m') * c :=
  exists_farey_corner_of_forall_le hc hca hcb ha fun n y hnc hy => by
    by_contra! hb
    have h1 : ⌊n * a⌋ < y := Int.floor_lt.2 (by exact_mod_cast hy)
    have h2 : ⌊n * b⌋ < n - y := Int.floor_lt.2 (by exact_mod_cast hb)
    have h3 : ⌊n * c⌋ < 1 := Int.floor_lt.2 (by exact_mod_cast hnc)
    rcases n.eq_zero_or_pos with rfl | hn
    · simp at h1 h2
      omega
    · have := h n hn
      omega

end FurtherProofs.GraphManifold
