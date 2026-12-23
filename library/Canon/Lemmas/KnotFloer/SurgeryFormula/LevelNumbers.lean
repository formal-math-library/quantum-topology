/-
The numbers of one level of the surgery formula.
-/
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The numbers of one level

The comparison of one level of the surgery with a mapping cone chooses, in this order: the smaller
level `n'`, a bound `L` of the labels seen below it, the level `N` at which these are exact, the
bound `B` of the second map at `N`, the wide bounds `lo`, `hi` of the labels of its entries below
`N`, the lowest block `aw` of the window with room for the seen classes below `lo`, the left side
`a` of the twisted diagram and its size `m`, a multiple of `|n|`, in which all of these leave room
for each other.  The bound of the second map is any function of the level.

## Main definitions

* `KnotFloer.SurgeryFormula.LevelNumbers`: the numbers and what is asked of them.

## Main results

* `KnotFloer.SurgeryFormula.exists_levelNumbers`: such numbers exist above every level.
-/

noncomputable section

namespace KnotFloer.SurgeryFormula

/-- *The numbers of one level* above `N₁`, for the surgery `n / q`, the shift `κ` of the Alexander
grading, its bound `Cb`, the bound `Kj` of the degrees of the small triangles, a further bound `W`
and the bounds `B` of the second map. -/
structure LevelNumbers (q : ℕ) (n κ Cb Kj W : ℤ) (B : ℕ → ℤ) (N₁ : ℕ) where
  /-- The smaller level. -/
  n' : ℕ
  /-- The level. -/
  N : ℕ
  /-- The left side of the twisted diagram. -/
  a : ℕ
  /-- The size of the twisted diagram. -/
  m : ℕ
  /-- The names of one residue. -/
  k : ℕ
  /-- The lowest block of the window. -/
  aw : ℤ
  /-- The lower bound of the target. -/
  lo : ℤ
  /-- The upper bound of the target. -/
  hi : ℤ
  /-- The lower bound of the labels seen. -/
  lo₀ : ℤ
  /-- The upper bound of the labels seen. -/
  hi₀ : ℤ
  /-- The turns of the window. -/
  K₀ : ℤ
  le_level : N₁ ≤ n'
  level_pos : 0 < n'
  level_le : n' ≤ N
  bound_le_level : W ≤ N
  size_pos : 0 < m
  dvd_size : n.natAbs ∣ m
  size_eq : q * m = n.natAbs * k
  level_le_left : N ≤ a
  left_add_le : N + a + 1 ≤ m
  left : B N < a + 1
  right : B N + 2 * |n| < m - a - 1
  left' : B n' < a + 1
  right' : B n' + 2 * |n| < m - a - 1
  window : (n.natAbs : ℤ) * aw - q * κ ≤ -(q * (1 + B N + Cb))
  window_top : q * (m + B N + 2 * |n| + Cb) ≤
    (n.natAbs : ℤ) * aw - q * κ + 2 * (n + q * m)
  window' : (n.natAbs : ℤ) * aw - q * κ ≤ -(q * (1 + B n' + Cb))
  window_top' : q * (m + B n' + 2 * |n| + Cb) ≤
    (n.natAbs : ℤ) * aw - q * κ + 2 * (n + q * m)
  turns_low : (n.natAbs : ℤ) * aw - q * κ - K₀ * (n + q * m) ≤ -(q * (B N + 1 + Cb))
  turns_high : q * (B N + |n| * (B N + 2) + (m - a - 1) * (B N + 1) + Cb + a + 1) ≤
    (n.natAbs : ℤ) * aw - q * κ + K₀ * (n + q * m)
  turns_high₀ : q * (B N + |n| * (B N + 2) + (m - 1) * (B N + 1) + Cb + 1) ≤
    (n.natAbs : ℤ) * aw - q * κ + K₀ * (n + q * m)
  turns_lt : |n| * (K₀ + 1) < q * m
  lo_mem : aw + 1 ≤ lo
  lo_lt_hi : lo + 1 ≤ hi
  hi_mem : hi + 1 ≤ aw + k
  hi_lt : hi + 1 ≤ lo + k
  lo_le : lo ≤ lo₀
  le_hi : hi₀ ≤ hi
  seen_low : (n.natAbs : ℤ) * lo₀ - q * κ ≤ -(q * (1 + B n' + Cb + |κ|))
  degree_low : (n.natAbs : ℤ) * lo₀ - q * κ ≤ -Kj
  exact_low : q * (Cb - N + 1) ≤ (n.natAbs : ℤ) * lo₀ - q * κ
  seen_high : q * (B n' + 3 * |n| + Cb + |κ| + 1) ≤ (n.natAbs : ℤ) * hi₀ - q * κ
  degree_high : Kj < (n.natAbs : ℤ) * hi₀ - q * κ
  exact_high : (n.natAbs : ℤ) * hi₀ - q * κ ≤ q * (N - Cb)
  low_room : q * (W + 2) + 2 * |n| ≤ (n.natAbs : ℤ) * lo - (n.natAbs : ℤ) * aw
  wide_low : (n.natAbs : ℤ) * lo - q * κ ≤ -(q * (1 + B N + Cb))
  wide_high : q * (B N + 3 * |n| + Cb + 1) + W ≤ (n.natAbs : ℤ) * hi - q * κ
  seam_low : q * W + |n| < q * a + ((n.natAbs : ℤ) * aw - q * κ)
  seam_high : q * a + ((n.natAbs : ℤ) * hi - q * κ) + q * W + |n| < q * m

/-- **The numbers of one level exist** above every level. -/
theorem exists_levelNumbers {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) (κ : ℤ) {Cb Kj W : ℤ}
    (hCb : 0 ≤ Cb) (hKj : 0 ≤ Kj) (hW : 0 ≤ W) {B : ℕ → ℤ} (hB : ∀ N, 0 ≤ B N) (N₁ : ℕ) :
    Nonempty (LevelNumbers q n κ Cb Kj W B N₁) := by
  have hq₁ : (1 : ℤ) ≤ q := by exact_mod_cast hq
  have hP : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
  set n' := max N₁ 1
  have hn' : (0 : ℤ) < n' := Nat.cast_pos.2 (lt_max_of_lt_right one_pos)
  have hB' := hB n'
  -- the labels seen below `n'`, and the level
  obtain ⟨L, hL⟩ : ∃ L : ℕ,
      (L : ℤ) = q * (1 + B n' + 3 * |n| + Cb + |κ|) + Kj + q * |κ| + W + 1 :=
    ⟨_, Int.toNat_of_nonneg (by positivity)⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℤ) = n' + Cb + |n| * L + q * |κ| + W + 1 :=
    ⟨_, Int.toNat_of_nonneg (by positivity)⟩
  have hBN := hB N
  -- the wide bounds, the left side and the size
  obtain ⟨hi, hhi⟩ : ∃ hi : ℕ, (hi : ℤ) = L + q * (B N + 3 * |n| + Cb + 1) + W + q * |κ| :=
    ⟨_, Int.toNat_of_nonneg (by positivity)⟩
  obtain ⟨R, hR⟩ : ∃ R : ℕ, (R : ℤ) = q * (W + 2) + 2 * |n| + 1 :=
    ⟨_, Int.toNat_of_nonneg (by positivity)⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ,
      (a : ℤ) = N + B N + B n' + q * W + |n| + |n| * (hi + R) + q * |κ| + 1 :=
    ⟨_, Int.toNat_of_nonneg (by positivity)⟩
  obtain ⟨z, hz⟩ : ∃ z : ℕ, (z : ℤ) =
      q * (B N + B n' + 3 * |n| + |n| * (B N + 2) + Cb + W + a + 2) + 2 * (|n| * (hi + R)) +
        2 * (q * |κ|) + |n| * (2 * B N + 8) + 2 * hi + R + N + a + B N + B n' + 3 :=
    ⟨_, Int.toNat_of_nonneg (by positivity)⟩
  have hκ₁ : (q : ℤ) * κ ≤ q * |κ| := mul_le_mul_of_nonneg_left (le_abs_self κ) (by positivity)
  have hκ₂ : -(q * |κ|) ≤ (q : ℤ) * κ := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_abs_le κ) (by positivity)
  have hPL : (L : ℤ) ≤ |n| * L := le_mul_of_one_le_left (by positivity) hP
  have hPh' : (hi : ℤ) ≤ |n| * hi := le_mul_of_one_le_left (by positivity) hP
  have hqa : (a : ℤ) ≤ q * a := le_mul_of_one_le_left (by positivity) hq₁
  have hqz : (z : ℤ) ≤ q * z := le_mul_of_one_le_left (by positivity) hq₁
  have hPz : (z : ℤ) ≤ |n| * z := le_mul_of_one_le_left (by positivity) hP
  have hqm : (z : ℤ) ≤ q * (|n| * z) :=
    hPz.trans (le_mul_of_one_le_left (by positivity) hq₁)
  have hPR : (R : ℤ) ≤ |n| * R := le_mul_of_one_le_left (by positivity) hP
  have hqW : (0 : ℤ) ≤ q * W := by positivity
  have hqC : (0 : ℤ) ≤ q * Cb := by positivity
  have hqB : (0 : ℤ) ≤ q * B N := by positivity
  have hqB' : (0 : ℤ) ≤ q * B n' := by positivity
  have hqn : (0 : ℤ) ≤ q * |n| := by positivity
  have hqnB : (0 : ℤ) ≤ q * (|n| * B N) := by positivity
  have hnB : (0 : ℤ) ≤ |n| * B N := by positivity
  have hNC' : (N : ℤ) - Cb - 1 ≤ q * (N - Cb - 1) :=
    le_mul_of_one_le_left (by linarith [Int.natCast_nonneg n', abs_nonneg n]) hq₁
  have hneg : -|n| ≤ n := neg_abs_le n
  have hKM : (0 : ℤ) ≤ 2 * (B N + 3) * (n + q * (|n| * z)) :=
    mul_nonneg (by positivity) (by linarith)
  have hz₀ : 0 < z := Nat.cast_pos.1 (show (0 : ℤ) < z by linarith)
  have h₁ : 0 ≤ (q : ℤ) * a * B N := by positivity
  have h₃ : -(|n| * (2 * B N + 6)) ≤ n * (2 * B N + 6) := by
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right (neg_abs_le n) (by positivity)
  refine ⟨{
    n' := n', N := N, a := a, m := n.natAbs * z, k := q * z, aw := -hi - R, lo := -hi, hi := hi
    lo₀ := -L, hi₀ := L, K₀ := 2 * (B N + 3)
    le_level := le_max_left _ _
    level_pos := Nat.cast_pos.1 hn'
    size_pos := Nat.mul_pos (Int.natAbs_pos.2 hn) hz₀
    dvd_size := dvd_mul_right _ _
    size_eq := Nat.mul_left_comm _ _ _
    lo_mem := by linarith
    level_le := Int.ofNat_le.1 (by linarith)
    level_le_left := Int.ofNat_le.1 (by linarith)
    left_add_le := Int.ofNat_le.1 (by push_cast; linarith)
    turns_high := ?_
    turns_high₀ := ?_
    bound_le_level := by linarith
    left := by linarith
    left' := by linarith
    right := by push_cast [Int.natCast_natAbs]; linarith
    right' := by push_cast [Int.natCast_natAbs]; linarith
    window := by push_cast [Int.natCast_natAbs]; linarith
    window_top := by push_cast [Int.natCast_natAbs]; linarith
    window' := by push_cast [Int.natCast_natAbs]; linarith
    window_top' := by push_cast [Int.natCast_natAbs]; linarith
    turns_low := by push_cast [Int.natCast_natAbs]; linarith
    turns_lt := by push_cast [Int.natCast_natAbs]; linarith
    lo_lt_hi := by linarith
    hi_mem := by push_cast [Int.natCast_natAbs]; linarith
    hi_lt := by push_cast [Int.natCast_natAbs]; linarith
    lo_le := by linarith
    le_hi := by linarith
    seen_low := by push_cast [Int.natCast_natAbs]; linarith
    degree_low := by push_cast [Int.natCast_natAbs]; linarith
    exact_low := by push_cast [Int.natCast_natAbs]; linarith
    seen_high := by push_cast [Int.natCast_natAbs]; linarith
    degree_high := by push_cast [Int.natCast_natAbs]; linarith
    exact_high := by push_cast [Int.natCast_natAbs]; linarith
    low_room := by push_cast [Int.natCast_natAbs]; linarith
    wide_low := by push_cast [Int.natCast_natAbs]; linarith
    wide_high := by push_cast [Int.natCast_natAbs]; linarith
    seam_low := by push_cast [Int.natCast_natAbs]; linarith
    seam_high := by push_cast [Int.natCast_natAbs]; linarith }⟩
  all_goals push_cast [Int.natCast_natAbs]
  all_goals linarith

end KnotFloer.SurgeryFormula

end
