/-
Times of a triangle of surgeries with the same point of the circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Neck

/-!
# The clock of a triangle of surgeries

The times of the closed four-manifold of a triangle of surgeries are points of a circle of length
three.

## Main results

* `FurtherProofs.InstantonKnot.Circuit.clock_eq_clock_iff`: real times with the same point of the
  circle.
-/

namespace FurtherProofs.InstantonKnot.Circuit

theorem clock_eq_clock_iff {u v : ℝ} : clock u = clock v ↔ ∃ n : ℤ, u = v + n * 3 := by
  rw [clock, clock, Circle.exp_eq_exp]
  refine exists_congr fun n => ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : (u - (v + n * 3)) * Real.pi = 0 := by linear_combination 3 / 2 * h
    linarith [(mul_eq_zero.1 h1).resolve_right Real.pi_ne_zero]
  · rw [h]
    ring

theorem eq_of_clock_eq {u v : ℝ} (h : clock u = clock v) (huv : |u - v| < 3) : u = v := by
  obtain ⟨n, rfl⟩ := clock_eq_clock_iff.1 h
  rw [add_sub_cancel_left, abs_mul, Nat.abs_ofNat, mul_lt_iff_lt_one_left three_pos,
    ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at huv
  rw [huv, Int.cast_zero, zero_mul, add_zero]

end FurtherProofs.InstantonKnot.Circuit
