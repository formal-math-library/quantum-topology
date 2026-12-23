import Canon.Lemmas.KnotResurgence.TetrahedronIndex
import Canon.Published2.QPochhammerInv

/-!
# The reciprocal q-Pochhammer symbol and its inverse property

Where `(x)_n = (1 - x) ⋯ (1 - x ^ n)` has an inverse, `Published2.qPochhammerInv` is this inverse.
This is so for the positive powers of the variable in the integer Laurent series.
-/

noncomputable section

open HahnSeries

namespace Published2

variable {R : Type*} [CommRing R] {x : R}

/-- The value at a negative integer is zero. -/
theorem qPochhammerInv_of_neg (x : R) {n : ℤ} (hn : n < 0) : qPochhammerInv x n = 0 := by
  obtain ⟨k, rfl⟩ := Int.eq_negSucc_of_lt_zero hn
  rfl

/-- An inverse of `(x)_n` is the value at `n`. -/
theorem qPochhammerInv_eq_of_mul_eq_one {n : ℕ} {y : R} (h : qPochhammerSelf x n * y = 1) :
    qPochhammerInv x n = y := by
  have hu : IsUnit (qPochhammerSelf x n) := IsUnit.of_mul_eq_one y h
  have h1 := Ring.inverse_mul_cancel_left _ y hu
  rw [h, mul_one] at h1
  exact h1

/-- At `q = t ^ 2` the value is the factor in the terms of the tetrahedron index. -/
theorem qPochhammerInv_single_two (n : ℕ) :
    qPochhammerInv (single 2 1 : LaurentSeries ℤ) n =
      (ThreeDIndex.invPochhammer n : PowerSeries ℤ) := by
  refine qPochhammerInv_eq_of_mul_eq_one ?_
  have h := congrArg (ofPowerSeries ℤ ℤ) (ThreeDIndex.invPochhammer_mul n)
  rw [map_mul, map_one, mul_comm] at h
  rw [← h]
  simp [qPochhammerSelf, map_prod]

end Published2

end
