/-
The exchange of rows and columns in the parameters.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.ParamScale
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Column

/-!
# Exchanging rows and columns

Replacing `q` by `-q⁻¹` exchanges the eigenvalues of adjacent boxes in a row and in a column and
keeps `r` and the loop value, so that a first row is a first column for the new parameters.

* `TubaWenzl.Param.transpose_qz`, `TubaWenzl.Param.transpose_shifted`: the two kinds of quantum
  integers of the new parameters `TubaWenzl.Param.transpose`.
* `TubaWenzl.Param.shifted_one_ne`: a first row with at least three boxes gives `[y + 1] ≠ 0`,
  the hypothesis of the restrictions from the first column.
-/

namespace TubaWenzl

namespace Param

variable {k : Type*} [Field k] (P : Param k)

/-- The powers of `q` in the transposed parameters are those of `-q⁻¹`. -/
theorem transpose_zpow (j : ℤ) :
    (P.transpose.q : k) ^ j = (-1) ^ j * ((P.q : k) ^ j)⁻¹ := by
  rw [transpose_q, neg_eq_neg_one_mul, mul_zpow, inv_zpow]

/-- Transposing multiplies the quantum number of `n` by `-(-1) ^ n`. -/
theorem transpose_qz_natCast (n : ℕ) :
    P.transpose.qz n = -((-1) ^ n * P.qz n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hq := P.q.ne_zero
    rw [Nat.cast_succ, qz_add, P.qz_add n 1, ih, transpose_zpow, qz_one, qz_one,
      zpow_natCast (-1 : k), zpow_neg, zpow_neg, zpow_one, zpow_one, transpose_q, pow_succ]
    have e := P.eta_mul_qz (n : ℤ)
    rw [eta, zpow_neg] at e
    field_simp at e ⊢
    grobner

/-- The quantum integers of the transposed parameters. -/
theorem transpose_qz (j : ℤ) : P.transpose.qz j = -((-1) ^ j * P.qz j) := by
  rcases Int.eq_nat_or_neg j with ⟨n, rfl | rfl⟩
  · rw [transpose_qz_natCast, zpow_natCast]
  · rw [qz_neg, qz_neg, transpose_qz_natCast, zpow_neg, zpow_natCast, ← inv_pow, inv_neg_one]
    ring

/-- The shifted quantum integers of the transposed parameters. -/
theorem transpose_shifted (j : ℤ) : P.transpose.shifted j = (-1) ^ j * P.shifted (-j) := by
  rw [shifted, shifted, transpose_zpow, transpose_qz, qz_neg, transpose_d, transpose_r, zpow_neg]
  ring

/-- A nonzero quantum number stays nonzero after transposing. -/
theorem qz_transpose_ne {j : ℤ} (h : P.qz j ≠ 0) : P.transpose.qz j ≠ 0 := by
  rw [transpose_qz, neg_ne_zero]
  exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) h

/-- **The hypothesis of the restrictions from a first row with three boxes.** -/
theorem shifted_one_ne [CharZero k] {M : ℕ} (R : Column P.transpose M) (hM : 3 ≤ M)
    (h2 : P.qz 2 ≠ 0) : P.shifted 1 ≠ 0 := by
  intro h
  obtain ⟨s, hs, -, hE⟩ := P.exists_sign_of_shifted_eq_zero h
  have h1 : P.transpose.shifted 1 ≠ 0 := by
    rw [transpose_shifted, hE, show -(1 : ℤ) - 1 = -2 by rfl, qz_neg, zpow_one]
    rcases hs with rfl | rfl <;> simpa using h2
  refine (R.ne_zero_below (P.qz_transpose_ne h2) h1 (n := 2) (by omega) (by omega)).2 ?_
  rw [transpose_shifted, show -(1 - ((2 : ℕ) : ℤ)) = 1 by norm_num, h, mul_zero]

end Param

end TubaWenzl
