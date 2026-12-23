/-
The entries of the modular S-matrix of U(N) with the vacuum.
-/
import Canon.ChernSimons.UnitaryMatrixModel
import Canon.ChernSimons.UnitaryPlumbing
import Canon.Lemmas.ChernSimons.SinhVandermonde

/-!
# The quantum dimensions of U(N)

By the Weyl denominator formula the entry of the `S`-matrix with the vacuum is a product of sines.

## Main results

* `FurtherTheory.UnitaryPlumbing.vacuum_entry_eq_prod`: the entry `S_{ρa}`.
* `FurtherTheory.UnitaryPlumbing.vacuum_eq_unitaryVacuumEntry`: the entry `S_{ρρ}` is `S₀₀`.
-/

noncomputable section

open Finset
open scoped Real

open ChernSimons

namespace FurtherTheory.UnitaryPlumbing

variable {N k : ℕ}

/-- The number of pairs `i < j`. -/
theorem sum_card_Ioi (N : ℕ) : ∑ i : Fin N, (Ioi i).card = N * (N - 1) / 2 := by
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => N - 1 - i), Finset.sum_range_reflect (fun i => i),
    sum_range_id]

/-- **The Weyl denominator**: `S_{ρa} = l^(-N/2) ∏_{i < j} 2 sin (π (a_j - a_i) / l)`. -/
theorem vacuum_entry_eq_prod (N k : ℕ) (a : Fin N → ℝ) :
    unitarySMatrix N k (weylVector N) a = ((((k + N : ℕ) : ℝ) ^ (-(N : ℝ) / 2) *
      ∏ i, ∏ j ∈ Ioi i, 2 * Real.sin (π * (a j - a i) / ((k + N : ℕ) : ℝ)) : ℝ) : ℂ) := by
  set l : ℝ := ((k + N : ℕ) : ℝ) with hl
  have hl0 : 0 ≤ l := Nat.cast_nonneg _
  have hdet : (Matrix.of fun i j : Fin N => Complex.exp
      (-(2 * π * Complex.I * ((weylVector N i : ℂ) * (a j : ℂ))) / ((k + N : ℕ) : ℂ))).det =
      (-Complex.I) ^ (N * (N - 1) / 2) *
        ((∏ i, ∏ j ∈ Ioi i, 2 * Real.sin (π * (a j - a i) / l) : ℝ) : ℂ) := by
    have h := SinhGaussian.det_exp_centred_eq_prod fun i : Fin N =>
      -(2 * π * Complex.I * (a i : ℂ)) / ((k + N : ℕ) : ℂ)
    rw [← Matrix.det_transpose, ← sum_card_Ioi, ← prod_pow_eq_pow_sum, Complex.ofReal_prod,
      ← prod_mul_distrib]
    refine Eq.trans (congrArg Matrix.det ?_) (h.trans (prod_congr rfl fun i _ => ?_))
    · ext i j
      simp only [Matrix.transpose_apply, Matrix.of_apply, SinhGaussian.centred, weylVector]
      congr 1
      push_cast
      ring
    · rw [← prod_const, Complex.ofReal_prod, ← prod_mul_distrib]
      refine prod_congr rfl fun j _ => ?_
      rw [show (-(2 * π * Complex.I * (a j : ℂ)) / ((k + N : ℕ) : ℂ) -
          -(2 * π * Complex.I * (a i : ℂ)) / ((k + N : ℕ) : ℂ)) / 2 =
        -((π * (a j - a i) / l : ℝ) : ℂ) * Complex.I by
          rw [hl]; push_cast; ring, Complex.sinh_mul_I, Complex.sin_neg, ← Complex.ofReal_sin]
      push_cast
      ring
  have hpow : (((l ^ (-(N : ℝ) / 2) : ℝ)) : ℂ) = ((Real.sqrt l : ℂ) ^ N)⁻¹ := by
    rw [neg_div, Real.rpow_neg hl0, Real.sqrt_eq_rpow, ← Complex.ofReal_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul hl0, Complex.ofReal_inv]
    congr 3
    ring
  have hI : Complex.I ^ (N * (N - 1) / 2) * (-Complex.I) ^ (N * (N - 1) / 2) = 1 := by
    rw [← mul_pow, mul_neg, Complex.I_mul_I, neg_neg, one_pow]
  rw [unitarySMatrix, hdet, Complex.ofReal_mul, hpow, ← hl, div_mul_eq_mul_div, ← mul_assoc, hI,
    one_mul, div_eq_mul_inv, mul_comm]

/-- The quantum dimensions are real. -/
theorem conj_unitaryDimension (N k : ℕ) (a : Fin N → ℝ) :
    (starRingEnd ℂ) (unitaryDimension N k a) = unitaryDimension N k a := by
  rw [unitaryDimension, vacuum_entry_eq_prod, vacuum_entry_eq_prod, map_div₀, Complex.conj_ofReal,
    Complex.conj_ofReal]

/-- `S_{ρρ}` is the entry `S₀₀`, the partition function of the 3-sphere. -/
theorem vacuum_eq_unitaryVacuumEntry (N k : ℕ) :
    unitarySMatrix N k (weylVector N) (weylVector N) = (unitaryVacuumEntry N k : ℂ) := by
  rw [vacuum_entry_eq_prod, unitaryVacuumEntry]
  simp only [weylVector, sub_sub_sub_cancel_right]

end FurtherTheory.UnitaryPlumbing

end
