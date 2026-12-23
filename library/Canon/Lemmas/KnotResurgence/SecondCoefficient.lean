/-
The second coefficient of the series of the figure-eight knot.
-/
import Canon.Lemmas.KnotResurgence.GaussianMoments

/-!
# The second coefficient of the series of the regular pair

* `coeff_two_regularPair`: the coefficient of `ħ²` of the series of two regular tetrahedra glued to
  the complement of the figure-eight knot.
-/

noncomputable section

open Finset MvPolynomial

open scoped Nat

namespace NeumannZagierDatum.ConjugateSeries

/-- The fourth coefficient of the exponential of a series in two variables. -/
theorem sum_coeff_four {E : PowerSeries (MvPolynomial (Fin 2) ℂ)} (h : PowerSeries.coeff 0 E = 0) :
    (∑ j ∈ range (2 * 2 + 1), (1 / (j ! : ℚ)) • PowerSeries.coeff (2 * 2) (E ^ j)) =
      PowerSeries.coeff 4 E + PowerSeries.coeff 1 E * PowerSeries.coeff 3 E +
        C (1 / 2) * PowerSeries.coeff 2 E ^ 2 +
        C (1 / 2) * (PowerSeries.coeff 1 E ^ 2 * PowerSeries.coeff 2 E) +
        C (1 / 24) * PowerSeries.coeff 1 E ^ 4 := by
  refine MvPolynomial.funext fun x => ?_
  simp [sum_range_succ, pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, h,
    Algebra.smul_def, Nat.factorial]
  ring

/-- The exponent of the regular pair up to degree `4`. -/
theorem coeff_exponentSeries_regularPair :
    PowerSeries.coeff 1 regularPair.exponentSeries =
        C (1 / 6) * (mono 3 0 + mono 0 3) + C ((regularShape - 1) / 2) * (mono 1 0 + mono 0 1) ∧
      PowerSeries.coeff 2 regularPair.exponentSeries =
        C ((2 * regularShape - 1) / 24) * (mono 4 0 + mono 0 4) -
          C (1 / 4) * (mono 2 0 + mono 0 2) - C (regularShape / 6) ∧
      PowerSeries.coeff 3 regularPair.exponentSeries =
        -C (1 / 24) * (mono 5 0 + mono 0 5) -
          C ((2 * regularShape - 1) / 12) * (mono 3 0 + mono 0 3) +
          C (1 / 12) * (mono 1 0 + mono 0 1) ∧
      PowerSeries.coeff 4 regularPair.exponentSeries =
        C ((11 - 22 * regularShape) / 720) * (mono 6 0 + mono 0 6) +
          C (5 / 48) * (mono 4 0 + mono 0 4) +
          C ((2 * regularShape - 1) / 24) * (mono 2 0 + mono 0 2) := by
  have hB : (regularPair.B.map (Int.cast : ℤ → ℂ))⁻¹ = !![0, -1; 1, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [regularPair, Matrix.mul_apply, Fin.sum_univ_two]
  have hu : (1 / regularShape) / (1 - 1 / regularShape) = -regularShape := by
    rw [one_sub_one_div_regularShape, one_div_regularShape',
      div_eq_iff (show regularShape ≠ 0 from Complex.exp_ne_zero _)]
    linear_combination regularShape_sq
  have hL : Complex.negPolylog 0 (1 / regularShape) = -regularShape ∧
      Complex.negPolylog 1 (1 / regularShape) = -1 ∧
      Complex.negPolylog 2 (1 / regularShape) = 2 * regularShape - 1 ∧
      Complex.negPolylog 3 (1 / regularShape) = 5 ∧
      Complex.negPolylog 4 (1 / regularShape) = 11 - 22 * regularShape := by
    simp only [Complex.negPolylog, sum_range_succ, sum_range_zero, hu]
    norm_num [Nat.stirlingSecond, Nat.factorial]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind [regularShape_sq]
  have hz : ∀ i, regularPair.z i = regularShape := fun _ => rfl
  have hν : ∀ i, regularPair.ν i = ![2, -1] i := fun _ => rfl
  have hf : ∀ i, regularPair.f i = 0 := fun i => by fin_cases i <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · refine MvPolynomial.funext fun x => ?_
    simp [sum_range_succ, exponentSeries, hz, hL, hB, hν, hf, Matrix.mulVec, dotProduct,
      Nat.factorial, Fin.sum_univ_two, mono_eq, -one_div]
    ring

/-- **The second coefficient** of the series of the regular pair. -/
theorem coeff_two_regularPair :
    PowerSeries.coeff 2 regularPair.perturbativeSeries =
      -(2 / 243) - 11 / 864 * regularShape := by
  have h0 := constantCoeff_exponentSeries regularPair
  have hs : regularPair.propagator.IsSymm := by
    rw [propagator_regularPair]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨h1, h2, h3, h4⟩ := coeff_exponentSeries_regularPair
  have hP := propagator_regularPair
  have hw := regularShape_sq
  generalize regularShape = w at h1 h2 h3 h4 hP hw ⊢
  have hp : (∑ j ∈ range (2 * 2 + 1),
      (1 / (j ! : ℚ)) • PowerSeries.coeff (2 * 2) (regularPair.exponentSeries ^ j)) =
      C (1 / 31104) * mono 12 0 + C ((8 * w - 5) / 5184) * mono 10 0 + C (1 / 7776) * mono 9 3 +
      C ((w - 1) / 2592) * mono 9 1 + C ((14 * w ^ 2 - 20 * w - 5) / 1152) * mono 8 0 +
      C ((3 * w - 2) / 864) * mono 7 3 + C ((3 * w ^ 2 - 5 * w + 2) / 288) * mono 7 1 +
      C (1 / 5184) * mono 6 6 + C ((4 * w - 3) / 1728) * mono 6 4 +
      C ((w ^ 2 - 2 * w - 1) / 576) * mono 6 2 +
      C ((120 * w ^ 3 - 315 * w ^ 2 - 794 * w + 627) / 8640) * mono 6 0 +
      C ((3 * w ^ 2 - 5 * w - 2) / 288) * mono 5 3 +
      C ((3 * w ^ 3 - 8 * w ^ 2 + 3 * w + 2) / 96) * mono 5 1 +
      C ((4 * w - 3) / 1728) * mono 4 6 + C ((16 * w ^ 2 - 24 * w + 9) / 576) * mono 4 4 +
      C ((4 * w ^ 3 - 11 * w ^ 2 + 2 * w + 3) / 192) * mono 4 2 +
      C ((3 * w ^ 4 - 12 * w ^ 3 - 146 * w ^ 2 + 228 * w + 91) / 1152) * mono 4 0 +
      C (1 / 7776) * mono 3 9 + C ((3 * w - 2) / 864) * mono 3 7 +
      C ((3 * w ^ 2 - 5 * w - 2) / 288) * mono 3 5 +
      C ((3 * w ^ 3 - 9 * w ^ 2 - 35 * w + 27) / 432) * mono 3 3 +
      C ((3 * w ^ 4 - 12 * w ^ 3 - 28 * w ^ 2 + 64 * w - 23) / 288) * mono 3 1 +
      C ((w ^ 2 - 2 * w - 1) / 576) * mono 2 6 +
      C ((4 * w ^ 3 - 11 * w ^ 2 + 2 * w + 3) / 192) * mono 2 4 +
      C ((w ^ 4 - 4 * w ^ 3 + 2 * w ^ 2 + 4 * w + 1) / 64) * mono 2 2 +
      C ((-w ^ 3 + 2 * w ^ 2 + 7 * w - 4) / 48) * mono 2 0 + C ((w - 1) / 2592) * mono 1 9 +
      C ((3 * w ^ 2 - 5 * w + 2) / 288) * mono 1 7 +
      C ((3 * w ^ 3 - 8 * w ^ 2 + 3 * w + 2) / 96) * mono 1 5 +
      C ((3 * w ^ 4 - 12 * w ^ 3 - 28 * w ^ 2 + 64 * w - 23) / 288) * mono 1 3 +
      C ((-w ^ 3 + 2 * w ^ 2 + w - 2) / 24) * mono 1 1 + C (1 / 31104) * mono 0 12 +
      C ((8 * w - 5) / 5184) * mono 0 10 + C ((14 * w ^ 2 - 20 * w - 5) / 1152) * mono 0 8 +
      C ((120 * w ^ 3 - 315 * w ^ 2 - 794 * w + 627) / 8640) * mono 0 6 +
      C ((3 * w ^ 4 - 12 * w ^ 3 - 146 * w ^ 2 + 228 * w + 91) / 1152) * mono 0 4 +
      C ((-w ^ 3 + 2 * w ^ 2 + 7 * w - 4) / 48) * mono 0 2 + C (w ^ 2 / 72) * mono 0 0 := by
    rw [sum_coeff_four (by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]), h1, h2, h3, h4]
    refine MvPolynomial.funext fun x => ?_
    simp only [map_add, map_sub, map_neg, map_mul, eval_C, mono_eq, map_pow, eval_X]
    ring
  rw [perturbativeSeries, PowerSeries.coeff_mk, coeff_exp_subst _ h0, hp]
  simp only [gaussianAverage_add, gaussianAverage_C_mul]
  norm_num [average_mono_succ hs, average_mono_zero_succ hs, moment_0_0]
  simp [hP]
  linear_combination
    (19117 * w ^ 4 - 70265 * w ^ 3 + 176655 * w ^ 2 - 166826 * w + 62785) / 209952 * hw

end NeumannZagierDatum.ConjugateSeries

end
