/-
The wheels element for the weight system of `sl_2`.
-/
import Canon.Lemmas.LieSuper.SlTwoPairing.Series
import Canon.Lemmas.LieSuper.SlTwoPairing.Wheel
import Canon.Lemmas.NumberTheory.ModifiedBernoulli
import Canon.Lemmas.Jacobi.WheelingExp
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Radial series

The polynomials of a series of diagrams with all legs at one colour that is made of wheels are
given by a series in one variable, read at `-ℏ² r` for the squared length `r`. For the wheels
element this is the series `∑ z ^ m / (2 m + 1)!`, the series of `sinh √z / √z`.

* `Jacobi.radialSeries`, `Jacobi.sinhSqrtSeries`
* `Jacobi.slTwoPolynomialSeries_wheelsColour`
-/

noncomputable section

namespace Jacobi

open Finset PowerSeries GaussianParts

variable {p : ℕ}

/-- A series in one variable read at `-ℏ² r`, for the squared length `r` of a colour. -/
def radialSeries (c : Colour p) :
    PowerSeries ℂ →+* PowerSeries (MvPolynomial (Colour p × Fin 3) ℂ) :=
  (expand 2 two_ne_zero).toRingHom.comp
    ((rescale (-colourNormSq c)).comp (PowerSeries.map MvPolynomial.C))

/-- The coefficients of a radial series. -/
theorem coeff_radialSeries (c : Colour p) (G : PowerSeries ℂ) (d : ℕ) :
    coeff d (radialSeries c G) =
      if 2 ∣ d then (-colourNormSq c) ^ (d / 2) * MvPolynomial.C (coeff (d / 2) G) else 0 := by
  simp [radialSeries, coeff_expand]

/-- The coefficients of the exponential of a series without constant term. -/
theorem coeff_exp_subst {G : PowerSeries ℂ} (hG : constantCoeff G = 0) {m N : ℕ} (hN : m < N) :
    coeff m ((PowerSeries.exp ℂ).subst G) =
      ∑ n ∈ range N, (n.factorial : ℂ)⁻¹ * coeff m (G ^ n) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hG), finsum_eq_sum_of_support_subset
    (s := range N)]
  · exact sum_congr rfl fun n _ => by simp
  · intro n hn
    simp only [Function.mem_support, ne_eq] at hn
    rw [coe_range, Set.mem_Iio]
    by_contra h
    exact hn (by rw [coeff_of_lt_order _ (lt_of_lt_of_le (Nat.cast_lt.2 (show m < n by omega))
      (le_order_pow_of_constantCoeff_eq_zero n hG)), smul_zero])

/-- A radial series stays radial under the exponential. -/
theorem slTwoPolynomialSeries_exp (c : Colour p)
    {x : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds p))} {G : PowerSeries ℂ}
    (hx : slTwoPolynomialSeries x = radialSeries c G) (hG : constantCoeff G = 0) :
    slTwoPolynomialSeries (GradedCompletion.exp x) =
      radialSeries c ((PowerSeries.exp ℂ).subst G) := by
  ext1 d
  rw [coeff_slTwoPolynomialSeries_exp, hx, coeff_radialSeries]
  simp only [← map_pow, coeff_radialSeries]
  split_ifs with h
  · rw [coeff_exp_subst hG (Nat.lt_succ_of_le (Nat.div_le_self d 2)), map_sum, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [map_mul]
    ring
  · simp

/-- The series `sinh √z / √z = ∑ z ^ m / (2 m + 1)!`. -/
def sinhSqrtSeries : PowerSeries ℂ :=
  PowerSeries.mk fun m => ((2 * m + 1).factorial : ℂ)⁻¹

/-- The exponent of the wheels element in the variable `z`. -/
def wheelsExponentSeries : PowerSeries ℂ :=
  PowerSeries.mk fun m => 2 * 4 ^ m * (modifiedBernoulli (2 * m) : ℂ)

/-- The exponent of the wheels element has no constant term. -/
theorem constantCoeff_wheelsExponentSeries : constantCoeff wheelsExponentSeries = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, wheelsExponentSeries, coeff_mk]
  simp [modifiedBernoulli_zero]

/-- `exp (2 ∑ b_{2 m} 4 ^ m z ^ m) = sinh √z / √z`. -/
theorem exp_subst_wheelsExponentSeries :
    (PowerSeries.exp ℂ).subst wheelsExponentSeries = sinhSqrtSeries := by
  set B := (2 : ℚ) • PowerSeries.mk modifiedBernoulli with hB
  have hB0 : constantCoeff (PowerSeries.map (Rat.castHom ℂ) B) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, hB, coeff_smul, coeff_mk,
      modifiedBernoulli_zero]
    simp
  have hexp : expand 2 two_ne_zero wheelsExponentSeries =
      rescale 2 (PowerSeries.map (Rat.castHom ℂ) B) := by
    ext d
    rw [coeff_expand, coeff_rescale, PowerSeries.coeff_map, hB, coeff_smul, coeff_mk]
    split_ifs with h
    · obtain ⟨m, rfl⟩ := h
      rw [Nat.mul_div_cancel_left m two_pos, wheelsExponentSeries, coeff_mk, pow_mul]
      norm_num
      ring
    · rw [modifiedBernoulli_of_odd (Nat.odd_iff.2 (by omega))]
      simp
  ext m
  have h1 : coeff (2 * m) (expand 2 two_ne_zero ((PowerSeries.exp ℂ).subst wheelsExponentSeries)) =
      (2 : ℂ) ^ (2 * m) * coeff (2 * m) ((PowerSeries.exp ℂ).subst
        (PowerSeries.map (Rat.castHom ℂ) B)) := by
    rw [coeff_expand_mul, coeff_exp_subst constantCoeff_wheelsExponentSeries
      (show m < 2 * m + 1 by omega), coeff_exp_subst hB0 (Nat.lt_succ_self _), mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [← coeff_expand_mul 2 two_ne_zero, map_pow, hexp, ← map_pow, coeff_rescale]
    ring
  rw [coeff_expand_mul] at h1
  rw [h1, sinhSqrtSeries, coeff_mk]
  have h2 : (PowerSeries.exp ℂ).subst (PowerSeries.map (Rat.castHom ℂ) B) =
      PowerSeries.map (Rat.castHom ℂ) PowerSeries.sinhHalfDivHalf := by
    rw [← exp_subst_two_smul_mk_modifiedBernoulli]
    have hB' : HasSubst B := HasSubst.of_constantCoeff_zero' (by
      rw [← coeff_zero_eq_constantCoeff_apply, hB, coeff_smul, coeff_mk, modifiedBernoulli_zero,
        smul_zero])
    exact ((PowerSeries.map_subst hB' (h := Rat.castHom ℂ) (exp ℚ)).trans (by rw [map_exp]; rfl)).symm
  rw [h2, PowerSeries.coeff_map, PowerSeries.sinhHalfDivHalf, coeff_mk, map_sub, coeff_rescale,
    coeff_rescale, coeff_exp, (show Odd (2 * m + 1) from odd_two_mul_add_one m).neg_pow]
  simp only [eq_ratCast, Algebra.algebraMap_self, Rat.cast_sub, Rat.cast_mul,
    Rat.cast_neg, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast]
  rw [pow_succ, one_div_pow]
  field_simp
  ring

/-- **The wheels element at a colour** gives `sinh √z / √z` at `z = -ℏ² r`. -/
theorem slTwoPolynomialSeries_wheelsColour (c : Colour p) :
    slTwoPolynomialSeries (wheelsColour ℂ c) = radialSeries c sinhSqrtSeries := by
  obtain ⟨P, hΩ, -, -, hP⟩ := exists_wheelsElement_eq_exp ℂ
  rw [← map_atColour_wheelsElement, hΩ, GradedCompletion.map_exp,
    ← exp_subst_wheelsExponentSeries]
  refine slTwoPolynomialSeries_exp c ?_ constantCoeff_wheelsExponentSeries
  ext1 d
  rw [coeff_slTwoPolynomialSeries, GradedCompletion.component_map, hP, coeff_radialSeries,
    map_smul, map_smul, MvPolynomial.smul_eq_C_mul]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    rw [Nat.mul_div_cancel_left m two_pos, wheelsExponentSeries, coeff_mk]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [modifiedBernoulli_zero]
    rw [so3Polynomial_atColour_wheel_two_mul c hm, pow_mul]
    simp only [map_mul, map_pow, eq_ratCast, neg_sq]
    norm_num [map_ofNat]
    ring
  · rw [modifiedBernoulli_of_odd (Nat.odd_iff.2 (by omega))]
    simp

end Jacobi

end
