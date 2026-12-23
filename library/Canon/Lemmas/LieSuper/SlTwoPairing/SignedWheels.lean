/-
The weight system of `sl_2` on products of wheels elements and their inverses.
-/
import Canon.Lemmas.Aarhus.ForestPairing
import Canon.Lemmas.LieSuper.SlTwoPairing.RankOne

/-!
# Products of wheels elements and inverses

A product of wheels elements and inverses of wheels elements has as polynomials a product of
radial series in the powers of `sinh √z / √z`. As an application, the pairing of two wheels
elements goes to `sinh (ℏ / 2) / (ℏ / 2)`.

## Main results

* `Jacobi.slTwoPolynomialSeries_signedWheels`: the polynomials.
* `Jacobi.slWeightSeries_two_wheelsPairing_one`: the pairing of two wheels elements.
-/

noncomputable section

namespace Jacobi

open Finset GaussianParts

variable {p : ℕ}

/-- The series of `sinh √z / √z` starts at one. -/
theorem constantCoeff_sinhSqrtSeries : PowerSeries.constantCoeff sinhSqrtSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, sinhSqrtSeries, PowerSeries.coeff_mk]
  simp

/-- The series of `sinh √z / √z` times its inverse. -/
theorem sinhSqrtSeries_mul_inv : sinhSqrtSeries * sinhSqrtSeries⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_sinhSqrtSeries]; exact one_ne_zero)

/-- The polynomials of the inverse of the wheels element. -/
theorem slTwoPolynomialSeries_invWheelsColour (c : Colour p) :
    slTwoPolynomialSeries (invWheelsColour ℂ c) = radialSeries c sinhSqrtSeries⁻¹ :=
  left_inv_eq_right_inv (a := slTwoPolynomialSeries (wheelsColour ℂ c))
    (by rw [← map_mul, invWheelsColour_mul_wheelsColour, map_one])
    (by rw [slTwoPolynomialSeries_wheelsColour, ← map_mul, sinhSqrtSeries_mul_inv, map_one])

/-- The inverse of the wheels element has no strut components. -/
theorem isStrutFreeSeries_invWheelsColour (c : Colour p) :
    IsStrutFreeSeries (invWheelsColour ℂ c) := by
  rw [invWheelsColour]
  refine isStrutFreeSeries_exp fun d => ?_
  rw [map_neg, component_wheelsLog]
  exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (atColour_wheel_mem_strutFreePart c d))

/-- A product of wheels elements and inverses has no strut components. -/
theorem isStrutFreeSeries_signedWheels (pos neg : List (Colour p)) :
    IsStrutFreeSeries (Aarhus.signedWheels pos neg) := by
  refine isStrutFreeSeries_mul ?_ ?_
  · induction pos with
    | nil => simpa using isStrutFreeSeries_one
    | cons c l ih =>
      simpa using isStrutFreeSeries_mul (isStrutFreeSeries_wheelsColour c) ih
  · induction neg with
    | nil => simpa using isStrutFreeSeries_one
    | cons c l ih =>
      simpa using isStrutFreeSeries_mul (isStrutFreeSeries_invWheelsColour c) ih

/-- The powers of `sinh √z / √z` at the colours of a product of wheels elements and inverses. -/
def signedSinhPower (pos neg : List (Colour p)) (c : Colour p) : PowerSeries ℂ :=
  sinhSqrtSeries ^ pos.count c * sinhSqrtSeries⁻¹ ^ neg.count c

/-- As many inverses as wheels elements cancel. -/
theorem signedSinhPower_eq_one {pos neg : List (Colour p)} {c : Colour p}
    (h : pos.count c = neg.count c) : signedSinhPower pos neg c = 1 := by
  rw [signedSinhPower, h, ← mul_pow, sinhSqrtSeries_mul_inv, one_pow]

/-- **The polynomials of a product of wheels elements and inverses**: over any set of colours
outside of which they cancel. -/
theorem slTwoPolynomialSeries_signedWheels (pos neg : List (Colour p)) {T : Finset (Colour p)}
    (hT : ∀ c ∉ T, pos.count c = neg.count c) :
    slTwoPolynomialSeries (Aarhus.signedWheels pos neg) =
      ∏ c ∈ T, radialSeries c (signedSinhPower pos neg c) := by
  classical
  have hlist : ∀ (l : List (Colour p)) (H : PowerSeries ℂ),
      (l.map fun c => radialSeries c H).prod = ∏ c, radialSeries c (H ^ l.count c) := by
    intro l H
    rw [prod_list_map_count, prod_subset l.toFinset.subset_univ fun c _ hc => by
      rw [List.count_eq_zero.2 (by simpa using hc), pow_zero]]
    exact prod_congr rfl fun c _ => (map_pow _ _ _).symm
  rw [prod_subset T.subset_univ fun c _ hc => by rw [signedSinhPower_eq_one (hT c hc), map_one],
    Aarhus.signedWheels, map_mul, map_list_prod, map_list_prod, List.map_map, List.map_map,
    Function.comp_def, Function.comp_def]
  simp only [slTwoPolynomialSeries_wheelsColour, slTwoPolynomialSeries_invWheelsColour]
  rw [hlist, hlist, ← prod_mul_distrib]
  exact prod_congr rfl fun c _ => by rw [signedSinhPower, map_mul]

/-- The coefficients of the square of `sinh √z / √z`. -/
theorem coeff_sinhSqrtSeries_mul_self (n : ℕ) :
    PowerSeries.coeff n (sinhSqrtSeries * sinhSqrtSeries) =
      2 * 4 ^ n / (2 * n + 2).factorial := by
  have hsh : PowerSeries.X * PowerSeries.expand 2 two_ne_zero sinhSqrtSeries =
      PowerSeries.C (1 / 2 : ℂ) * (PowerSeries.rescale 1 (PowerSeries.exp ℂ) -
        PowerSeries.rescale (-1) (PowerSeries.exp ℂ)) := by
    ext e
    rw [PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp]
    rcases e with _ | e
    · simp
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand, sinhSqrtSeries]
    simp only [PowerSeries.coeff_mk, one_pow, map_div₀, map_one, map_natCast, one_mul]
    rcases Nat.even_or_odd e with he | he
    · rw [if_pos (even_iff_two_dvd.1 he), he.add_one.neg_one_pow,
        Nat.two_mul_div_two_of_even he]
      ring
    · rw [if_neg (by simpa [← even_iff_two_dvd] using he), he.add_one.neg_one_pow]
      ring
  have h : PowerSeries.X ^ 2 * PowerSeries.expand 2 two_ne_zero (sinhSqrtSeries * sinhSqrtSeries) =
      PowerSeries.C (1 / 4 : ℂ) * (PowerSeries.rescale 2 (PowerSeries.exp ℂ) +
        PowerSeries.rescale (-2) (PowerSeries.exp ℂ) -
          2 * PowerSeries.rescale 0 (PowerSeries.exp ℂ)) := by
    rw [map_mul, show PowerSeries.X ^ 2 * (PowerSeries.expand 2 two_ne_zero sinhSqrtSeries *
        PowerSeries.expand 2 two_ne_zero sinhSqrtSeries) =
      (PowerSeries.X * PowerSeries.expand 2 two_ne_zero sinhSqrtSeries) *
        (PowerSeries.X * PowerSeries.expand 2 two_ne_zero sinhSqrtSeries) by ring, hsh,
      show (2 : ℂ) = 1 + 1 by norm_num, show (-(1 + 1) : ℂ) = -1 + -1 by norm_num,
      show (0 : ℂ) = 1 + -1 by norm_num]
    simp only [← PowerSeries.exp_mul_exp_eq_exp_add]
    rw [show (PowerSeries.C (1 / 4 : ℂ)) = PowerSeries.C (1 / (1 + 1)) * PowerSeries.C (1 / (1 + 1))
      by rw [← map_mul]; norm_num]
    ring
  have h2 := congrArg (PowerSeries.coeff (2 * n + 2)) h
  rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_expand_mul, PowerSeries.coeff_C_mul,
    map_sub, map_add, two_mul (PowerSeries.rescale (0 : ℂ) _), map_add] at h2
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, map_div₀, map_one,
    map_natCast] at h2
  rw [h2, zero_pow (by omega), (show Even (2 * n + 2) by simp [parity_simps]).neg_pow,
    pow_add, pow_mul]
  ring

/-- **The pairing of two wheels elements** goes to `sinh (ℏ / 2) / (ℏ / 2)`. -/
theorem slWeightSeries_two_wheelsPairing_one :
    slWeightSeries ℂ 2 (wheelsPairing ℂ 1) =
      PowerSeries.map (Rat.castHom ℂ) PowerSeries.sinhHalfDivHalf := by
  classical
  have hM : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) =
      (1 : ℂ) • Matrix.vecMulVec ![1, 1] ![1, 1] + Matrix.diagonal ![-1, -1] := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> simp
  have hS : slTwoPolynomialSeries
      (wheelsColour ℂ (0 : Colour 2) * wheelsColour ℂ (1 : Colour 2)) =
        ∏ c ∈ (univ : Finset (Colour 2)), radialSeries c sinhSqrtSeries := by
    rw [map_mul, slTwoPolynomialSeries_wheelsColour, slTwoPolynomialSeries_wheelsColour,
      Fin.prod_univ_two]
  rw [wheelsPairing, hM, slWeightSeries_two_pairingSeries_rankOne
    (isStrutFreeSeries_mul (isStrutFreeSeries_wheelsColour 0) (isStrutFreeSeries_wheelsColour 1))
    hS 1 _ (fun x _ y _ hxy => Matrix.diagonal_apply_ne _ hxy) (fun _ _ _ => rfl)]
  have hsum : -(∑ c ∈ (univ : Finset (Colour 2)),
      (Matrix.diagonal ![(-1 : ℂ), -1] : Matrix (Fin 2) (Fin 2) ℂ) c c) / 4 = 1 / 2 := by
    simp only [Fin.sum_univ_two, Matrix.diagonal_apply_eq]
    norm_num
  have hprod : (∏ c ∈ (univ : Finset (Colour 2)), PowerSeries.rescale ((![1, 1] : Colour 2 → ℂ) c ^ 2)
      sinhSqrtSeries) = sinhSqrtSeries * sinhSqrtSeries := by
    simp [Fin.prod_univ_two, PowerSeries.rescale_one]
  rw [hsum, hprod]
  refine mul_left_cancel₀ PowerSeries.X_ne_zero ?_
  have hmom : PowerSeries.X * radialMoments 1 (sinhSqrtSeries * sinhSqrtSeries) =
      PowerSeries.rescale 0 (PowerSeries.exp ℂ) - PowerSeries.rescale (-1) (PowerSeries.exp ℂ) := by
    ext e
    rw [map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    rcases e with _ | e
    · simp
    rw [PowerSeries.coeff_succ_X_mul, radialMoments, PowerSeries.coeff_mk,
      coeff_sinhSqrtSeries_mul_self, zero_pow (Nat.succ_ne_zero e), zero_mul, zero_sub, pow_succ,
      Nat.factorial_succ (2 * e + 1), Nat.factorial_succ e]
    simp only [map_div₀, map_one, map_natCast]
    push_cast
    rw [show (-1 : ℂ) / 4 = -1 * (4 : ℂ)⁻¹ by ring, mul_pow, inv_pow]
    have h := Nat.cast_ne_zero (R := ℂ).2 e.factorial_ne_zero
    have h1 := Nat.cast_ne_zero (R := ℂ).2 (2 * e + 1).factorial_ne_zero
    have h2 : (2 * (e : ℂ) + 1 + 1) ≠ 0 := by exact_mod_cast (2 * e + 1).succ_ne_zero
    have h3 : ((e : ℂ) + 1) ≠ 0 := by exact_mod_cast e.succ_ne_zero
    field_simp
    ring
  rw [mul_left_comm, hmom, mul_sub, PowerSeries.exp_mul_exp_eq_exp_add,
    PowerSeries.exp_mul_exp_eq_exp_add]
  ext e
  rw [map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  rcases e with _ | e
  · simp
  rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_map, PowerSeries.sinhHalfDivHalf,
    PowerSeries.coeff_mk, show (1 / 2 + -1 : ℂ) = -(1 / 2) by norm_num, add_zero, neg_pow]
  simp only [map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, map_div₀, map_one,
    map_natCast, eq_ratCast, neg_pow (1 / 2 : ℚ)]
  push_cast
  ring

/-- The inverse of the pairing of two wheels elements. -/
theorem slWeightSeries_two_inverse_wheelsPairing_one :
    slWeightSeries ℂ 2 (Ring.inverse (wheelsPairing ℂ 1)) =
      (PowerSeries.map (Rat.castHom ℂ) PowerSeries.sinhHalfDivHalf)⁻¹ := by
  have h : PowerSeries.constantCoeff
      (PowerSeries.map (Rat.castHom ℂ) PowerSeries.sinhHalfDivHalf) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.sinhHalfDivHalf, PowerSeries.coeff_mk]
    simp
  rw [PowerSeries.eq_inv_iff_mul_eq_one h, ← slWeightSeries_two_wheelsPairing_one,
    ← slWeightSeries_mul two_ne_zero, Ring.inverse_mul_cancel _ (isUnit_wheelsPairing 1),
    slWeightSeries_map_one two_ne_zero]

end Jacobi

end
