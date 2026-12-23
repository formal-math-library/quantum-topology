/-
The two-variable series and the large colour expansion of Melvin, Morton and Rozansky.
-/
import Canon.Lemmas.HomogeneousBraid.Boundary
import Canon.MelvinMorton.RozanskyExpansion

/-!
# The large colour series

* `HomogeneousBraid.largeColourSeries_eq_evalColour`: the large colour series is the value of a
  series in two variables.
* `HomogeneousBraid.eq_of_largeColourSeries_eq`: it determines the polynomials.

Lemma-level file: no notion of the library is defined here.
-/

open scoped LaurentPolynomial

namespace HomogeneousBraid

open PowerSeries

/-- The expansion at `x = e ^ θ` is injective. -/
theorem expandColour_injective : Function.Injective expandColour := by
  intro p q h
  rw [← expandAtExp_doubleExponents, ← expandAtExp_doubleExponents] at h
  have h1 := congrArg expandAtZero (expandAtExp_injective h)
  rw [expandAtZero_doubleExponents, expandAtZero_doubleExponents] at h1
  refine expandAtZero_injective (HahnSeries.ext (funext fun i => ?_))
  rw [← coeff_doubleSeries_two_mul, h1, coeff_doubleSeries_two_mul]

/-- The expansion at `x = e ^ (c h)`. -/
theorem eval₂_expUnitB_eq_rescale_expandColour (c : ℚ) (p : ℚ[T;T⁻¹]) :
    LaurentPolynomial.eval₂ PowerSeries.C (expUnitB c) p = rescale c (expandColour p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T k a =>
    rw [LaurentPolynomial.eval₂_C_mul_T, expandColour_C_mul_T, map_mul, rescale_constant,
      expUnit_zpow, coe_expUnit, coe_expUnit, rescale_rescale]

/-- The expansion of an integer Laurent polynomial at `x = e ^ (c h)`. -/
theorem expExpansion_eq_rescale_expandColour (c : ℚ) (p : ℤ[T;T⁻¹]) :
    LaurentPolynomial.expExpansion c p =
      rescale c (expandColour (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) p)) := by
  rw [← expandAtExp_doubleExponents, expandAtExp_doubleExponents_map,
    LaurentPolynomial.rescale_expSubst]

variable {Δ : ℤ[T;T⁻¹]} {P : ℕ → ℚ[T;T⁻¹]} {W : PowerSeries (PowerSeries ℚ)}

/-- The large colour series is the value at `θ = n h` of the series whose coefficient of `h ^ j`
is `P j / Δ ^ (2 * j + 1)`. -/
theorem largeColourSeries_eq_evalColour
    (hΔ : constantCoeff (expandColour (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ)) ≠ 0)
    (hW : ∀ j, coeff j W *
      expandColour (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ) ^ (2 * j + 1) =
        expandColour (P j)) (n : ℕ) :
    MelvinMorton.largeColourSeries Δ P n = evalColour n W := by
  ext k
  rw [coeff_evalColour, MelvinMorton.largeColourSeries, coeff_mk]
  refine Finset.sum_congr rfl fun j _ => ?_
  set D := rescale (n : ℚ) (expandColour (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ))
    with hD
  have hD0 : constantCoeff D ≠ 0 := by
    rw [hD, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply]
    exact hΔ
  rw [eval₂_expUnitB_eq_rescale_expandColour, expExpansion_eq_rescale_expandColour, ← hW, ← hD,
    map_mul (rescale (n : ℚ)), map_pow (rescale (n : ℚ)), ← hD, mul_assoc, ← mul_pow, PowerSeries.mul_inv_cancel _ hD0, one_pow,
    mul_one, coeff_rescale]

/-- The large colour series determines the polynomials. -/
theorem eq_of_largeColourSeries_eq
    (hΔ : constantCoeff (expandColour (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ)) ≠ 0)
    {P' : ℕ → ℚ[T;T⁻¹]}
    (h : ∀ n : ℕ, 1 ≤ n →
      MelvinMorton.largeColourSeries Δ P n = MelvinMorton.largeColourSeries Δ P' n) : P = P' := by
  set D := expandColour (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ) with hD
  set V : (ℕ → ℚ[T;T⁻¹]) → PowerSeries (PowerSeries ℚ) := fun Q =>
    PowerSeries.mk fun j => expandColour (Q j) * D⁻¹ ^ (2 * j + 1) with hV
  have hQ : ∀ Q j, coeff j (V Q) * D ^ (2 * j + 1) = expandColour (Q j) := fun Q j => by
    rw [hV, coeff_mk, mul_assoc, ← mul_pow, PowerSeries.inv_mul_cancel _ hΔ, one_pow, mul_one]
  have h0 : V P - V P' = 0 := eq_zero_of_forall_evalColour _ (N₀ := 1) fun n hn => by
    rw [map_sub, ← largeColourSeries_eq_evalColour hΔ (hQ P),
      ← largeColourSeries_eq_evalColour hΔ (hQ P'), h n hn, sub_self]
  funext j
  refine expandColour_injective ?_
  rw [← hQ P j, ← hQ P' j, sub_eq_zero.1 h0]

end HomogeneousBraid
