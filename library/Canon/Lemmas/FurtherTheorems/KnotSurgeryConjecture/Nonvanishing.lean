import Canon.Lemmas.GukovManolescu.FiniteSeries
import Canon.MelvinMorton.RozanskyExpansion

/-!
# Balanced expansions are not zero

A rational function other than zero has an average of its expansions at `0` and at `∞` that is not
zero, since the denominator times this average is the numerator.

## Main results

* `FurtherTheorems.KnotSurgeryConjecture.exists_balancedExpansion_ne_zero`
* `FurtherTheorems.KnotSurgeryConjecture.exists_boundaryCoeff_ne_zero`: the case of a knot.
-/

open GukovManolescu HomogeneousBraid LaurentPolynomial
open scoped LaurentPolynomial Manifold

namespace FurtherTheorems.KnotSurgeryConjecture

/-- The symmetry between the expansions at `0` and at `∞` is kept by a factor. -/
theorem coeff_expansionAtOrigin_mul {A B : LaurentSeries ℚ} {s : ℚ}
    (h : ∀ k, A.coeff k = s * B.coeff (-k)) (p : ℚ[T;T⁻¹]) (k : ℤ) :
    (expansionAtOrigin p * A).coeff k = s * (expansionAtOrigin (invert p) * B).coeff (-k) := by
  simp only [expansionAtOrigin_eq_expandAtZero]
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, add_mul, HahnSeries.coeff_add, hp, hq, mul_add]
  | C_mul_T n a =>
    have hs (n k : ℤ) (f : LaurentSeries ℚ) :
        (HahnSeries.single n a * f).coeff k = a * f.coeff (k - n) := by
      conv_lhs => rw [← sub_add_cancel k n]
      exact HahnSeries.coeff_single_mul_add
    rw [map_mul invert, invert_C, invert_T, expandAtZero_C_mul_T, expandAtZero_C_mul_T, hs, hs, h,
      show -(k - n) = -k - -n by ring]
    ring

/-- The balanced expansion of a rational function other than zero is not zero. -/
theorem exists_balancedExpansion_ne_zero {a b : ℚ[T;T⁻¹]} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ k, balancedExpansion a b k ≠ 0 := by
  have hne {p : ℚ[T;T⁻¹]} (hp : p ≠ 0) : expansionAtOrigin p ≠ 0 := by
    rwa [expansionAtOrigin_eq_expandAtZero, map_ne_zero_iff _ expandAtZero_injective]
  by_contra! h
  have h1 (k : ℤ) := coeff_expansionAtOrigin_mul (s := -1) (A := expansionAtOrigin a /
    expansionAtOrigin b) (B := expansionAtOrigin (invert a) / expansionAtOrigin (invert b))
      (fun k => by linarith [(div_eq_zero_iff.1 (h k)).resolve_right two_ne_zero]) b k
  have h2 (k : ℤ) := coeff_expansionAtOrigin_mul (s := 1) (A := 1) (B := 1)
      (fun k => by simp [HahnSeries.coeff_one]) a k
  refine hne ha (HahnSeries.ext (funext fun k => ?_))
  rw [HahnSeries.coeff_zero]
  have h3 := h1 k
  have h4 := h2 k
  rw [mul_div_cancel₀ _ (hne hb), mul_div_cancel₀ _ (hne (by simpa using hb))] at h3
  rw [mul_one, mul_one] at h4
  linarith

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The balanced expansion of `(x^{1/2} - x^{-1/2}) / Δ(x)` is not zero. -/
theorem exists_boundaryCoeff_ne_zero {Δ : ℤ[T;T⁻¹]} {P : ℕ → ℚ[T;T⁻¹]}
    (hP : MelvinMorton.IsRozanskyExpansion K Δ P) : ∃ k, boundaryCoeff Δ P 0 k ≠ 0 := by
  refine exists_balancedExpansion_ne_zero ?_ ?_
  · rw [hP.2.1, map_one, mul_one, sub_ne_zero]
    exact fun h => by simpa [degree_T] using congrArg LaurentPolynomial.degree h
  · have key (p : ℤ[T;T⁻¹]) : eval₂ (RingHom.id ℚ) 1
        (eval₂ ((C : ℚ →+* ℚ[T;T⁻¹]).comp (Int.castRingHom ℚ)) (isUnit_T 2).unit p) =
          eval₂ (RingHom.id ℤ) 1 p := by
      induction p using LaurentPolynomial.induction_on' with
      | add p q hp hq => simp only [map_add, hp, hq, Int.cast_add]
      | C_mul_T n a =>
        have h' := congrArg Units.val (map_zpow (Units.map
          (eval₂ (RingHom.id ℚ) 1 : ℚ[T;T⁻¹] →+* ℚ).toMonoidHom) (isUnit_T 2).unit n)
        rw [show Units.map (eval₂ (RingHom.id ℚ) 1 : ℚ[T;T⁻¹] →+* ℚ).toMonoidHom
          (isUnit_T 2).unit = 1 from Units.ext (by simp), one_zpow, Units.val_one] at h'
        simp [show eval₂ (RingHom.id ℚ) 1 (((isUnit_T 2).unit ^ n : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) = 1
          from h']
    refine pow_ne_zero _ fun h => ?_
    have h1 := key Δ
    rw [h, map_zero, hP.1.2.2] at h1
    simp at h1

end FurtherTheorems.KnotSurgeryConjecture
