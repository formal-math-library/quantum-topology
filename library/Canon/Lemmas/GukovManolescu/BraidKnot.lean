/-
The Melvin–Morton–Rozansky expansion of a braid knot.
-/
import Canon.GukovManolescu.Expansion
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.ColoredJones.KnotUniqueness
import Canon.Lemmas.ColoredJones.SphereKnot
import Canon.Lemmas.HomogeneousBraid.Boundary
import Canon.Lemmas.HomogeneousBraid.Rozansky

/-!
# The expansion of a braid knot

A series in `θ` and `ħ` with the normalised coloured Jones polynomials of a word as its values
and with numerators `P j` over the odd powers of the Alexander polynomial of the braid gives the
Melvin–Morton–Rozansky expansion of a knot in the sphere that closes the word.

* `GukovManolescu.isRozanskyExpansion_of_isClosure`: that expansion, its uniqueness, and the
  symmetry of the Alexander polynomial.

Lemma-level file: no notion of the library is defined here.
-/

open scoped Manifold LaurentPolynomial

open LaurentPolynomial HomogeneousBraid

namespace GukovManolescu

/-- **The expansion of a braid knot.** -/
theorem isRozanskyExpansion_of_isClosure
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {m : ℕ}
    {w : List (Fin (m + 1 - 1) × Bool)}
    {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK₀ : Braid.IsClosure (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)) K₀)
    (hK : K₀.toSphere.IsotopicB K) {P : ℕ → ℚ[T;T⁻¹]} {W : PowerSeries (PowerSeries ℚ)}
    (hP0 : P 0 = 1)
    (hW : ∀ j, PowerSeries.coeff j W * expandColour (AddMonoidAlgebra.mapRingHom ℤ
        (Int.castRingHom ℚ) (Burau.alexander (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)))) ^
          (2 * j + 1) = expandColour (P j))
    (hWeven : ∀ j, PowerSeries.rescale (-1) (PowerSeries.coeff j W) = PowerSeries.coeff j W)
    (hJW : ∀ N : ℕ, 1 ≤ N → PowerSeries.rescale (-1 / 4 : ℚ)
      (LaurentPolynomial.expSubstB (ColoredJones.normalized N (m + 1) w)) = evalColour N W) :
    Alexander.IsNormalizedAlexanderPolynomial K.complement
        (Burau.alexander (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w))) ∧
      LaurentPolynomial.invert (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)
          (Burau.alexander (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)))) =
        AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)
          (Burau.alexander (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w))) ∧
      doubleExponents (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)
          (Burau.alexander (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)))) ≠ 0 ∧
      MelvinMorton.IsRozanskyExpansion K
        (Burau.alexander (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w))) P ∧
      ∀ P' : ℕ → ℚ[T;T⁻¹], MelvinMorton.IsRozanskyExpansion K
        (Burau.alexander (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w))) P' → P' = P := by
  set φ : ℤ[T;T⁻¹] →+* ℚ[T;T⁻¹] :=
    AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) with hφ
  set Δ := Burau.alexander (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w))
  have hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ :=
    (Alexander.isNormalizedAlexanderPolynomial_iff_of_isClosure hK hK₀ Δ).2 rfl
  have hunit : IsUnit (expandColour (φ Δ)) := by
    have h := hW 0
    rw [hP0, map_one, mul_zero, zero_add, pow_one] at h
    exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h)
  have hΔne : PowerSeries.constantCoeff (expandColour (φ Δ)) ≠ 0 :=
    (PowerSeries.isUnit_constantCoeff _ hunit).ne_zero
  have hΔinv : LaurentPolynomial.invert (φ Δ) = φ Δ := by
    refine expandColour_injective ?_
    have h := congrArg (PowerSeries.rescale (-1)) (hW 0)
    rw [hP0, map_one, map_one, mul_zero, zero_add, pow_one, map_mul, hWeven,
      rescale_neg_one_expandColour] at h
    have h' := hW 0
    rw [hP0, map_one, mul_zero, zero_add, pow_one, mul_comm] at h'
    exact (left_inv_eq_right_inv h' h).symm
  have hexp : ∀ n : ℕ, 1 ≤ n →
      expExpansion (1 / 4 : ℚ) (ColoredJones.ofLink K n) =
        MelvinMorton.largeColourSeries Δ P n := by
    intro n hn
    rw [ColoredJones.ofLink_eq_invert_normalized hK₀ hK n, expExpansion_invert_eq,
      largeColourSeries_eq_evalColour hΔne hW, ← hJW n hn, rescale_expSubst,
      show -(1 / 4 : ℚ) = -1 / 4 by norm_num]
  have hroz : MelvinMorton.IsRozanskyExpansion K Δ P := ⟨hΔ, hP0, hexp⟩
  have huniq : ∀ P', MelvinMorton.IsRozanskyExpansion K Δ P' → P' = P := fun P' hP' =>
    eq_of_largeColourSeries_eq hΔne fun n hn => by rw [← hP'.2.2 n hn, hexp n hn]
  refine ⟨hΔ, hΔinv, fun h0 => ?_, hroz, huniq⟩
  exact hΔne (by rw [← expandAtExp_doubleExponents, h0, map_zero, map_zero])

end GukovManolescu
