import Canon.KhovanovRozansky.Potential
import Canon.Lemmas.KhovanovRozansky.OneCrossing

/-!
# The polynomials of arcs and wide edges for `n = 2`

For `n = 2` the polynomial `π` of an arc is `x² + x y + y²`, and the polynomials of a wide edge
are `u₂ = -3 (x₃ + x₄)` and `u₁ = (x₁ + x₂)² + (x₁ + x₂) (x₃ + x₄) + (x₃ + x₄)² - 3 x₁ x₂`.
-/

namespace KhovanovRozansky

variable {A : Type*} [CommRing A]

/-- For `n = 2` the polynomial `π` of an arc is `x² + x y + y²`. -/
theorem arcPoly_two (x y : A) : arcPoly 2 x y = x ^ 2 + x * y + y ^ 2 := by
  unfold arcPoly
  simp [Finset.sum_range_succ]
  ring

/-- For `n = 2` the polynomial `g` is `s₁³ - 3 s₁ s₂`. -/
theorem powerSumPoly_two (s₁ s₂ : A) : powerSumPoly 2 s₁ s₂ = s₁ ^ 3 - 3 * s₂ * s₁ := by
  unfold powerSumPoly
  rw [show (2 : ℕ) + 1 = 1 + 2 from rfl, Polynomial.dickson_add_two, Polynomial.dickson_two,
    Polynomial.dickson_one]
  simp
  ring

/-- For `n = 2` the polynomial `u₂` of a wide edge is `-3 (x₃ + x₄)`. -/
theorem wideEdgeU₂_two (x₁ x₂ x₃ x₄ : A) : wideEdgeU₂ 2 x₁ x₂ x₃ x₄ = -3 * (x₃ + x₄) := by
  have hf : powerSumPoly 2 (Polynomial.C (x₃ + x₄)) (Polynomial.X : Polynomial A)
      = Polynomial.C ((x₃ + x₄) ^ 3) - Polynomial.C (3 * (x₃ + x₄)) * Polynomial.X := by
    rw [powerSumPoly_two, ← Polynomial.C_pow, Polynomial.C_mul, Polynomial.C_ofNat]
    ring
  unfold wideEdgeU₂
  rw [hf, evalSubFactor_val,
    Polynomial.sum_over_range' _ (by simp) 2 (by
      have : (Polynomial.C ((x₃ + x₄) ^ 3) - Polynomial.C (3 * (x₃ + x₄)) * Polynomial.X :
          Polynomial A).natDegree ≤ 1 := by
        compute_degree
      omega)]
  simp [Finset.sum_range_succ, Polynomial.powSubPowFactor, Polynomial.coeff_X]
  rw [← Polynomial.C_add, ← Polynomial.C_pow, Polynomial.coeff_C, if_neg one_ne_zero]

/-- For `n = 2` the polynomial `u₁` of a wide edge is
`(x₁ + x₂)² + (x₁ + x₂) (x₃ + x₄) + (x₃ + x₄)² - 3 x₁ x₂`. -/
theorem wideEdgeU₁_two (x₁ x₂ x₃ x₄ : A) :
    wideEdgeU₁ 2 x₁ x₂ x₃ x₄
      = (x₁ + x₂) ^ 2 + (x₁ + x₂) * (x₃ + x₄) + (x₃ + x₄) ^ 2 - 3 * (x₁ * x₂) := by
  have hf : powerSumPoly 2 (Polynomial.X : Polynomial A) (Polynomial.C (x₁ * x₂))
      = Polynomial.X ^ 3 - Polynomial.C (3 * (x₁ * x₂)) * Polynomial.X := by
    rw [powerSumPoly_two, Polynomial.C_mul (a := 3), Polynomial.C_ofNat]
  unfold wideEdgeU₁
  rw [hf, evalSubFactor_val,
    Polynomial.sum_over_range' _ (by simp) 4 (by
      have : (Polynomial.X ^ 3 - Polynomial.C (3 * (x₁ * x₂)) * Polynomial.X :
          Polynomial A).natDegree ≤ 3 := by
        compute_degree
      omega)]
  simp [Finset.sum_range_succ, Polynomial.powSubPowFactor, Polynomial.coeff_X,
    Polynomial.coeff_C]
  ring

end KhovanovRozansky
