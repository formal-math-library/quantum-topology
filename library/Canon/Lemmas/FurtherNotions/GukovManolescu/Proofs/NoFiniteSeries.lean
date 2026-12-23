/-
The knot `5₂` has no Gukov–Manolescu series with Laurent polynomials as coefficients.
-/
import Canon.GukovManolescu.Proofs.ConjectureProofs.BorelSum
import Canon.GukovManolescu.Proofs.Recovers.BoundarySeries
import Canon.Lemmas.FurtherNotions.GukovManolescu.FiniteExpansion

/-!
# A knot without a finite series

The coefficients of the series of a homogeneous braid knot are Laurent polynomials in `q`, up to one
power of `2` and one power of `q`.  Not every knot has such a series: for a knot `5₂` the value at
`h = 0` of the coefficient of `x ^ (1 / 2)` is `-1 / 4`.

* `FurtherNotions.GukovManolescu.exists_knot_not_exists_finite_series`
-/

open scoped Manifold LaurentPolynomial

open ConjectureProofs.GukovManolescu

namespace FurtherNotions.GukovManolescu

/-- **A knot without a finite series.**  There is a knot with a large colour expansion for which no
series `½ ∑ f_m (x^{m/2} - x^{-m/2})`, whose coefficients `f_m ∈ 2^{-c} q^d ℤ((q))` have finitely
many terms, has the balanced expansion at `q = e^h`.  So Park's theorem, with Laurent polynomials as
coefficients, needs its homogeneous braid. -/
theorem exists_knot_not_exists_finite_series :
    ∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (Δ : ℤ[T;T⁻¹]) (P : ℕ → ℚ[T;T⁻¹]), MelvinMorton.IsRozanskyExpansion K Δ P ∧
      ¬ ∃ (c : ℕ) (d : ℚ) (f : ℤ → HahnSeries ℚ ℚ),
        (∀ m : ℤ, Odd m → 0 < m →
          _root_.GukovManolescu.IsTwoPowerIntegral c d (f m) ∧ (f m).support.Finite) ∧
        ∀ k : ℤ, _root_.GukovManolescu.HasExpExpansion
          (_root_.GukovManolescu.antisymmetrization f k)
          fun r => _root_.GukovManolescu.boundaryCoeff Δ P r k := by
  obtain ⟨K₀, hK₀⟩ := exists_isClosure_twistKnotWord
  obtain ⟨P, W, hP0, -, hW, hWeven, hJW⟩ := Recovers.exists_numerators_colourSeries (m := 2)
    twistKnotWord (ColoredJones.isCycleOn_of_isClosure _ K₀ hK₀).2
  have hP := (_root_.GukovManolescu.isRozanskyExpansion_of_isClosure hK₀
    (Knot.Link.IsotopicB.refl _) hP0 hW hWeven hJW).2.2.2.1
  refine ⟨_, _, P, hP, fun ⟨c, d, f, hf, hexp⟩ => ?_⟩
  obtain ⟨b, hb⟩ := (isUnit_coeff_of_finite_support hP.1.2.1 hP.1.2.2 hP.2.1 hf hexp).2 1 odd_one
  have h0 : abelValue (thetaPoly 0) = 1 / 2 := by
    rw [show thetaPoly 0 = Polynomial.X ^ 0 by simp [thetaPoly], abelValue_X_pow, abelMoment]
    simp
  rw [boundaryCoeff_twistKnot hK₀ hP, h0] at hb
  have h2 : (-1 : ℚ) = ((2 * b : ℤ) : ℚ) := by
    push_cast
    rw [← hb]
    norm_num
  have h3 : (-1 : ℤ) = 2 * b := by exact_mod_cast h2
  omega

end FurtherNotions.GukovManolescu
