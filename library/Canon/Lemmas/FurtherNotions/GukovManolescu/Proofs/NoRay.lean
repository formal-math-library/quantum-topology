/-
No choice of rays makes the Borel resummation conjecture true for the knot `5₂`.
-/
import Canon.Lemmas.FurtherNotions.GukovManolescu.Proofs.MordellRays
import Canon.Lemmas.Disproofs.GukovManolescu.Proofs.BorelResummation

/-!
# Borel resummation of the large colour expansion fails along every ray

Gukov and Manolescu resum the coefficients of the large colour expansion by Borel's method and name
no ray; in examples they take the mean of the sums along two rays.  For one mirror image of the knot
`5₂` the sums of the coefficient at `x ^ (1 / 2)` along all rays near the negative axis, at angles
less than `π / 2`, exist and agree, and no series in `q` that converges in the unit disc has these
values.  So asymptotic expansions cannot be replaced by Borel sums in
`GukovManolescu.exists_series_hasExpExpansion`, whatever the rays.

* `FurtherNotions.BorelRay.exists_knot_forall_ray`: the knot, its Borel sums along all rays, and that no
  series has these values.
* `FurtherNotions.BorelRay.not_exists_series_ray`: the conjecture, as we read and formalise it, fails in Lean when every coefficient is to
  be the Borel sum along some ray or the mean of the sums along two rays.
-/

open Set
open scoped Manifold LaurentPolynomial

open ConjectureProofs.GukovManolescu Disproofs.GukovManolescu

namespace FurtherNotions.BorelRay

/-- **The Borel sums of a knot `5₂` along all rays agree and come from no series in `q`.**  The
knot has a large colour expansion with the polynomials `P`, no other ones.  At every `h < 0` the
series in `h` at `x ^ (1 / 2)` of the balanced expansion has one and the same Borel sum `S h` along
every ray at an angle less than `π / 2` to the negative axis, and no series in rational powers of
`q` with rational coefficients that converges in the unit disc takes the values `2 S h` at
`q = e ^ h` for all `h < 0` near `0`. -/
theorem exists_knot_forall_ray :
    ∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (Δ : ℤ[T;T⁻¹]) (P : ℕ → ℚ[T;T⁻¹]) (S : ℝ → ℝ),
      MelvinMorton.IsRozanskyExpansion K Δ P ∧
      (∀ P', MelvinMorton.IsRozanskyExpansion K Δ P' → P' = P) ∧
      (∀ h θ : ℝ, h < 0 → |θ| < Real.pi / 2 → PowerSeries.HasBorelSumAlong
        (PowerSeries.mk fun k => (GukovManolescu.boundaryCoeff Δ P k 1 : ℂ)) (h : ℂ) θ
        (S h : ℂ)) ∧
      ∀ f : HahnSeries ℚ ℚ, GukovManolescu.ConvergesInUnitDisc f → ∀ δ : ℝ, 0 < δ →
        ∃ h ∈ Ioo (-δ) 0, GukovManolescu.evalExp f h ≠ 2 * S h := by
  obtain ⟨K, Δ, P, hP, huniq, hcoeff⟩ := exists_mirror_boundaryCoeff
  have hm := sechMass_pos.ne'
  have hser : (PowerSeries.mk fun k => (GukovManolescu.boundaryCoeff Δ P k 1 : ℂ)) =
      PowerSeries.mk fun k : ℕ => ((-(1 / (4 * sechMass)) * ((k.factorial : ℝ)⁻¹ *
        ∫ t : ℝ, ((4 * t ^ 2 + 9) / 8) ^ k ∂sechMeasure) : ℝ) : ℂ) := by
    ext k
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, hcoeff]
    have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have h1 : ∫ t : ℝ, ((4 * t ^ 2 + 9) / 8) ^ k ∂sechMeasure =
        (-1) ^ k * ((abelValue (thetaPoly k) : ℝ) * (2 * sechMass) * k.factorial) := by
      rw [abelValue_thetaPoly_eq_integral k, ← mul_assoc, ← mul_pow]
      norm_num
    have h2 : ((-((-1) ^ k * abelValue (thetaPoly k)) / 2 : ℚ) : ℝ) = -(1 / (4 * sechMass)) *
        ((k.factorial : ℝ)⁻¹ * ∫ t : ℝ, ((4 * t ^ 2 + 9) / 8) ^ k ∂sechMeasure) := by
      rw [h1]
      push_cast
      field_simp
      ring
    rw [← h2]
    norm_cast
  refine ⟨K, Δ, P, fun h => -(1 / (4 * sechMass)) *
    ∫ t, Real.exp (h * mordellExponent t) ∂sechMeasure, hP, huniq, fun h θ hh hθ => ?_,
    fun f hf δ hδ => ?_⟩
  · rw [hser]
    exact hasBorelSumAlong_mordell _ hh hθ
  · by_contra hcon
    push Not at hcon
    refine not_forall_evalExp_eq hf (c := 2 * -(1 / (4 * sechMass))) (δ := δ) (by simp [hm]) hδ
      fun x hx => ?_
    rw [hcon x hx, mul_assoc]

/-- **No choice of rays works in our formal reading.**  The conjecture of Gukov and Manolescu, as we read and formalise it, fails in Lean when it asks that
half of each series `f_m` have at `q = e ^ h`, for `h < 0` near `0`, the mean of the Borel sums of
the coefficient of `x ^ (m / 2)` along two rays as its value; the rays may be equal, and may depend
on `m` and `h`. -/
theorem not_exists_series_ray :
    ¬ ∀ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      ∀ Δ : ℤ[T;T⁻¹], ∀ P : ℕ → ℚ[T;T⁻¹], MelvinMorton.IsRozanskyExpansion K Δ P →
        ∃ f : ℤ → HahnSeries ℚ ℚ, ∀ m : ℤ, Odd m → 0 < m →
          GukovManolescu.ConvergesInUnitDisc (f m) ∧
          ∃ δ : ℝ, 0 < δ ∧ ∀ h ∈ Ioo (-δ) 0, ∃ (θ θ' : ℝ) (s s' : ℂ),
            |θ| < Real.pi / 2 ∧ |θ'| < Real.pi / 2 ∧
            PowerSeries.HasBorelSumAlong
              (PowerSeries.mk fun k => (GukovManolescu.boundaryCoeff Δ P k m : ℂ)) (h : ℂ) θ s ∧
            PowerSeries.HasBorelSumAlong
              (PowerSeries.mk fun k => (GukovManolescu.boundaryCoeff Δ P k m : ℂ)) (h : ℂ) θ' s' ∧
            ((GukovManolescu.evalExp (f m) h / 2 : ℝ) : ℂ) = (s + s') / 2 := by
  intro hall
  obtain ⟨K, Δ, P, S, hP, -, hS, hno⟩ := exists_knot_forall_ray
  obtain ⟨f, hf⟩ := hall K Δ P hP
  obtain ⟨hconv, δ, hδ, h⟩ := hf 1 odd_one one_pos
  obtain ⟨x, hx, hne⟩ := hno (f 1) hconv δ hδ
  obtain ⟨θ, θ', s, s', hθ, hθ', hs, hs', he⟩ := h x hx
  rw [PowerSeries.LogLaplace.sum_unique hs (hS x θ hx.2 hθ),
    PowerSeries.LogLaplace.sum_unique hs' (hS x θ' hx.2 hθ'), ← Complex.ofReal_add] at he
  refine hne ?_
  have h2 : GukovManolescu.evalExp (f 1) x / 2 = (S x + S x) / 2 := by exact_mod_cast he
  linarith

end FurtherNotions.BorelRay

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
