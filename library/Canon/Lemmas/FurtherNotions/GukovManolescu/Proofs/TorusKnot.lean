/-
The series of a torus knot is the Borel sum of its expansion.
-/
import Canon.Lemmas.Braid.ClosedBraid.TorusKnot
import Canon.Lemmas.GukovManolescu.TorusExpansion
import Canon.Lemmas.FurtherNotions.GukovManolescu.ConvergentSum
import Canon.Lemmas.FurtherNotions.GukovManolescu.Proofs.LateralKnot

/-!
# The series of a torus knot as a Borel sum

The large colour expansion of the torus knot `T(a, b)` has at each power of `x ^ (1 / 2)` the
expansion in `h` of one monomial in `q`, which is its upper and its lower lateral Borel sum.  So
Borel summation recovers the series of the torus knot, and no other series in `q` has these values.

* `FurtherNotions.BorelRay.torusKnot_lateralBorelSum`: the sums and the series.
-/

open Filter
open scoped Manifold LaurentPolynomial Topology

open LaurentPolynomial GukovManolescu

namespace FurtherNotions.BorelRay

/-- **Borel summation gives the series of a torus knot.**  For coprime `a, b ≥ 2` and odd `m > 0`
the coefficient at `x ^ (m / 2)` of the balanced expansion of `T(a, b)` has at every `h` one half of
the monomial `torusCoeff b a m` at `q = e ^ h` as upper and as lower lateral Borel sum, and of the
series in `q` that converge in the unit disc this monomial alone has these values near `h = 0`. -/
theorem torusKnot_lateralBorelSum {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : Int.gcd (a : ℤ) (b : ℤ) = 1) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial (Knot.torusKnot a b hab).complement Δ)
    {P : ℕ → ℚ[T;T⁻¹]} (hP : MelvinMorton.IsRozanskyExpansion (Knot.torusKnot a b hab) Δ P)
    {m : ℤ} (hm : Odd m) (hm0 : 0 < m) :
    (∀ h : ℝ,
      PowerSeries.HasUpperLateralBorelSum (PowerSeries.mk fun k => (boundaryCoeff Δ P k m : ℂ)) h
        ((evalExp (torusCoeff b a m) h / 2 : ℝ) : ℂ) ∧
      PowerSeries.HasLowerLateralBorelSum (PowerSeries.mk fun k => (boundaryCoeff Δ P k m : ℂ)) h
        ((evalExp (torusCoeff b a m) h / 2 : ℝ) : ℂ)) ∧
    ∀ f : HahnSeries ℚ ℚ, ConvergesInUnitDisc f →
      ((∀ᶠ h in 𝓝[<] (0 : ℝ), evalExp f h / 2 = evalExp (torusCoeff b a m) h / 2) ↔
        f = torusCoeff b a m) := by
  obtain ⟨K₀, hK₀, hsph⟩ := Braid.exists_isClosure_torusBraid b a hb (by omega) hab
  have hiso : K₀.toSphere.IsotopicB (Knot.torusKnot a b hab) := by
    rw [hsph]
    exact Knot.Link.IsotopicB.refl _
  have hexp := (torusCoeff_isSeries hb ha (Nat.Coprime.symm (by
    simpa [Int.gcd_natCast_natCast] using hab)) (Knot.torusKnot a b hab) K₀ hK₀ hiso
      (isUnit_T 1).unit rfl Δ hΔ P hP).2.1 m
  have hanti : antisymmetrization (torusCoeff b a) m = (1 / 2 : ℚ) • torusCoeff b a m := by
    rw [antisymmetrization, if_pos ⟨hm, hm0⟩, if_neg fun h => by omega, sub_zero]
  have hval : ∀ h : ℝ, evalExp ((1 / 2 : ℚ) • torusCoeff b a m) h =
      evalExp (torusCoeff b a m) h / 2 := fun h => by
    rw [evalExp_eq_tsum_exp, evalExp_eq_tsum_exp, ← tsum_div_const]
    refine tsum_congr fun e => ?_
    rw [HahnSeries.coeff_smul, smul_eq_mul]
    push_cast
    ring
  have hfin : (torusCoeff b a m).support.Finite :=
    (Set.finite_singleton _).subset HahnSeries.support_single_subset
  have hconv : ConvergesInUnitDisc (torusCoeff b a m) := fun r _ =>
    summable_of_ne_finset_zero (s := hfin.toFinset) fun e he => by
      rw [show (torusCoeff b a m).coeff e = 0 by simpa using he, Rat.cast_zero, zero_mul]
  rw [hanti] at hexp
  refine ⟨fun h => ?_, fun f hf => ⟨fun h => eq_of_evalExp_eq hf hconv ?_, fun h => ?_⟩⟩
  · have h1 := hasLateralBorelSum_of_finite_support
      (hfin.subset fun e he h0 => he (by rw [HahnSeries.coeff_smul, h0, smul_zero])) hexp h
    rw [← ofReal_evalExp, hval] at h1
    simpa only [Complex.ofReal_ratCast] using h1
  · filter_upwards [h] with x hx
    linarith
  · exact Eventually.of_forall fun x => by rw [h]

end FurtherNotions.BorelRay
