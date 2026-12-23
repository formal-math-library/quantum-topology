/-
For one mirror image of the knot `5₂` the mean of the lateral Borel sums is a series in `q`.
-/
import Canon.Lemmas.GukovManolescu.SeriesUniqueness
import Canon.Lemmas.GukovManolescu.TwoPowerIntegral
import Canon.Lemmas.FurtherNotions.GukovManolescu.Proofs.LateralSums
import Canon.Lemmas.Disproofs.GukovManolescu.Proofs.MirrorKnot

/-!
# A knot whose series is the mean of two lateral Borel sums

For one mirror image of the knot `5₂` the coefficient at `x ^ (1 / 2)` of the large colour expansion
is a series in `h` whose Borel transform has singularities on the negative axis.  At every `h < 0`
the Borel sums along the rays on either side of this axis exist, and their mean is one half of the
partial theta series `-∑ (-1) ^ n q ^ (n (n + 1) / 2 - 1)` at `q = e ^ h`, the series `f₁` of the
knot.  For the other mirror image see `FurtherNotions.BorelRay.not_exists_series_ray`.

* `FurtherNotions.BorelRay.partialTheta`, `FurtherNotions.BorelRay.isTwoPowerIntegral_partialTheta`: the
  series; its coefficients are integers, as the conjecture of Gukov and Manolescu demands.
* `FurtherNotions.BorelRay.exists_knot_lateralBorelSum`: the knot, its lateral Borel sums, the series.
-/

open Filter Set
open scoped Manifold LaurentPolynomial Topology

open ConjectureProofs.GukovManolescu Disproofs.GukovManolescu

namespace FurtherNotions.BorelRay

/-- The exponents of the partial theta series increase. -/
theorem strictMono_thetaExponent : StrictMono fun n : ℕ => ((n * (n + 1) / 2 - 1 : ℚ)) :=
  strictMono_nat_of_lt_succ fun n => by
    push_cast
    have : (0 : ℚ) ≤ n := by positivity
    nlinarith

/-- The partial theta series `-∑ (-1) ^ n q ^ (n (n + 1) / 2 - 1)`. -/
noncomputable def partialTheta : HahnSeries ℚ ℚ :=
  HahnSeries.embDomain (OrderEmbedding.ofStrictMono _ strictMono_thetaExponent)
    { coeff := fun n : ℕ => -(-1) ^ n, isPWO_support' := Set.IsPWO.of_linearOrder _ }

/-- The coefficients of the partial theta series. -/
theorem coeff_partialTheta (n : ℕ) : partialTheta.coeff (n * (n + 1) / 2 - 1 : ℚ) = -(-1) ^ n :=
  HahnSeries.embDomain_coeff
    (f := OrderEmbedding.ofStrictMono (fun n : ℕ => (n * (n + 1) / 2 - 1 : ℚ))
      strictMono_thetaExponent)

/-- The partial theta series has no other terms. -/
theorem coeff_partialTheta_eq_zero {e : ℚ} (he : ∀ n : ℕ, (n * (n + 1) / 2 - 1 : ℚ) ≠ e) :
    partialTheta.coeff e = 0 :=
  HahnSeries.embDomain_of_notMem_range fun ⟨n, hn⟩ => he n hn

/-- The values of the partial theta series. -/
theorem hasSum_partialTheta {h : ℝ} (hh : h < 0) :
    HasSum (fun e : ℚ => (partialTheta.coeff e : ℝ) * Real.exp ((e : ℝ) * h))
      (∑' n : ℕ, -(-1) ^ n * Real.exp (h * (n * (n + 1) / 2 - 1))) ∧
    Summable fun n : ℕ => -(-1) ^ n * Real.exp (h * (n * (n + 1) / 2 - 1)) := by
  have hs : Summable fun n : ℕ => -(-1) ^ n * Real.exp (h * (n * (n + 1) / 2 - 1)) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => Real.exp (-h) * Real.exp h ^ n)
      ((summable_geometric_of_lt_one (Real.exp_pos h).le (Real.exp_lt_one_iff.2 hh)).mul_left _)
      fun n => ?_
    rw [norm_mul, norm_neg, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs,
      Real.abs_exp, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    have h1 : (n : ℝ) ≤ n * (n + 1) / 2 := by
      rcases n.eq_zero_or_pos with rfl | hn
      · simp
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
    nlinarith
  refine ⟨?_, hs⟩
  have h1 := (Function.Injective.hasSum_iff strictMono_thetaExponent.injective
    (f := fun e : ℚ => (partialTheta.coeff e : ℝ) * Real.exp ((e : ℝ) * h))
    (a := ∑' n : ℕ, -(-1) ^ n * Real.exp (h * (n * (n + 1) / 2 - 1)))
    fun e he => by rw [coeff_partialTheta_eq_zero fun n hn => he ⟨n, hn⟩]; simp).1
  refine h1 (hs.hasSum.congr_fun fun n => ?_)
  simp only [Function.comp_apply, coeff_partialTheta]
  push_cast
  rw [mul_comm h]

/-- The partial theta series converges in the unit disc. -/
theorem convergesInUnitDisc_partialTheta : GukovManolescu.ConvergesInUnitDisc partialTheta := by
  intro r hr
  have h := (hasSum_partialTheta (Real.log_neg hr.1 hr.2)).1.summable
  refine h.congr fun e => ?_
  rw [mul_comm (e : ℝ), Real.exp_mul, Real.exp_log hr.1]

/-- The partial theta series has integral coefficients. -/
theorem isTwoPowerIntegral_partialTheta : GukovManolescu.IsTwoPowerIntegral 0 0 partialTheta := by
  refine GukovManolescu.isTwoPowerIntegral_of_forall fun e he => ?_
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n * (n + 1) / 2 - 1 : ℚ) = e := by
    by_contra hcon
    push Not at hcon
    exact he (coeff_partialTheta_eq_zero hcon)
  refine ⟨⟨n * (n + 1) / 2 - 1, ?_⟩, ⟨-(-1) ^ n, ?_⟩⟩
  · have h2 : (2 : ℤ) ∣ n * (n + 1) := (Int.even_mul_succ_self n).two_dvd
    push_cast [Int.cast_div h2 (by norm_num : ((2 : ℤ) : ℚ) ≠ 0)]
    ring
  · rw [coeff_partialTheta]
    push_cast
    ring

/-- **For one mirror image of `5₂` the mean of the lateral Borel sums is a series in `q`.**  The
knot has a large colour expansion with the polynomials `P`, no other ones.  At every `h < 0` the
series in `h` at `x ^ (1 / 2)` of the balanced expansion has an upper and a lower lateral Borel sum,
and among the series in `q` that converge in the unit disc the partial theta series is the only one
of which one half has at `q = e ^ h`, for `h < 0` near `0`, the mean of the two sums as value. -/
theorem exists_knot_lateralBorelSum :
    ∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (Δ : ℤ[T;T⁻¹]) (P : ℕ → ℚ[T;T⁻¹]) (s s' : ℝ → ℂ),
      MelvinMorton.IsRozanskyExpansion K Δ P ∧
      (∀ P', MelvinMorton.IsRozanskyExpansion K Δ P' → P' = P) ∧
      (∀ h : ℝ, h < 0 →
        PowerSeries.HasUpperLateralBorelSum
          (PowerSeries.mk fun k => (GukovManolescu.boundaryCoeff Δ P k 1 : ℂ)) (h : ℂ) (s h) ∧
        PowerSeries.HasLowerLateralBorelSum
          (PowerSeries.mk fun k => (GukovManolescu.boundaryCoeff Δ P k 1 : ℂ)) (h : ℂ) (s' h)) ∧
      ∀ f : HahnSeries ℚ ℚ, GukovManolescu.ConvergesInUnitDisc f →
        ((∀ᶠ h in 𝓝[<] (0 : ℝ),
          ((GukovManolescu.evalExp f h / 2 : ℝ) : ℂ) = (s h + s' h) / 2) ↔ f = partialTheta) := by
  obtain ⟨K₀, hK₀⟩ := exists_isClosure_twistKnotWord
  obtain ⟨P, W, h0, -, hW, hev, hJ⟩ :=
    Recovers.exists_numerators_colourSeries (m := 2) twistKnotWord
      (ColoredJones.isCycleOn_of_isClosure _ K₀ hK₀).2
  have H := GukovManolescu.isRozanskyExpansion_of_isClosure hK₀ (Knot.Link.IsotopicB.refl _)
    h0 hW hev hJ
  set Δ := Burau.alexander (Braid.BraidGroup.mk (2 + 1) (FreeGroup.mk twistKnotWord)) with hΔ
  have hm := sechMass_pos.ne'
  have hser : (PowerSeries.mk fun k => (GukovManolescu.boundaryCoeff Δ P k 1 : ℂ)) =
      PowerSeries.mk fun k : ℕ => ((-(1 / (4 * sechMass)) * ((k.factorial : ℝ)⁻¹ *
        ∫ t : ℝ, (-((4 * t ^ 2 + 9) / 8)) ^ k ∂sechMeasure) : ℝ) : ℂ) := by
    ext k
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, boundaryCoeff_twistKnot hK₀ H.2.2.2.1]
    have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have h1 : ∫ t : ℝ, (-((4 * t ^ 2 + 9) / 8)) ^ k ∂sechMeasure =
        (abelValue (thetaPoly k) : ℝ) * (2 * sechMass) * k.factorial := by
      rw [abelValue_thetaPoly_eq_integral k, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
      exact neg_pow _ _
    have h2 : ((-abelValue (thetaPoly k) / 2 : ℚ) : ℝ) = -(1 / (4 * sechMass)) *
        ((k.factorial : ℝ)⁻¹ * ∫ t : ℝ, (-((4 * t ^ 2 + 9) / 8)) ^ k ∂sechMeasure) := by
      rw [h1]
      push_cast
      field_simp
      ring
    rw [← h2]
    norm_cast
  have hmass : -(1 / (4 * sechMass)) * sechMass = -1 / 4 := by field_simp
  refine ⟨K₀.toSphere, Δ, P, fun h => (-1 / 4 : ℝ) * lateralValue h (Real.pi / 8),
    fun h => (-1 / 4 : ℝ) * lateralValue h (-(Real.pi / 8)), H.2.2.2.1, H.2.2.2.2, fun h hh => ?_,
    fun f hf => ?_⟩
  · rw [hser, ← hmass]
    exact hasLateralBorelSum _ hh
  have hval : ∀ h : ℝ, h < 0 → ((GukovManolescu.evalExp partialTheta h / 2 : ℝ) : ℂ) =
      ((-1 / 4 : ℝ) * lateralValue h (Real.pi / 8) +
        (-1 / 4 : ℝ) * lateralValue h (-(Real.pi / 8))) / 2 := fun h hh => by
    obtain ⟨h1, h2⟩ := hasSum_partialTheta hh
    have h3 := (tendsto_sum_mean hh).const_mul ((-1 / 4 : ℝ) : ℂ)
    have h4 : Tendsto (fun N : ℕ => (((∑ n ∈ Finset.range N,
        -(-1) ^ n * Real.exp (h * (n * (n + 1) / 2 - 1))) / 2 : ℝ) : ℂ)) atTop
        (𝓝 ((GukovManolescu.evalExp partialTheta h / 2 : ℝ) : ℂ)) := by
      rw [GukovManolescu.evalExp_eq_tsum_exp, h1.tsum_eq]
      exact (Complex.continuous_ofReal.tendsto _).comp (h2.hasSum.tendsto_sum_nat.div_const 2)
    rw [← mul_add, mul_div_assoc]
    refine tendsto_nhds_unique h4 (h3.congr fun N => ?_)
    rw [Finset.sum_div, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  refine ⟨fun h => GukovManolescu.eq_of_evalExp_eq hf convergesInUnitDisc_partialTheta ?_,
    fun h => ?_⟩
  · filter_upwards [h, self_mem_nhdsWithin] with x hx hx0
    rw [← hval x hx0] at hx
    have h1 : GukovManolescu.evalExp f x / 2 = GukovManolescu.evalExp partialTheta x / 2 := by
      exact_mod_cast hx
    linarith
  · filter_upwards [self_mem_nhdsWithin] with x hx0
    rw [h]
    exact hval x hx0

end FurtherNotions.BorelRay
