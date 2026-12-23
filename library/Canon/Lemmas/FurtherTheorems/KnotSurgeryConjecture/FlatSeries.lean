import Canon.GukovManolescu.Expansion
import Canon.Lemmas.GukovManolescu.SeriesValue
import Canon.Lemmas.GukovManolescu.TwoPowerIntegral
import Canon.Lemmas.FurtherNotions.GukovManolescu.ThetaSeries

/-!
# A flat series with integer coefficients

The series `∑ (-1)^n q^{n²}`, `n` over the integers, is smaller than every power of `h` at `q = e^h`
as `h → 0` from below.  So an expansion at `q = 1` does not determine a series.

## Main results

* `FurtherTheorems.KnotSurgeryConjecture.hasExpExpansion_single_mul_flatSeries`
* `FurtherTheorems.KnotSurgeryConjecture.coeff_flatSeries`
* `FurtherTheorems.KnotSurgeryConjecture.operatorAction_mul_left`
-/

open Asymptotics Filter GukovManolescu FurtherNotions.GukovManolescu
open scoped Topology LaurentPolynomial

noncomputable section

namespace FurtherTheorems.KnotSurgeryConjecture

/-- The series `∑ (-1)^n q^{n²}`, written as `2 ∑ q^{4n²} - ∑ q^{n²}`. -/
def flatSeries : HahnSeries ℚ ℚ :=
  (2 : ℚ) • thetaSeries (four_pos (α := ℤ)) 0 0 + (-1 : ℚ) • thetaSeries (one_pos (α := ℤ)) 0 0

/-- The coefficients of the flat series. -/
theorem coeff_flatSeries (m : ℤ) : flatSeries.coeff m =
    2 * Nat.card {n : ℤ // 4 * n ^ 2 + 0 * n + 0 = m} -
      Nat.card {n : ℤ // 1 * n ^ 2 + 0 * n + 0 = m} := by
  rw [flatSeries, HahnSeries.coeff_add, HahnSeries.coeff_smul, HahnSeries.coeff_smul,
    coeff_thetaSeries, coeff_thetaSeries, smul_eq_mul, smul_eq_mul, neg_one_mul, sub_eq_add_neg]

/-- The constant term of the flat series is `1`. -/
theorem coeff_flatSeries_zero : flatSeries.coeff 0 = 1 := by
  have h : ∀ a : ℤ, a ≠ 0 → Nat.card {n : ℤ // a * n ^ 2 + 0 * n + 0 = 0} = 1 := fun a ha => by
    simp [ha]
  have h1 := coeff_flatSeries 0
  rw [h 4 four_ne_zero, h 1 one_ne_zero, Int.cast_zero] at h1
  norm_num [h1]

/-- The flat series has integer coefficients and exponents. -/
theorem isTwoPowerIntegral_flatSeries : IsTwoPowerIntegral 0 0 flatSeries := by
  refine isTwoPowerIntegral_of_forall fun e he => ?_
  have h : ∃ m : ℤ, e = m := by
    by_contra! h
    have h0 : ∀ {a : ℤ} (ha : 0 < a), (thetaSeries ha 0 0).coeff e = 0 := fun ha =>
      HahnSeries.embDomain_of_notMem_range fun ⟨m, hm⟩ => h m hm.symm
    exact he (by simp [flatSeries, h0])
  obtain ⟨m, rfl⟩ := h
  exact ⟨⟨m, (zero_add _).symm⟩, 2 * Nat.card {n : ℤ // 4 * n ^ 2 + 0 * n + 0 = m} -
    Nat.card {n : ℤ // 1 * n ^ 2 + 0 * n + 0 = m}, by rw [coeff_flatSeries]; push_cast; ring⟩

/-- A series in `q` that multiplies every coefficient comes out of an operator. -/
theorem operatorAction_mul_left (α : Polynomial (Polynomial ℚ[T;T⁻¹])) (g : HahnSeries ℚ ℚ)
    (φ : ℤ → HahnSeries ℚ ℚ) (k : ℤ) :
    operatorAction α (fun i => g * φ i) k = g * operatorAction α φ k := by
  rw [operatorAction, operatorAction, Polynomial.sum_def, Polynomial.sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.sum_def, Polynomial.sum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The flat series converges near `q = 1`. -/
theorem eventually_summable_flatSeries : ∀ᶠ h in 𝓝[<] (0 : ℝ), Summable fun e : ℚ =>
    (flatSeries.coeff e : ℝ) * Real.exp ((e : ℝ) * h) := by
  filter_upwards [eventually_summable_thetaSeries (four_pos (α := ℤ)) 0 0 2,
    eventually_summable_thetaSeries (one_pos (α := ℤ)) 0 0 (-1)] with h h1 h2
  exact (h1.add h2).congr fun e => by rw [flatSeries, HahnSeries.coeff_add, Rat.cast_add, add_mul]

/-- The flat series has the expansion `0`. -/
theorem hasExpExpansion_flatSeries : HasExpExpansion flatSeries 0 := by
  refine (hasExpExpansion_iff_isBigO 1 eventually_summable_flatSeries).2 fun n => ?_
  have h1 := isBigO_add (eventually_summable_thetaSeries (four_pos (α := ℤ)) 0 0 2)
    (eventually_summable_thetaSeries (one_pos (α := ℤ)) 0 0 (-1))
    (evalExp_smul_thetaSeries_isBigO (four_pos (α := ℤ)) 0 0 2)
    (evalExp_smul_thetaSeries_isBigO (one_pos (α := ℤ)) 0 0 (-1)) n
  have h2 : √(Real.pi / (4 : ℤ)) = √Real.pi / 2 := by
    rw [Int.cast_ofNat, Real.sqrt_div Real.pi_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two]
  refine h1.congr_left fun s => ?_
  simp only [flatSeries, h2, Pi.add_apply, Pi.zero_apply, Int.cast_one, div_one, Rat.cast_ofNat,
    Rat.cast_neg, Rat.cast_one, Int.cast_zero, zero_pow two_ne_zero, zero_div, sub_zero, neg_zero]
  have h3 : ∀ x y : ℝ, 2 * (√Real.pi / 2 * x / y) + -1 * (√Real.pi * x / y) = 0 := fun x y => by
    ring
  simp only [h3, add_zero]

/-- A monomial times the flat series has the expansion `0`. -/
theorem hasExpExpansion_single_mul_flatSeries (e c : ℚ) :
    HasExpExpansion (HahnSeries.single e c * flatSeries) 0 := by
  have h1 : ∀ h : ℝ, (fun i : ℚ => ((HahnSeries.single e c * flatSeries).coeff i : ℝ) *
      Real.exp ((i : ℝ) * h)) ∘ (Equiv.addRight e) =
        fun i => (c * Real.exp (e * h)) * ((flatSeries.coeff i : ℝ) * Real.exp ((i : ℝ) * h)) :=
    fun h => funext fun i => by
      rw [Function.comp_apply, Equiv.coe_addRight, HahnSeries.coeff_single_mul_add, Rat.cast_mul,
        Rat.cast_add, add_mul, Real.exp_add]
      ring
  refine ⟨?_, fun N => ?_⟩
  · filter_upwards [hasExpExpansion_flatSeries.1] with h hh
    rw [← (Equiv.addRight e).summable_iff, h1]
    exact hh.mul_left _
  · have h2 : Tendsto (fun h : ℝ => c * Real.exp (e * h)) (𝓝[<] 0) (𝓝 c) :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    refine ((h2.isBigO_one ℝ).mul (hasExpExpansion_flatSeries.2 N)).congr (fun h => ?_)
      fun h => one_mul _
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
    rw [evalExp_eq_tsum_exp, evalExp_eq_tsum_exp, ← tsum_mul_left,
      ← (Equiv.addRight e).tsum_eq fun i : ℚ =>
        ((HahnSeries.single e c * flatSeries).coeff i : ℝ) * Real.exp ((i : ℝ) * h)]
    exact tsum_congr fun i => (congrFun (h1 h) i).symm

end FurtherTheorems.KnotSurgeryConjecture
