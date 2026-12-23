/-
Gukov–Manolescu coefficients that are Laurent polynomials.
-/
import Canon.GukovManolescu.Expansion
import Canon.GukovManolescu.QSeries
import Canon.Lemmas.GukovManolescu.Antisymmetrization
import Canon.Lemmas.GukovManolescu.SeriesValue
import Canon.Lemmas.GukovManolescu.TwoPowerIntegral
import Canon.Lemmas.HomogeneousBraid.Boundary
import Mathlib.Analysis.Complex.Exponential

/-!
# Finite series in `q`

A Laurent polynomial in `T = q ^ (1 / 2)` read in rational powers of `q` has at `q = e ^ h` the
Taylor expansion as its asymptotic expansion, and an integer Laurent polynomial in `q` lies in
`ℤ((q))`.  The balanced expansion of a function that is odd under `z ↦ z⁻¹` is the odd part of
its expansion at `0`.

* `GukovManolescu.finite_support_halfPowerSeries`: there are finitely many terms.
* `GukovManolescu.hasExpExpansion_halfPowerSeries`: the asymptotic expansion.
* `GukovManolescu.isTwoPowerIntegral_halfPowerSeries`: integrality.
* `GukovManolescu.boundaryCoeff_eq`: the balanced expansion from the expansion at `0`.

Lemma-level file: no notion of the library is defined here.
-/

open Filter Asymptotics HomogeneousBraid
open scoped Topology LaurentPolynomial

namespace GukovManolescu

/-- The asymptotic expansion of a monomial. -/
theorem hasExpExpansion_monomial (e a : ℚ) :
    HasExpExpansion (HahnSeries.single e a)
      fun k => ((a * e ^ k / (k.factorial : ℚ) : ℚ) : ℝ) := by
  classical
  have hsum : ∀ h : ℝ,
      Summable fun e' : ℚ => ((HahnSeries.single e a).coeff e' : ℝ) * Real.exp ((e' : ℝ) * h) :=
    fun h => summable_of_ne_finset_zero (s := {e}) fun e' he' => by
      simp [HahnSeries.coeff_single_of_ne (Finset.mem_singleton.not.1 he')]
  refine ⟨Eventually.of_forall hsum, fun N => ?_⟩
  have h1 := (Real.exp_sub_sum_range_isBigO_pow N).comp_tendsto
    (show Tendsto (fun h : ℝ => (e : ℝ) * h) (𝓝[<] 0) (𝓝 0) from
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (continuous_const_mul (e : ℝ)).tendsto 0))
  refine ((h1.const_mul_left (a : ℝ)).congr_left fun h => ?_).trans ?_
  · rw [evalExp_eq_tsum_exp,
      tsum_eq_single e fun e' he' => by simp [HahnSeries.coeff_single_of_ne he']]
    simp only [Function.comp_apply, HahnSeries.coeff_single_same, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  · simpa [Function.comp_def, mul_pow] using
      isBigO_const_mul_self ((e : ℝ) ^ N) (fun h : ℝ => h ^ N) (𝓝[<] 0)

/-- Asymptotic expansions add. -/
theorem HasExpExpansion.add {f g : HahnSeries ℚ ℚ} {a b : ℕ → ℝ} (hf : HasExpExpansion f a)
    (hg : HasExpExpansion g b) : HasExpExpansion (f + g) (a + b) := by
  refine ⟨?_, fun N => ((hf.2 N).add (hg.2 N)).congr' ?_ EventuallyEq.rfl⟩
  · filter_upwards [hf.1, hg.1] with h h1 h2
    simpa [add_mul] using h1.add h2
  · filter_upwards [hf.1, hg.1] with h h1 h2
    have : evalExp (f + g) h = evalExp f h + evalExp g h := by
      rw [evalExp_eq_tsum_exp, evalExp_eq_tsum_exp, evalExp_eq_tsum_exp, ← h1.tsum_add h2]
      refine tsum_congr fun e => ?_
      simp [add_mul]
    rw [this, ← add_sub_add_comm, ← Finset.sum_add_distrib]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun k _ => ?_)
    simp [add_mul]

/-- A monomial in `T` read in rational powers of `q`. -/
theorem halfPowerSeries_C_mul_T (a : ℚ) (k : ℤ) :
    halfPowerSeries (LaurentPolynomial.C a * LaurentPolynomial.T k) =
      HahnSeries.single ((k : ℚ) / 2) a := by
  induction k using Int.induction_on generalizing a with
  | zero => simp [halfPowerSeries, ← HahnSeries.C_apply, eq_ratCast]
  | succ i ih =>
    rw [LaurentPolynomial.T_add, ← mul_assoc, map_mul, ih, halfPowerSeries,
      LaurentPolynomial.eval₂_T, zpow_one]
    simp [HahnSeries.single_mul_single, add_div]
  | pred i ih =>
    rw [sub_eq_add_neg, LaurentPolynomial.T_add, ← mul_assoc, map_mul, ih, halfPowerSeries,
      LaurentPolynomial.eval₂_T, zpow_neg, zpow_one]
    simp [HahnSeries.single_mul_single, add_div, neg_div]

/-- A Laurent polynomial in `T` read in rational powers of `q` has finitely many terms. -/
theorem finite_support_halfPowerSeries (p : LaurentPolynomial ℚ) :
    (halfPowerSeries p).support.Finite := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact (hp.union hq).subset (HahnSeries.support_add_subset _ _)
  | C_mul_T k a =>
    rw [halfPowerSeries_C_mul_T]
    exact (Set.finite_singleton _).subset HahnSeries.support_single_subset

/-- The asymptotic expansion of a Laurent polynomial in `T` is its Taylor series at
`T = e ^ (h / 2)`. -/
theorem hasExpExpansion_halfPowerSeries (p : LaurentPolynomial ℚ) :
    HasExpExpansion (halfPowerSeries p)
      fun r => ((PowerSeries.coeff r (expandAtExp p) : ℚ) : ℝ) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    refine cast (congrArg _ (funext fun r => ?_)) (hp.add hq)
    simp only [Pi.add_apply, Rat.cast_add]
  | C_mul_T k a =>
    rw [halfPowerSeries_C_mul_T]
    refine cast (congrArg _ (funext fun r => ?_)) (hasExpExpansion_monomial ((k : ℚ) / 2) a)
    rw [expandAtExp_C_mul_T, PowerSeries.coeff_C_mul, PowerSeries.coeff_coe_expUnit]
    push_cast
    ring

/-- An integer Laurent polynomial in `q` lies in `ℤ((q))`. -/
theorem isTwoPowerIntegral_halfPowerSeries (p : LaurentPolynomial ℤ) :
    IsTwoPowerIntegral 0 0 (halfPowerSeries
      (doubleExponents (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) p))) := by
  refine isTwoPowerIntegral_of_forall ?_
  suffices h : ∀ e : ℚ, (∃ b : ℤ, (halfPowerSeries (doubleExponents
      (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) p))).coeff e = b) ∧
      ((∀ a : ℤ, e ≠ a) → (halfPowerSeries (doubleExponents
        (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) p))).coeff e = 0) by
    intro e he
    obtain ⟨⟨b, hb⟩, h0⟩ := h e
    refine ⟨?_, b, by rw [pow_zero, one_mul, hb]⟩
    by_contra hne
    simp only [not_exists, zero_add] at hne
    exact he (h0 hne)
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    intro e
    obtain ⟨⟨b, hb⟩, h0⟩ := hp e
    obtain ⟨⟨b', hb'⟩, h0'⟩ := hq e
    simp only [map_add, HahnSeries.coeff_add]
    exact ⟨⟨b + b', by rw [hb, hb', Int.cast_add]⟩, fun h => by rw [h0 h, h0' h, add_zero]⟩
  | C_mul_T k a =>
    intro e
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single,
      LaurentPolynomial.single_eq_C_mul_T, doubleExponents_C_mul_T, halfPowerSeries_C_mul_T,
      show ((2 * k : ℤ) : ℚ) / 2 = (k : ℚ) by push_cast; ring, HahnSeries.coeff_single]
    by_cases h : e = (k : ℚ)
    · exact ⟨⟨a, by simp [h]⟩, fun hne => absurd h (hne k)⟩
    · exact ⟨⟨0, by simp [h]⟩, fun _ => by simp [h]⟩

/-- The expansion at the origin is that at `z = 0`. -/
theorem expansionAtOrigin_eq_expandAtZero (p : LaurentPolynomial ℚ) :
    LaurentPolynomial.expansionAtOrigin p = expandAtZero p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T k a =>
    rw [expandAtZero_C_mul_T, LaurentPolynomial.expansionAtOrigin,
      LaurentPolynomial.eval₂_C_mul_T, HahnSeries.C_apply]
    have h : ∀ k : ℤ, ((Units.mk0 (HahnSeries.single (1 : ℤ) (1 : ℚ)) (by simp)) ^ k :
        (LaurentSeries ℚ)ˣ) = (HahnSeries.single k (1 : ℚ) : LaurentSeries ℚ) := by
      intro k
      induction k using Int.induction_on with
      | zero => simp
      | succ i ih => simp [zpow_add_one, HahnSeries.single_mul_single]
      | pred i ih =>
        rw [zpow_sub_one, Units.val_mul, ih]
        simp [sub_eq_add_neg, HahnSeries.single_mul_single]
    rw [h, HahnSeries.single_mul_single, zero_add, mul_one]

/-- Inverting `z` commutes with `x = z ^ 2`. -/
theorem invert_doubleExponents (p : LaurentPolynomial ℚ) :
    LaurentPolynomial.invert (doubleExponents p) = doubleExponents (LaurentPolynomial.invert p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T k a =>
    rw [doubleExponents_C_mul_T, map_mul, map_mul, LaurentPolynomial.invert_C,
      LaurentPolynomial.invert_T, LaurentPolynomial.invert_T, doubleExponents_C_mul_T, mul_neg]

/-- The balanced expansion from the expansion at `0`. -/
theorem boundaryCoeff_eq {Δ : ℤ[T;T⁻¹]} {P : ℕ → ℚ[T;T⁻¹]}
    (hΔ : LaurentPolynomial.invert (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ) =
      AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ)
    (hΔ0 : doubleExponents (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ) ≠ 0)
    {r : ℕ} (hP : LaurentPolynomial.invert (P r) = P r) {S : LaurentSeries ℚ}
    (hS : S * expandAtZero (doubleExponents
        (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ)) ^ (2 * r + 1) =
      expandAtZero ((LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) * doubleExponents (P r)))
    (k : ℤ) : boundaryCoeff Δ P r k = (S.coeff k - S.coeff (-k)) / 2 := by
  have h2 : ∀ p : ℤ[T;T⁻¹],
      LaurentPolynomial.eval₂ ((LaurentPolynomial.C : ℚ →+* ℚ[T;T⁻¹]).comp (Int.castRingHom ℚ))
        (LaurentPolynomial.isUnit_T 2).unit p =
      doubleExponents (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) p) := by
    intro p
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | C_mul_T j a =>
      rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single,
        LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.single_eq_C_mul_T, doubleExponents,
        LaurentPolynomial.eval₂_C_mul_T, LaurentPolynomial.eval₂_C_mul_T]
      rfl
  set D := expandAtZero (doubleExponents
    (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ)) ^ (2 * r + 1) with hD
  have hD0 : D ≠ 0 := pow_ne_zero _ ((map_ne_zero_iff _ expandAtZero_injective).mpr hΔ0)
  rw [boundaryCoeff, h2, show LaurentPolynomial.eval₂ LaurentPolynomial.C
      (LaurentPolynomial.isUnit_T 2).unit (P r) = doubleExponents (P r) from rfl,
    LaurentPolynomial.balancedExpansion, map_mul LaurentPolynomial.invert, map_pow
      LaurentPolynomial.invert, map_sub LaurentPolynomial.invert, LaurentPolynomial.invert_T,
    LaurentPolynomial.invert_T, invert_doubleExponents, invert_doubleExponents, hP, hΔ, neg_neg,
    show (LaurentPolynomial.T (-1) - LaurentPolynomial.T 1 : ℚ[T;T⁻¹]) * doubleExponents (P r) =
      -((LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) * doubleExponents (P r)) by ring]
  simp only [expansionAtOrigin_eq_expandAtZero, map_neg, map_pow]
  rw [← hS, ← hD, show -(S * D) / D = -S by rw [← neg_mul, mul_div_cancel_right₀ _ hD0],
    mul_div_cancel_right₀ _ hD0, HahnSeries.coeff_neg]
  ring

end GukovManolescu
