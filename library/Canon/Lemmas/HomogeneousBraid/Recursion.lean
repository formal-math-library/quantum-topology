/-
Recursions of a series pass to the coefficients of its expansion at `z = 0`.
-/
import Canon.Lemmas.HomogeneousBraid.EulerLink
import Canon.Lemmas.HomogeneousBraid.TwoVariable

/-!
# Recursions pass to the expansion at `z = 0`

Let `W` be a series in `θ` and `ħ` whose coefficients of the powers of `ħ` are rational functions
of `z = e ^ (θ / 2)`, and let the coefficients of their expansions at `z = 0` come from Laurent
polynomials `h i` in `s = q ^ (1 / 2)` at `q = e ^ ħ`.  An operator
`∑ c x ^ l s ^ e y ^ k`, `x = z ^ 2`, `y : x ↦ q x`, that kills `W` at every large colour
`θ = n ħ` kills the series `∑ h i z ^ i` coefficient by coefficient.

* `HomogeneousBraid.applyOperator`: the operator applied to `W`.
* `HomogeneousBraid.evalColour_applyOperator`, `HomogeneousBraid.applyOperator_eq_zero`.
* `HomogeneousBraid.sum_shifted_eq`, `HomogeneousBraid.sum_shifted_eq_zero`: the coefficients
  satisfy the recursion.

Lemma-level file: no notion of the library is defined here.
-/

namespace HomogeneousBraid

open PowerSeries Finset

variable {α : Type*}

/-- The operator `∑ c x ^ l s ^ e y ^ k`, `s = q ^ (1 / 2)`, applied to a series in `θ` and `ħ`. -/
noncomputable def applyOperator (A : Finset α) (c : α → ℚ) (k l e : α → ℤ)
    (W : PowerSeries (PowerSeries ℚ)) : PowerSeries (PowerSeries ℚ) :=
  ∑ a ∈ A, PowerSeries.C (PowerSeries.C (c a) *
      expandAtExp (LaurentPolynomial.T (2 * l a))) * qPower ((e a : ℚ) / 2) * shiftColour (k a) W

/-- The value of the operator at the colour `n`. -/
theorem evalColour_applyOperator (A : Finset α) (c : α → ℚ) (k l e : α → ℤ)
    (W : PowerSeries (PowerSeries ℚ)) (n : ℚ) :
    evalColour n (applyOperator A c k l e W) =
      ∑ a ∈ A, PowerSeries.C (c a) *
        ((expUnitB ((l a : ℚ) * n + (e a : ℚ) / 2) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
          evalColour (n + k a) W := by
  rw [applyOperator, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, map_mul, evalColour_C, evalColour_qPower, evalColour_shiftColour, map_mul,
    ← one_mul (LaurentPolynomial.T (2 * l a)), ← map_one LaurentPolynomial.C,
    expandAtExp_C_mul_T, map_one, one_mul, coe_expUnit, rescale_rescale, expUnit_add, Units.val_mul,
    coe_expUnit ((l a : ℚ) * n)]
  have hC : rescale n (PowerSeries.C (c a)) = PowerSeries.C (c a) := by
    ext i
    rw [coeff_rescale, coeff_C]
    split_ifs with h <;> simp [h]
  rw [hC, show (2 * l a : ℤ) / (2 : ℚ) * n = (l a : ℚ) * n by push_cast; ring]
  ring

/-- An operator that kills the series at all large colours kills it. -/
theorem applyOperator_eq_zero (A : Finset α) (c : α → ℚ) (k l e : α → ℤ)
    (W : PowerSeries (PowerSeries ℚ)) {N₀ : ℕ}
    (h : ∀ n : ℕ, N₀ ≤ n → ∑ a ∈ A, PowerSeries.C (c a) *
      ((expUnitB ((l a : ℚ) * n + (e a : ℚ) / 2) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
        evalColour ((n : ℚ) + k a) W = 0) :
    applyOperator A c k l e W = 0 :=
  eq_zero_of_forall_evalColour _ fun n hn => by rw [evalColour_applyOperator, h n hn]

/-- **Recursions pass to the expansion at `z = 0`.**  If the operator sends `W` to `V` and the
expansions of `V` at `z = 0` come from `r i`, the coefficients satisfy the same recursion. -/
theorem sum_shifted_eq (A : Finset α) (c : α → ℚ) (k l e : α → ℤ)
    {Δ : LaurentPolynomial ℚ} (hΔ : Δ ≠ 0) (W V : PowerSeries (PowerSeries ℚ))
    (S S' : ℕ → LaurentSeries ℚ) (h r : ℤ → LaurentPolynomial ℚ)
    (hS : ∀ j, IsLinked Δ (coeff j W) (S j))
    (hcoef : ∀ j i, (S j).coeff i = coeff j (expandAtExp (h i)))
    (hS' : ∀ j, IsLinked Δ (coeff j V) (S' j))
    (hcoef' : ∀ j i, (S' j).coeff i = coeff j (expandAtExp (r i)))
    (hW : applyOperator A c k l e W = V) (i : ℤ) :
    ∑ a ∈ A, LaurentPolynomial.C (c a) *
      LaurentPolynomial.T (e a + k a * (i - 2 * l a)) * h (i - 2 * l a) = r i := by
  apply expandAtExp_injective
  ext J
  set T' : LaurentSeries ℚ := ∑ a ∈ A, ∑ u ∈ Finset.HasAntidiagonal.antidiagonal J,
    HahnSeries.C (c a * (((e a : ℚ) / 2) ^ u.1 / u.1.factorial)) *
      (expandAtZero (LaurentPolynomial.T (2 * l a)) * ∑ p ∈ range (u.2 + 1),
        HahnSeries.C ((k a : ℚ) ^ p / p.factorial) * eulerSeries^[p] (S (u.2 - p))) with hT'
  have hlink : IsLinked Δ (coeff J (applyOperator A c k l e W)) T' := by
    rw [applyOperator, map_sum]
    refine isLinked_sum A fun a _ => ?_
    rw [mul_assoc, coeff_C_mul, coeff_mul, Finset.mul_sum]
    refine isLinked_sum _ fun u _ => ?_
    have hterm : PowerSeries.C (c a) * expandAtExp (LaurentPolynomial.T (2 * l a)) *
          (coeff u.1 (qPower ((e a : ℚ) / 2)) * coeff u.2 (shiftColour (k a) W)) =
        PowerSeries.C (c a * (((e a : ℚ) / 2) ^ u.1 / u.1.factorial)) *
          (expandAtExp (LaurentPolynomial.T (2 * l a)) * ∑ p ∈ range (u.2 + 1),
            PowerSeries.C ((k a : ℚ) ^ p / p.factorial) *
              (derivative ℚ)^[p] (coeff (u.2 - p) W)) := by
      rw [qPower, PowerSeries.coeff_map, coeff_coe_expUnit, shiftColour, coeff_mk, map_mul]
      ring
    rw [hterm]
    exact ((isLinked_sum _ fun p _ => ((hS _).derivative_iterate p).const_mul _).mul_left _
      ).const_mul _
  rw [hW] at hlink
  have hsub := hlink.add ((hS' J).const_mul (-1))
  rw [map_neg, map_one, map_neg, map_one, neg_one_mul, neg_one_mul, add_neg_cancel,
    ← sub_eq_add_neg] at hsub
  have hzero := congrArg (fun x : LaurentSeries ℚ => x.coeff i) (sub_eq_zero.1 (hsub.eq_zero hΔ))
  rw [← hcoef']
  simp only [hT', HahnSeries.coeff_sum, HahnSeries.C_apply,
    HahnSeries.coeff_single_mul, sub_zero, expandAtZero_T, one_mul, coeff_eulerSeries_iterate,
    hcoef] at hzero
  rw [map_sum, map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) hzero
  have hexp : expandAtExp (LaurentPolynomial.C (c a) *
        LaurentPolynomial.T (e a + k a * (i - 2 * l a)) * h (i - 2 * l a)) =
      PowerSeries.C (c a) * (((expUnitB ((e a : ℚ) / 2) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
        (((expUnitB ((k a : ℚ) * (((i - 2 * l a : ℤ) : ℚ) / 2)) : (PowerSeries ℚ)ˣ) :
          PowerSeries ℚ) * expandAtExp (h (i - 2 * l a)))) := by
    rw [map_mul, expandAtExp_C_mul_T, show ((e a + k a * (i - 2 * l a) : ℤ) : ℚ) / 2 =
      (e a : ℚ) / 2 + (k a : ℚ) * (((i - 2 * l a : ℤ) : ℚ) / 2) by push_cast; ring, expUnit_add,
      Units.val_mul]
    ring
  rw [hexp, coeff_C_mul, coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [coeff_coe_expUnit, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_coe_expUnit, mul_pow]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- An operator that kills `W` kills the coefficients of its expansion at `z = 0`. -/
theorem sum_shifted_eq_zero (A : Finset α) (c : α → ℚ) (k l e : α → ℤ)
    {Δ : LaurentPolynomial ℚ} (hΔ : Δ ≠ 0) (W : PowerSeries (PowerSeries ℚ))
    (S : ℕ → LaurentSeries ℚ) (h : ℤ → LaurentPolynomial ℚ)
    (hS : ∀ j, IsLinked Δ (coeff j W) (S j))
    (hcoef : ∀ j i, (S j).coeff i = coeff j (expandAtExp (h i)))
    (hW : applyOperator A c k l e W = 0) (i : ℤ) :
    ∑ a ∈ A, LaurentPolynomial.C (c a) *
      LaurentPolynomial.T (e a + k a * (i - 2 * l a)) * h (i - 2 * l a) = 0 :=
  sum_shifted_eq A c k l e hΔ W 0 S 0 h 0 hS hcoef
    (fun j => by simpa using isLinked_zero) (fun j i => by simp) hW i

end HomogeneousBraid
