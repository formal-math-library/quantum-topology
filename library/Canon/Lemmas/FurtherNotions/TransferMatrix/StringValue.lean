/-
The values of Baxter's polynomials of quantum affine sl(2) on the torus.
-/
import Canon.Lemmas.FurtherNotions.TransferMatrix.StringSum
import Canon.Lemmas.FurtherNotions.TransferMatrix.TorusPowers
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Values and degrees of Baxter's polynomials

The sum over the heights `n` of `[n r]_q q^{-rn} x^n` is a rational function of `x`.  With its
values as weights Baxter's polynomial of index `j` has degree `j`, off finitely many `x`.

## Main definitions

* `FurtherNotions.TransferMatrix.heightValue`: the rational function.

## Main statements

* `FurtherNotions.TransferMatrix.isTorusValue_heightWeight`: it is the value of the series.
* `FurtherNotions.TransferMatrix.natDegree_stringSum`: the degree.
-/

open Finset Polynomial QuantumGroup QuantumGroup.QuantumAffine

namespace FurtherNotions.TransferMatrix

variable (q : ℂˣ)

/-- The sum of `heightWeight` times powers of `x`. -/
noncomputable def heightValue (x : ℂ) (r : ℕ) : ℂ :=
  x ^ r / ((q : ℂ) ^ (r * r) * ∏ i ∈ range (r + 1), (1 - x / (q : ℂ) ^ (2 * i)))

variable {q}

/-- The recursion of the values. -/
theorem heightValue_succ (x : ℂ) (r : ℕ) : heightValue q x (r + 1) =
    x / (q : ℂ) ^ (2 * r + 1) * heightValue q x r / (1 - x / (q : ℂ) ^ (2 * r + 2)) := by
  rw [heightValue, heightValue, prod_range_succ _ (r + 1),
    show (r + 1) * (r + 1) = 2 * r + 1 + r * r by ring, pow_add _ (2 * r + 1), pow_succ' x,
    mul_add 2 r 1, mul_one]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The values at `x` and at `x / q^2`. -/
theorem heightValue_div (x : ℂ) (r : ℕ) : heightValue q x r / (1 - x / (q : ℂ) ^ (2 * r + 2)) =
    (q : ℂ) ^ (2 * r) * heightValue q (x / (q : ℂ) ^ 2) r / (1 - x) := by
  have h := q.ne_zero
  have h1 (i : ℕ) : x / (q : ℂ) ^ 2 / (q : ℂ) ^ (2 * i) = x / (q : ℂ) ^ (2 * (i + 1)) := by
    rw [div_div, ← pow_add]
    ring_nf
  have h2 := (prod_range_succ (fun i => 1 - x / (q : ℂ) ^ (2 * i)) (r + 1)).symm.trans
    (prod_range_succ' _ (r + 1))
  simp only [heightValue, h1]
  rw [mul_zero, pow_zero, div_one] at h2
  rw [div_div, mul_assoc ((q : ℂ) ^ (r * r)), show 2 * r + 2 = 2 * (r + 1) by ring, h2, div_pow,
    ← pow_mul]
  have h3 := pow_ne_zero (2 * r) h
  simp only [div_eq_mul_inv, mul_inv]
  field_simp

/-- The sum of the series of the `heightWeight`. -/
theorem mk_heightWeight_mul (a : ℂ) (r : ℕ) :
    PowerSeries.mk (fun n => a ^ n * heightWeight q r n) *
        ((∏ i ∈ range (r + 1), (1 - C (a / (q : ℂ) ^ (2 * i)) * X) : ℂ[X]) : PowerSeries ℂ) =
      ((C (a ^ r / (q : ℂ) ^ (r * r)) * X ^ r : ℂ[X]) : PowerSeries ℂ) := by
  induction r with
  | zero =>
    ext n
    obtain _ | n := n
    · simp [heightWeight_zero]
    · simp [heightWeight_zero, mul_sub, ← mul_assoc, PowerSeries.coeff_succ_mul_X,
        PowerSeries.coeff_one, pow_succ]
  | succ r ih =>
    have h : PowerSeries.mk (fun n => a ^ n * heightWeight q (r + 1) n) *
        ((1 - C (a / (q : ℂ) ^ (2 * (r + 1))) * X : ℂ[X]) : PowerSeries ℂ) =
          PowerSeries.C (a / (q : ℂ) ^ (2 * r + 1)) * PowerSeries.X *
            PowerSeries.mk (fun n => a ^ n * heightWeight q r n) := by
      ext n
      obtain _ | n := n
      · simp [heightWeight_succ_zero, mul_assoc]
      · rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X,
          Polynomial.coe_one, mul_sub, ← mul_assoc, map_sub, PowerSeries.coeff_succ_mul_X,
          mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
        simp [heightWeight_succ_succ]
        ring
    rw [prod_range_succ, mul_comm (∏ i ∈ range (r + 1), _), Polynomial.coe_mul, ← mul_assoc, h,
      mul_assoc, ih, show (r + 1) * (r + 1) = 2 * r + 1 + r * r by ring, pow_succ' a,
      pow_add _ (2 * r + 1), mul_div_mul_comm, C_mul, pow_succ']
    simp only [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow]
    ring

/-- The function is the value of the series. -/
theorem isTorusValue_heightWeight {I : Type} [Fintype I] {y : I → ℤ} (hy : y ≠ 0) {a : ℂ}
    {u : I → ℂˣ} {r : ℕ}
    (hu : ∀ i ≤ r, 1 - a * ((∏ i, u i ^ y i : ℂˣ) : ℂ) / (q : ℂ) ^ (2 * i) ≠ 0) :
    IsTorusValue (powers y fun n => a ^ n * heightWeight q r n) u
      (heightValue q (a * ((∏ i, u i ^ y i : ℂˣ) : ℂ)) r) := by
  have h : (∏ i ∈ range (r + 1), (1 - C (a / (q : ℂ) ^ (2 * i)) * X) : ℂ[X]).eval
      ((∏ i, u i ^ y i : ℂˣ) : ℂ) =
        ∏ i ∈ range (r + 1), (1 - a * ((∏ i, u i ^ y i : ℂˣ) : ℂ) / (q : ℂ) ^ (2 * i)) := by
    rw [eval_prod]
    refine prod_congr rfl fun i _ => ?_
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, div_mul_eq_mul_div]
  convert isTorusValue_powers hy (mk_heightWeight_mul a r) (u := u) ?_ using 1
  · rw [h, heightValue, ← div_div, mul_pow]
    simp only [eval_mul, eval_C, eval_pow, eval_X, div_mul_eq_mul_div]
  · rw [h]
    exact prod_ne_zero_iff.2 fun i hi => hu i (Nat.lt_succ_iff.1 (mem_range.1 hi))

variable {N : ℕ}

/-- The polynomial as a power series. -/
theorem coe_stringSum (j : ℕ) (g : ℕ → ℂ) :
    ((stringSum q N (X : ℂ[X]) j g : ℂ[X]) : PowerSeries ℂ) = stringSum q N PowerSeries.X j g := by
  rw [← coeToPowerSeries.ringHom_apply]
  simp only [stringSum, stringProd, smul_eq_C_mul, PowerSeries.smul_eq_C_mul, map_sum, map_prod,
    map_mul, map_sub, map_one, map_pow, coeToPowerSeries.ringHom_apply, coe_C, coe_X]

/-- The degree and the top coefficient of a product. -/
theorem stringProd_natDegree (k : ℕ) : (stringProd q (X : ℂ[X]) k).natDegree ≤ k ∧
    (stringProd q (X : ℂ[X]) k).coeff k = ∏ t ∈ range k, -(q : ℂ) ^ (2 * t) := by
  have h (t : ℕ) : (1 - (q : ℂ) ^ (2 * t) • X : ℂ[X]).natDegree ≤ 1 := by
    rw [← C_1, smul_eq_C_mul]
    compute_degree
  refine ⟨(natDegree_prod_le _ _).trans
    ((sum_le_card_nsmul _ _ 1 fun t _ => h t).trans (by simp)), ?_⟩
  have h1 := coeff_prod_of_natDegree_le (range k) (fun t => (1 - (q : ℂ) ^ (2 * t) • X : ℂ[X])) 1
    fun t _ => h t
  rw [card_range, mul_one] at h1
  rw [stringProd, h1]
  exact prod_congr rfl fun t _ => by simp [coeff_one]

variable (hq : ¬ IsOfFinOrder q)

/-- The top coefficient of a term. -/
theorem coeff_X_pow_mul_stringProd (r k : ℕ) :
    (X ^ r * stringProd q (X : ℂ[X]) k).coeff (r + k) = ∏ t ∈ range k, -(q : ℂ) ^ (2 * t) := by
  rw [add_comm, coeff_X_pow_mul, (stringProd_natDegree k).2]

include hq

/-- The recursion of the top coefficients of Baxter's polynomials. -/
theorem coeff_stringSum_succ {j : ℕ} (hj : j < N) {x : ℂ}
    (hx : ∀ i ≤ j + 1, 1 - x / (q : ℂ) ^ (2 * i) ≠ 0) :
    (stringSum q N X (j + 1) (heightValue q x)).coeff (j + 1) =
      -((q : ℂ) ^ (2 * j) * (1 - x * (q : ℂ) ^ (2 * N - 4 * j - 2 : ℤ)) / (1 - x)) *
        (stringSum q N X j (heightValue q (x / (q : ℂ) ^ 2))).coeff j := by
  have h := q.ne_zero
  rw [stringSum_succ_eq hq X hj, stringSum, finsetSum_coeff, finsetSum_coeff, mul_sum]
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 hr))
  have h1 := coeff_X_pow_mul_stringProd (q := q) r (k + 1)
  have h2 := coeff_X_pow_mul_stringProd (q := q) (r + 1) k
  have h3 := coeff_X_pow_mul_stringProd (q := q) r k
  rw [← add_assoc] at h1
  rw [add_right_comm] at h2
  rw [Nat.add_sub_cancel_left, coeff_smul, coeff_add, coeff_smul, coeff_smul, coeff_smul, h1, h2,
    h3, prod_range_succ]
  have h4 : 1 - x / (q : ℂ) ^ (2 * r + 2) ≠ 0 := hx (r + 1) (by omega)
  have h5 (B W e : ℂ) : -((q : ℂ) ^ (2 * (r + k)) * B / (1 - x)) *
      (W * heightValue q (x / (q : ℂ) ^ 2) r * e) =
        -((q : ℂ) ^ (2 * k) * B * W * e) *
          ((q : ℂ) ^ (2 * r) * heightValue q (x / (q : ℂ) ^ 2) r / (1 - x)) := by
    rw [mul_add 2, pow_add]
    ring
  simp only [smul_eq_mul]
  rw [h5, ← heightValue_div, heightValue_succ]
  push_cast
  simp only [zpow_sub₀ h, zpow_add₀ h, zpow_mul, zpow_natCast, zpow_ofNat, mul_add]
  generalize heightValue q x r = V
  generalize stringWeight q N (r + k) r = W
  generalize ∏ t ∈ range k, -(q : ℂ) ^ (2 * t) = e
  have h6 : (q : ℂ) ^ (2 * r + 2) - x ≠ 0 := fun h6 => h4 (by
    rw [← sub_eq_zero.1 h6, div_self (pow_ne_zero _ h), sub_self])
  field_simp
  ring

/-- **The degree of Baxter's polynomial** of index `j` is `j`. -/
theorem natDegree_stringSum {j : ℕ} (hj : j ≤ N) {x : ℂ}
    (hx : ∀ i ≤ j, 1 - x / (q : ℂ) ^ (2 * i) ≠ 0)
    (hx' : ∀ i < j, 1 - x * (q : ℂ) ^ (2 * N - 2 * j - 2 * i : ℤ) ≠ 0) :
    (stringSum q N (X : ℂ[X]) j (heightValue q x)).natDegree = j := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_sum_le_of_forall_le _ _ fun r hr => ?_) ?_
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 hr))
    rw [Nat.add_sub_cancel_left]
    exact (natDegree_smul_le _ _).trans (natDegree_mul_le_of_le (natDegree_X_pow_le r)
      (stringProd_natDegree k).1)
  · induction j generalizing x with
    | zero =>
      have := hx 0 le_rfl
      simpa [stringSum, stringWeight_zero hq, heightValue, stringProd] using this
    | succ j ih =>
      rw [coeff_stringSum_succ hq hj hx]
      have h := q.ne_zero
      refine mul_ne_zero (neg_ne_zero.2 (div_ne_zero (mul_ne_zero (pow_ne_zero _ h) ?_) ?_))
        (ih (by omega) (fun i hi => ?_) fun i hi => ?_)
      · have := hx' j (Nat.lt_succ_self j)
        convert this using 4
        push_cast
        ring
      · simpa using hx 0 (Nat.zero_le _)
      · have := hx (i + 1) (by omega)
        rwa [mul_add, pow_add, mul_comm, ← div_div] at this
      · have := hx' i (by omega)
        convert this using 2
        rw [div_mul_eq_mul_div, ← zpow_natCast (q : ℂ) 2, mul_div_assoc, ← zpow_sub₀ h]
        congr 2
        push_cast
        ring

end FurtherNotions.TransferMatrix
