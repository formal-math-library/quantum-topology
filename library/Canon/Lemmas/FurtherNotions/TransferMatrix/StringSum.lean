/-
Baxter's polynomials on a string of quantum affine sl(2).
-/
import Canon.Lemmas.FurtherTheory.QuantumSixJ.Factorial
import Canon.Lemmas.FurtherNotions.TransferMatrix.LadderSlTwo
import Canon.Lemmas.QuantumAffine.WeightStrings

/-!
# Baxter's polynomials of a string

The eigenvalues of the quasi-R-matrix on the module `W_{N,q^{1-2N}}` of `sl(2)` are sums over
`0 ≤ r ≤ j` of a weight, a function of the height in `R^+_{1,1}` and the polynomial
`z^r (1 - z) (1 - q^2 z) ⋯ (1 - q^{2(j-r-1)} z)`.

## Main definitions

* `FurtherNotions.TransferMatrix.stringWeight`, `heightWeight`: the weights.
* `FurtherNotions.TransferMatrix.stringSum`, `stringSumNext`: the sums.

## Main statements

* `FurtherNotions.TransferMatrix.stringSumNext_succ`, `stringSum_succ`: the recursion in `j`.
-/

open Finset QuantumGroup

namespace FurtherNotions.TransferMatrix

variable (q : ℂˣ) (N : ℕ)

/-- The weight of `z^r` in the sum of index `j`. -/
noncomputable def stringWeight (j r : ℕ) : ℂ :=
  ((q : ℂ) - (q : ℂ)⁻¹) ^ r * (qFactorial q (N - j + r) / qFactorial q (N - j)) *
    qBinomial q j r * ((q : ℂ) ^ (r * N) / (q : ℂ) ^ (r * (r + 1) / 2))

/-- The function of the height `n`. -/
noncomputable def heightWeight (r n : ℕ) : ℂ :=
  qBinomial q n r / (q : ℂ) ^ (r * n)

variable {q N}

/-- For `r = 0` the function is `1`. -/
theorem heightWeight_zero (n : ℕ) : heightWeight q 0 n = 1 := by simp [heightWeight]

/-- The function vanishes at `0` for `r > 0`. -/
theorem heightWeight_succ_zero (r : ℕ) : heightWeight q (r + 1) 0 = 0 := by simp [heightWeight]

/-- The recursion in the height. -/
theorem heightWeight_succ_succ (r n : ℕ) : heightWeight q (r + 1) (n + 1) =
    heightWeight q (r + 1) n / (q : ℂ) ^ (2 * r + 2) +
      heightWeight q r n / (q : ℂ) ^ (2 * r + 1) := by
  have h := q.ne_zero
  rw [heightWeight, heightWeight, heightWeight, qBinomial_succ_succ]
  simp only [Units.val_zpow_eq_zpow_val, neg_add_rev, zpow_add₀ h, zpow_sub₀ h, zpow_neg, zpow_one,
    zpow_natCast, Int.reduceNeg]
  field_simp
  ring

/-- The absorption rule of Gaussian binomials. -/
theorem qInt_mul_qBinomial_succ_succ (n r : ℕ) :
    qInt q (r + 1) * qBinomial q (n + 1) (r + 1) = qInt q (n + 1) * qBinomial q n r := by
  have h1 := qInt_mul_qBinomial_succ q n r
  have h2 := qInt_add' q (n - r) (r + 1)
  rw [show (n - r + (r + 1) : ℤ) = n + 1 by ring] at h2
  rw [qBinomial_succ_succ, h2]
  linear_combination ((q ^ (-((r : ℤ) + 1)) : ℂˣ) : ℂ) * h1

/-- The weights vanish for `r > j`. -/
theorem stringWeight_of_lt {j r : ℕ} (h : j < r) : stringWeight q N j r = 0 := by
  simp [stringWeight, qBinomial_eq_zero_of_lt q h]

/-- The step of the triangular numbers. -/
theorem triangle_succ (r : ℕ) : (r + 1) * (r + 1 + 1) / 2 = r * (r + 1) / 2 + (r + 1) := by
  rw [show (r + 1) * (r + 1 + 1) = r * (r + 1) + 2 * (r + 1) by ring,
    Nat.add_mul_div_left _ _ two_pos]

variable (hq : ¬ IsOfFinOrder q)

include hq

/-- Quantum factorials do not vanish. -/
theorem qFactorial_ne_zero (n : ℕ) : qFactorial q n ≠ 0 :=
  FurtherTheory.QuantumSixJ.qFactorial_ne_zero
    (fun _ h => _root_.QuantumAffine.qInt_ne_zero hq (Nat.cast_ne_zero.2 h)) n

/-- The weight at `r = 0` is `1`. -/
theorem stringWeight_zero (j : ℕ) : stringWeight q N j 0 = 1 := by
  simp [stringWeight, qFactorial_ne_zero hq]

/-- The step of both indices. -/
theorem stringWeight_succ_succ {j : ℕ} (hj : j < N) (r : ℕ) :
    stringWeight q N (j + 1) (r + 1) * (qInt q (r + 1) * (q : ℂ) ^ (r + 1)) =
      (q : ℂ) ^ N * ((q : ℂ) - (q : ℂ)⁻¹) * (qInt q (j + 1) * qInt q (N - j)) *
        stringWeight q N j r := by
  have h := q.ne_zero
  have h1 := qInt_mul_qBinomial_succ_succ (q := q) j r
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_lt hj
  have h2 : ((j + M + 1 : ℕ) - j : ℤ) = M + 1 := by push_cast; ring
  have h3 := qFactorial_ne_zero hq M
  have h4 : qInt q (M + 1) ≠ 0 := _root_.QuantumAffine.qInt_ne_zero hq (by omega)
  rw [stringWeight, stringWeight, h2, triangle_succ, pow_add _ (r * (r + 1) / 2), add_mul, one_mul,
    pow_add,
    show j + M + 1 - (j + 1) = M by omega, show j + M + 1 - j = M + 1 by omega,
    show M + (r + 1) = M + 1 + r by ring, qFactorial_succ _ M]
  generalize (q : ℂ) - (q : ℂ)⁻¹ = c
  field_simp
  linear_combination
    (c ^ (r + 1) * qFactorial q (M + 1 + r) * (q : ℂ) ^ ((r + 1) * (j + M + 1))) * h1

/-- The step of the second index. -/
theorem qInt_mul_stringWeight_succ {j : ℕ} (hj : j ≤ N) (r : ℕ) :
    qInt q (r + 1) * (q : ℂ) ^ (r + 1) * stringWeight q N j (r + 1) =
      (q : ℂ) ^ N * ((q : ℂ) - (q : ℂ)⁻¹) * (qInt q (N - j + (r + 1)) * qInt q (j - r)) *
        stringWeight q N j r := by
  have h := q.ne_zero
  have h1 := qInt_mul_qBinomial_succ q j r
  have h2 := qFactorial_ne_zero hq (N - j)
  have h3 : (N - j + (r + 1) : ℤ) = ((N - j + r : ℕ) : ℤ) + 1 := by push_cast [hj]; ring
  rw [stringWeight, stringWeight, h3, triangle_succ, pow_add _ (r * (r + 1) / 2), add_mul, one_mul,
    pow_add _ (r * N), ← add_assoc, qFactorial_succ]
  generalize (q : ℂ) - (q : ℂ)⁻¹ = c
  field_simp
  linear_combination (c ^ (r + 1) * qFactorial q (N - j + r) * qInt q ((N - j + r : ℕ) + 1)) * h1

/-- Pascal's rule of the weights. -/
theorem stringWeight_pascal {j : ℕ} (hj : j < N) (r : ℕ) :
    stringWeight q N (j + 1) (r + 1) = stringWeight q N j (r + 1) +
      ((q : ℂ) ^ (2 * N - 2 * j - 1 : ℤ) - (q : ℂ) ^ (2 * j - 1 - 2 * r : ℤ)) *
        stringWeight q N j r := by
  have h := q.ne_zero
  have hc := _root_.QuantumAffine.sub_inv_ne_zero_of_not_isOfFinOrder hq
  have h1 := stringWeight_succ_succ hq hj r
  have h2 := qInt_mul_stringWeight_succ hq hj.le r
  have h3 : qInt q (r + 1) ≠ 0 := _root_.QuantumAffine.qInt_ne_zero hq (by omega)
  refine mul_left_cancel₀ (mul_ne_zero h3 (pow_ne_zero (r + 1) h)) ?_
  rw [mul_comm, h1, mul_add, h2]
  suffices hs : (q : ℂ) ^ N * ((q : ℂ) - (q : ℂ)⁻¹) * (qInt q (j + 1) * qInt q (N - j)) =
      (q : ℂ) ^ N * ((q : ℂ) - (q : ℂ)⁻¹) * (qInt q (N - j + (r + 1)) * qInt q (j - r)) +
        qInt q (r + 1) * (q : ℂ) ^ (r + 1) *
          ((q : ℂ) ^ (2 * N - 2 * j - 1 : ℤ) - (q : ℂ) ^ (2 * j - 1 - 2 * r : ℤ)) by
    rw [hs]
    ring
  simp only [qInt_eq_div q hc, neg_sub, neg_add_rev, zpow_add₀ h, zpow_sub₀ h, zpow_neg,
    zpow_natCast, zpow_mul, zpow_ofNat]
  field_simp
  ring

omit hq

section sum

variable {R : Type*} [CommRing R] [Algebra ℂ R] (z : R)

variable (q) in
/-- The product `(1 - z) (1 - q^2 z) ⋯ (1 - q^{2(k-1)} z)`. -/
noncomputable def stringProd (k : ℕ) : R := ∏ t ∈ range k, (1 - (q : ℂ) ^ (2 * t) • z)

variable (q N) in
/-- The sum of index `j`, with a function `g` of `r`. -/
noncomputable def stringSum (j : ℕ) (g : ℕ → ℂ) : R :=
  ∑ r ∈ range (j + 1), (stringWeight q N j r * g r) • (z ^ r * stringProd q z (j - r))

variable (q N) in
/-- The sum of index `j` for the leg from `w_{j-1}` to `w_j`. -/
noncomputable def stringSumNext (j : ℕ) (g : ℕ → ℂ) : R :=
  -∑ r ∈ range j, ((q : ℂ) ^ (1 - N : ℤ) * stringWeight q N j (r + 1) * g r) •
    (z ^ r * stringProd q z (j - 1 - r))

/-- One more factor. -/
theorem mul_stringProd_succ (r k : ℕ) : z ^ r * stringProd q z (k + 1) =
    z ^ r * stringProd q z k - (q : ℂ) ^ (2 * k) • (z ^ (r + 1) * stringProd q z k) := by
  rw [stringProd, prod_range_succ, ← stringProd, Algebra.smul_def, Algebra.smul_def]
  ring

include hq

/-- The recursion that comes from `e_1`. -/
theorem stringSumNext_succ {j : ℕ} (hj : j < N) (n : ℕ) :
    stringSumNext q N z (j + 1) (heightWeight q · n) =
      stringSumNext q N z j (heightWeight q · n) +
        (q : ℂ) ^ (2 * j - N : ℤ) • stringSum q N z j (heightWeight q · (n + 1)) -
          (q : ℂ) ^ (N - 2 * j : ℤ) • stringSum q N z j (heightWeight q · n) := by
  have h := q.ne_zero
  have h0 : stringWeight q N j (j + 1) = 0 := stringWeight_of_lt (Nat.lt_succ_self j)
  have h1 : stringSum q N z j (heightWeight q · (n + 1)) = ∑ r ∈ range (j + 1),
      ((stringWeight q N j r * (heightWeight q r n / (q : ℂ) ^ (2 * r))) •
          (z ^ r * stringProd q z (j - r)) +
        (stringWeight q N j (r + 1) * (heightWeight q r n / (q : ℂ) ^ (2 * r + 1))) •
          (z ^ (r + 1) * stringProd q z (j - 1 - r))) := by
    rw [sum_add_distrib, sum_range_succ',
      sum_range_succ (fun r => (stringWeight q N j (r + 1) * _) • _), h0, stringSum,
      sum_range_succ']
    simp only [heightWeight_zero, zero_mul, zero_smul, add_zero, mul_zero, pow_zero, div_one]
    rw [add_right_comm, ← sum_add_distrib]
    refine congrArg (· + _) (sum_congr rfl fun r _ => ?_)
    rw [heightWeight_succ_succ, Nat.sub_sub, add_comm 1, mul_add, add_smul, mul_add 2, mul_one]
  have h2 : stringSumNext q N z j (heightWeight q · n) = -∑ r ∈ range (j + 1),
      ((q : ℂ) ^ (1 - N : ℤ) * stringWeight q N j (r + 1) * heightWeight q r n) •
        (z ^ r * stringProd q z (j - 1 - r)) := by
    rw [sum_range_succ, h0]
    simp [stringSumNext]
  rw [h1, h2, stringSumNext, stringSum, smul_sum, smul_sum, ← sum_neg_distrib, ← sum_neg_distrib,
    ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun r hr => ?_
  rw [stringWeight_pascal hq hj, Nat.add_sub_cancel]
  obtain hr | rfl := Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (mem_range.1 hr))
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hr
    rw [show r + k + 1 - r = k + 1 by omega, show r + k + 1 - 1 - r = k by omega,
      mul_stringProd_succ]
    push_cast
    simp only [zpow_sub₀ h, zpow_add₀ h, zpow_mul, zpow_natCast, zpow_ofNat, mul_add]
    match_scalars <;> field_simp <;> ring
  · rw [h0]
    simp only [zpow_sub₀ h, zpow_mul, zpow_natCast, zpow_ofNat, mul_add]
    match_scalars <;> field_simp <;> ring

/-- Pascal's rule of the sums. -/
theorem stringSum_succ_eq {j : ℕ} (hj : j < N) (g : ℕ → ℂ) :
    stringSum q N z (j + 1) g = ∑ r ∈ range (j + 1), stringWeight q N j r •
      (g r • (z ^ r * stringProd q z (j - r + 1)) +
        (((q : ℂ) ^ (2 * N - 2 * j - 1 : ℤ) - (q : ℂ) ^ (2 * j - 1 - 2 * r : ℤ)) * g (r + 1)) •
          (z ^ (r + 1) * stringProd q z (j - r))) := by
  have h : ∑ r ∈ range (j + 1), (stringWeight q N j r * g r) •
      (z ^ r * stringProd q z (j - r + 1)) = ∑ r ∈ range (j + 1 + 1),
        (stringWeight q N j r * g r) • (z ^ r * stringProd q z (j + 1 - r)) := by
    rw [sum_range_succ _ (j + 1), stringWeight_of_lt (Nat.lt_succ_self j), zero_mul, zero_smul,
      add_zero]
    refine sum_congr rfl fun r hr => ?_
    rw [Nat.sub_add_comm (Nat.lt_succ_iff.1 (mem_range.1 hr))]
  simp only [smul_add, sum_add_distrib, smul_smul]
  rw [h, stringSum, sum_range_succ' _ (j + 1), sum_range_succ' _ (j + 1), add_right_comm,
    ← sum_add_distrib, stringWeight_zero hq, stringWeight_zero hq]
  refine congrArg (· + _) (sum_congr rfl fun r _ => ?_)
  rw [stringWeight_pascal hq hj, Nat.add_sub_add_right]
  module

/-- The value of `e_0 e_1` at the height `n`. -/
theorem stepValue_mul_heightWeight (r n : ℕ) :
    stepValue q n * heightWeight q r n * ((q : ℂ) - (q : ℂ)⁻¹) =
      qInt q (r + 1) * (q : ℂ) ^ (r + 1) * heightWeight q (r + 1) (n + 1) := by
  have h := q.ne_zero
  have hc := _root_.QuantumAffine.sub_inv_ne_zero_of_not_isOfFinOrder hq
  have h1 := qInt_mul_qBinomial_succ_succ (q := q) n r
  have h2 : stepValue q n * ((q : ℂ) - (q : ℂ)⁻¹) = qInt q (n + 1) / (q : ℂ) ^ n := by
    rw [qInt_eq_div q hc, stepValue]
    simp only [Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, neg_add_rev, zpow_add₀ h,
      zpow_sub₀ h, zpow_neg, zpow_natCast, zpow_mul, zpow_ofNat, Int.reduceNeg]
    field_simp
    ring
  rw [mul_right_comm, h2, heightWeight, heightWeight]
  field_simp
  linear_combination -(q : ℂ) ^ ((r + 1) * (n + 1)) * h1

/-- The sum for the neighbour, times `e_0 e_1`. -/
theorem stepValue_smul_stringSumNext {j : ℕ} (hj : j < N) (n : ℕ) :
    stepValue q n • stringSumNext q N z (j + 1) (heightWeight q · n) =
      -((q : ℂ) * (qInt q (j + 1) * qInt q (N - j))) • ∑ r ∈ range (j + 1),
        (stringWeight q N j r * heightWeight q (r + 1) (n + 1)) •
          (z ^ r * stringProd q z (j - r)) := by
  have h := q.ne_zero
  have hc := _root_.QuantumAffine.sub_inv_ne_zero_of_not_isOfFinOrder hq
  rw [stringSumNext, smul_neg, neg_smul, smul_sum, smul_sum]
  refine congrArg _ (sum_congr rfl fun r _ => ?_)
  rw [smul_smul, smul_smul, Nat.add_sub_cancel]
  refine congrArg (· • _) (mul_right_cancel₀ hc ?_)
  have h1 := stringWeight_succ_succ hq hj r
  have h2 := stepValue_mul_heightWeight hq r n
  have h3 : (q : ℂ) ^ (1 - N : ℤ) * (q : ℂ) ^ N = q := by
    rw [zpow_sub₀ h, zpow_one, zpow_natCast, div_mul_cancel₀ _ (pow_ne_zero N h)]
  linear_combination (q : ℂ) ^ (1 - N : ℤ) * stringWeight q N (j + 1) (r + 1) * h2 +
    (q : ℂ) ^ (1 - N : ℤ) * heightWeight q (r + 1) (n + 1) * h1 +
    ((q : ℂ) - (q : ℂ)⁻¹) * (qInt q (j + 1) * qInt q (N - j)) * stringWeight q N j r *
      heightWeight q (r + 1) (n + 1) * h3

/-- The recursion that comes from `e_0`. -/
theorem stringSum_succ {j : ℕ} (hj : j < N) (n : ℕ) :
    (qInt q (j + 1) * qInt q (N - j) * (q : ℂ) ^ (2 - N : ℤ)) •
        stringSum q N z (j + 1) (heightWeight q · n) =
      (qInt q (j + 1) * qInt q (N - j) * (q : ℂ) ^ (2 - N : ℤ)) •
          stringSum q N z j (heightWeight q · n) +
        z * ((q : ℂ) ^ (2 * (j + 1) - N : ℤ) •
            stepValue q n • stringSumNext q N z (j + 1) (heightWeight q · n) -
          (q : ℂ) ^ (N - 2 * j : ℤ) •
            stepValue q (n - 1) • stringSumNext q N z (j + 1) (heightWeight q · (n - 1))) := by
  have h := q.ne_zero
  have h1 : stepValue q (n - 1) • stringSumNext q N z (j + 1) (heightWeight q · (n - 1)) =
      -((q : ℂ) * (qInt q (j + 1) * qInt q (N - j))) • ∑ r ∈ range (j + 1),
        (stringWeight q N j r * heightWeight q (r + 1) n) • (z ^ r * stringProd q z (j - r)) := by
    obtain _ | n := n
    · simp [stepValue, heightWeight_succ_zero]
    · rw [← stepValue_smul_stringSumNext hq z hj, Nat.add_sub_cancel, Nat.cast_succ,
        add_sub_cancel_right]
  rw [h1, stepValue_smul_stringSumNext hq z hj, stringSum_succ_eq hq z hj, stringSum, smul_sum,
    smul_sum, smul_sum, smul_sum, smul_sum, smul_sum, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 hr))
  rw [heightWeight_succ_succ, Nat.add_sub_cancel_left, mul_stringProd_succ, mul_sub]
  simp only [mul_smul_comm, ← mul_assoc, ← pow_succ']
  push_cast
  simp only [zpow_sub₀ h, zpow_add₀ h, zpow_mul, zpow_natCast, zpow_ofNat, mul_add]
  match_scalars
  all_goals field_simp
  all_goals ring

end sum

end FurtherNotions.TransferMatrix
