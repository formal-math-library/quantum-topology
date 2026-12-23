/-
Strings of skew primitive elements in a bialgebra.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Adjoint
import Canon.Lemmas.GaussSum.GaussBinomial
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Strings of skew primitive elements in a bialgebra

The braided adjoints of one member of a skew primitive family on another have coproduct
`z n ⊗ 1 + ∑ r, c r • x i ^ r * g i ^ (n - r) * g j ⊗ z (n - r)`, where `c r` is a Gaussian
binomial times `∏ (1 - q ^ s * Q)` over `n - r ≤ s < n`, for `q = q i i` and `Q = q i j * q j i`.
So the element of length `n + 1` is skew primitive when `q ^ n * Q = 1`.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.SkewFamily.comul_string`: the coproduct.
* `GarsideBaxter.FiniteGeneration.Pointed.SkewFamily.comul_string_of_edge`: the skew primitive one.
-/

noncomputable section

open TensorProduct Coalgebra

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {k A Γ ι : Type*} [Field k] [Ring A] [Bialgebra k A] [CommGroup Γ]
  (F : SkewFamily k A Γ ι)

/-- The image of the `n`-th braided adjoint of the `i`-th member on the `j`-th. -/
def SkewFamily.string (i j : ι) (n : ℕ) : A :=
  FreeAlgebra.lift k F.x (adString F.braiding i j n)

@[simp] theorem SkewFamily.string_zero (i j : ι) : F.string i j 0 = F.x j :=
  FreeAlgebra.lift_ι_apply F.x j

/-- The next string is a braided commutator. -/
theorem SkewFamily.string_succ (i j : ι) (n : ℕ) : F.string i j (n + 1) =
    F.x i * F.string i j n -
      (F.braiding i i ^ n * F.braiding i j) • (F.string i j n * F.x i) := by
  simp [SkewFamily.string, adString, adL_apply, scaleHom_adString]

/-- The group acts on strings by characters. -/
theorem SkewFamily.group_mul_string (a : Γ) (i j : ι) (n : ℕ) : F.group a * F.string i j n =
    ((F.χ i a : k) ^ n * F.χ j a) • (F.string i j n * F.group a) := by
  induction n with
  | zero => simp [F.group_mul_x]
  | succ n ih =>
    simp only [string_succ, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul,
      ← mul_assoc, F.group_mul_x, ih]
    simp only [mul_assoc, F.group_mul_x, ih, mul_smul_comm, smul_smul]
    congr 2 <;> ring

/-- A power of a member under the group. -/
theorem SkewFamily.group_mul_x_pow (a : Γ) (i : ι) (r : ℕ) :
    F.group a * F.x i ^ r = (F.χ i a : k) ^ r • (F.x i ^ r * F.group a) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ (F.x i), ← mul_assoc, ih, smul_mul_assoc, mul_assoc, F.group_mul_x,
      mul_smul_comm, smul_smul, ← mul_assoc, ← pow_succ]

/-- The coefficient of `x i ^ r * g i ^ (n - r) * g j ⊗ z (n - r)`. -/
def stringComulCoeff (q Q : k) (n r : ℕ) : k :=
  GaussBinomial.coeff q n r * ∏ l ∈ Finset.range r, (1 - q ^ (n - 1 - l) * Q)

/-- The Pascal rule of the coefficients. -/
theorem stringComulCoeff_succ_succ (q Q : k) {n r : ℕ} (hr : r ≤ n) :
    stringComulCoeff q Q (n + 1) (r + 1) = (1 - q ^ (n + (n - r)) * Q) * stringComulCoeff q Q n r +
      q ^ (r + 1) * stringComulCoeff q Q n (r + 1) := by
  have e : ∏ l ∈ Finset.range (r + 1), (1 - q ^ (n + 1 - 1 - l) * Q) =
      (∏ l ∈ Finset.range r, (1 - q ^ (n - 1 - l) * Q)) * (1 - q ^ n * Q) := by
    rw [Finset.prod_range_succ']
    simp [Nat.sub_sub, add_comm]
  simp only [stringComulCoeff, e, Finset.prod_range_succ]
  have h' := GaussBinomial.coeff_succ_succ' q n r hr
  rw [GaussBinomial.coeff_succ_succ] at h' ⊢
  rw [pow_add q n (n - r)]
  rcases hr.lt_or_eq with hlt | rfl
  · have hp : q ^ (r + 1) * q ^ (n - 1 - r) = q ^ n := by
      rw [← pow_add]; congr 1; omega
    linear_combination (-(q ^ n * Q) * ∏ l ∈ Finset.range r, (1 - q ^ (n - 1 - l) * Q)) * h' +
      (GaussBinomial.coeff q n (r + 1) * (∏ l ∈ Finset.range r, (1 - q ^ (n - 1 - l) * Q)) * Q) * hp
  · rw [GaussBinomial.coeff_eq_zero_of_lt q (Nat.lt_succ_self r), Nat.sub_self, pow_zero]
    ring

/-- The first coefficient is one. -/
theorem stringComulCoeff_zero_right (q Q : k) (n : ℕ) : stringComulCoeff q Q n 0 = 1 := by
  simp [stringComulCoeff, GaussBinomial.coeff_zero_right]

/-- **The coproduct of a string.** -/
theorem SkewFamily.comul_string (i j : ι) (n : ℕ) :
    comul (R := k) (F.string i j n) = F.string i j n ⊗ₜ 1 +
      ∑ r ∈ Finset.range (n + 1),
        stringComulCoeff (F.braiding i i) (F.braiding i j * F.braiding j i) n r •
          ((F.x i ^ r * F.group (F.g i ^ (n - r) * F.g j)) ⊗ₜ F.string i j (n - r)) := by
  induction n with
  | zero => simp [stringComulCoeff_zero_right, F.comul_x]
  | succ n ih =>
    set q := F.braiding i i with hq
    set Q := F.braiding i j * F.braiding j i with hQ
    set μ := q ^ n * F.braiding i j with hμ
    have hχ : ∀ s, (F.χ i (F.g i ^ s * F.g j) : k) = q ^ s * F.braiding j i := fun s => by
      simp [hq, Datum.braiding]
    have hχ' : (F.χ i (F.g i) : k) = q := rfl
    let T := fun m r => (F.x i ^ r * F.group (F.g i ^ (m - r) * F.g j)) ⊗ₜ[k] F.string i j (m - r)
    have step : ∀ r ∈ Finset.range (n + 1),
        comul (R := k) (F.x i) * T n r - μ • (T n r * comul (R := k) (F.x i)) =
          (1 - q ^ (n + (n - r)) * Q) • T (n + 1) (r + 1) + q ^ r • T (n + 1) r := by
      intro r hr
      rw [Finset.mem_range, Nat.lt_succ_iff] at hr
      have h1 : n + 1 - (r + 1) = n - r := by omega
      have h2 : n + 1 - r = n - r + 1 := by omega
      have hmul : F.group (F.g i) * (F.x i ^ r * F.group (F.g i ^ (n - r) * F.g j)) =
          q ^ r • (F.x i ^ r * F.group (F.g i ^ (n - r + 1) * F.g j)) := by
        rw [← mul_assoc, F.group_mul_x_pow, smul_mul_assoc, mul_assoc, ← map_mul, hχ', pow_succ',
          mul_assoc]
      have hmul' : F.x i ^ r * F.group (F.g i ^ (n - r) * F.g j) * F.x i =
          (q ^ (n - r) * F.braiding j i) •
            (F.x i ^ (r + 1) * F.group (F.g i ^ (n - r) * F.g j)) := by
        rw [mul_assoc, F.group_mul_x, hχ, mul_smul_comm, ← mul_assoc, pow_succ]
      have hmul'' : F.x i ^ r * F.group (F.g i ^ (n - r) * F.g j) * F.group (F.g i) =
          F.x i ^ r * F.group (F.g i ^ (n - r + 1) * F.g j) := by
        rw [mul_assoc, ← map_mul, pow_succ' (F.g i), mul_comm (F.g i ^ (n - r) * F.g j), mul_assoc]
      have hμr : μ = q ^ r * (q ^ (n - r) * F.braiding i j) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hr]
      simp only [T, h1, h2, F.comul_x, F.string_succ, add_mul, mul_add,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, hmul, hmul', hmul'',
        TensorProduct.tmul_sub, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_add,
        smul_sub, smul_smul, sub_smul, one_smul, ← mul_assoc (F.x i) (F.x i ^ r), ← pow_succ']
      rw [← mul_assoc (q ^ r), ← pow_add, Nat.add_sub_cancel' hr, hQ, hμ]
      module
    have hz : comul (R := k) (F.x i) * (F.string i j n ⊗ₜ 1) -
        μ • ((F.string i j n ⊗ₜ 1) * comul (R := k) (F.x i)) = F.string i j (n + 1) ⊗ₜ 1 := by
      have hG : F.group (F.g i) * F.string i j n = μ • (F.string i j n * F.group (F.g i)) :=
        F.group_mul_string _ i j n
      simp only [F.comul_x, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        mul_one, hG, TensorProduct.smul_tmul', smul_add, F.string_succ, TensorProduct.sub_tmul]
      rw [← hμ]
      abel
    conv_lhs => rw [F.string_succ]
    rw [map_sub, map_smul, Bialgebra.comul_mul, Bialgebra.comul_mul, ← hq, ← hμ, ih, mul_add,
      add_mul, smul_add, add_sub_add_comm, hz, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_congr rfl fun r hr => show _ = stringComulCoeff q Q n r •
      ((1 - q ^ (n + (n - r)) * Q) • T (n + 1) (r + 1) + q ^ r • T (n + 1) r) by
        rw [← step r hr, mul_smul_comm, smul_mul_assoc, smul_sub, smul_comm μ]]
    simp only [smul_add, smul_smul, Finset.sum_add_distrib]
    change _ = ∑ r ∈ Finset.range (n + 1 + 1), stringComulCoeff q Q (n + 1) r • T (n + 1) r
    have hlast : stringComulCoeff q Q n (n + 1) = 0 := by
      simp [stringComulCoeff, GaussBinomial.coeff_eq_zero_of_lt q (Nat.lt_succ_self n)]
    have hB : ∑ r ∈ Finset.range (n + 1), (stringComulCoeff q Q n r * q ^ r) • T (n + 1) r =
        T (n + 1) 0 + ∑ r ∈ Finset.range (n + 1),
          (q ^ (r + 1) * stringComulCoeff q Q n (r + 1)) • T (n + 1) (r + 1) := by
      have := Finset.sum_range_succ'
        (fun r => (stringComulCoeff q Q n r * q ^ r) • T (n + 1) r) (n + 1)
      rw [Finset.sum_range_succ _ (n + 1), hlast, zero_mul, zero_smul, add_zero] at this
      rw [this, pow_zero, mul_one, stringComulCoeff_zero_right, one_smul, add_comm]
      simp only [mul_comm (stringComulCoeff q Q n _)]
    rw [hB, Finset.sum_range_succ' _ (n + 1), stringComulCoeff_zero_right, one_smul,
      add_left_comm, ← Finset.sum_add_distrib, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [stringComulCoeff_succ_succ q Q (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)),
      mul_comm (1 - _) (stringComulCoeff q Q n r), add_smul]

/-- **A skew primitive string.**  The string of length `n + 1` is skew primitive when
`q i i ^ n * (q i j * q j i) = 1`. -/
theorem SkewFamily.comul_string_of_edge {i j : ι} {n : ℕ}
    (h : F.braiding i i ^ n * (F.braiding i j * F.braiding j i) = 1) :
    comul (R := k) (F.string i j (n + 1)) = F.string i j (n + 1) ⊗ₜ 1 +
      F.group (F.g i ^ (n + 1) * F.g j) ⊗ₜ F.string i j (n + 1) := by
  rw [F.comul_string, Finset.sum_range_succ', Finset.sum_eq_zero fun r _ => ?_,
    stringComulCoeff_zero_right]
  · simp
  · rw [stringComulCoeff, Finset.prod_range_succ']
    simp [h]

end GarsideBaxter.FiniteGeneration.Pointed
