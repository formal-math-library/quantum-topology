/-
The polynomial `(q^{k+1}; q)_{k+1} / (1 - q)` of Habiro's formula (10.3).
-/
import Canon.HabiroRing.Basic
import Canon.Lemmas.HabiroRing.QPochhammer
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic

/-!
# The shifted `q`-Pochhammer polynomial

`HabiroRingB.shiftedPochhammer k` is the polynomial
`(q^{k+1}; q)_{k+1} / (1 - q) = (1 + q + ⋯ + q^k) (1 - q^{k+2}) ⋯ (1 - q^{2k+1})` of `ℤ[q]`, which
occurs in the values of the unified invariant on the surgeries along the figure-eight knot.

* `qPochhammer_dvd_prod_one_sub_X_pow`: a product of `k` consecutive factors
  `(1 - q^{m+1}) ⋯ (1 - q^{m+k})` is divisible by `(q)_k`.
* `one_sub_X_mul_shiftedPochhammer`: `(1 - q) · shiftedPochhammer k` is the product
  `(1 - q^{k+1}) ⋯ (1 - q^{2k+1})`.
* `qPochhammer_dvd_shiftedPochhammer`: `(q)_n` divides `shiftedPochhammer k` for `n ≤ k`.
* `balancedFallingProd_mul_pow_eq`: the value of `shiftedPochhammer k` at `q = v²` in terms of
  the product `{2k+1}{2k}⋯{k+1}` of balanced quantum numbers `{m} = v^m - v^{-m}`.
-/

noncomputable section

open Polynomial

namespace HabiroRingB

/-- The polynomial `(q^{k+1}; q)_{k+1} / (1 - q) = (1 + q + ⋯ + q^k) (1 - q^{k+2}) ⋯ (1 - q^{2k+1})`. -/
def shiftedPochhammer (k : ℕ) : ℤ[X] :=
  (∑ i ∈ Finset.range (k + 1), X ^ i) * ∏ j ∈ Finset.range k, (1 - X ^ (k + 2 + j))

/-- A product of `k` consecutive factors `(1 - q^{m+1}) (1 - q^{m+2}) ⋯ (1 - q^{m+k})` is
divisible by `(q)_k = (1 - q) ⋯ (1 - q^k)`. -/
theorem qPochhammer_dvd_prod_one_sub_X_pow (m k : ℕ) :
    qPochhammer k ∣ ∏ j ∈ Finset.range k, (1 - (X : ℤ[X]) ^ (m + 1 + j)) := by
  induction k generalizing m with
  | zero => simp
  | succ k ihk =>
    induction m with
    | zero =>
      refine dvd_of_eq ?_
      unfold qPochhammer
      exact Finset.prod_congr rfl fun j _ => by rw [Nat.zero_add, Nat.add_comm]
    | succ m ihm =>
      -- `1 - q^{m+k+2} = (1 - q^{m+1}) + q^{m+1} (1 - q^{k+1})`
      have hsplit : ∏ j ∈ Finset.range (k + 1), (1 - (X : ℤ[X]) ^ (m + 1 + 1 + j)) =
          ∏ j ∈ Finset.range (k + 1), (1 - (X : ℤ[X]) ^ (m + 1 + j)) +
            X ^ (m + 1) * ((∏ j ∈ Finset.range k, (1 - (X : ℤ[X]) ^ (m + 1 + 1 + j))) *
              (1 - X ^ (k + 1))) := by
        rw [Finset.prod_range_succ, Finset.prod_range_succ']
        have h : ∀ j, (1 - (X : ℤ[X]) ^ (m + 1 + (j + 1))) = 1 - X ^ (m + 1 + 1 + j) := fun j => by
          rw [show m + 1 + (j + 1) = m + 1 + 1 + j by omega]
        simp only [h, Nat.add_zero]
        rw [show m + 1 + 1 + k = (m + 1) + (k + 1) by omega, pow_add]
        ring
      rw [hsplit]
      refine dvd_add ihm (Dvd.dvd.mul_left ?_ _)
      rw [qPochhammer_succ]
      exact mul_dvd_mul_right (ihk (m + 1)) _

/-- `(1 - q) · shiftedPochhammer k = (1 - q^{k+1}) (1 - q^{k+2}) ⋯ (1 - q^{2k+1})`. -/
theorem one_sub_X_mul_shiftedPochhammer (k : ℕ) :
    (1 - X) * shiftedPochhammer k = ∏ j ∈ Finset.range (k + 1), (1 - X ^ (k + 1 + j)) := by
  unfold shiftedPochhammer
  rw [← mul_assoc, mul_neg_geom_sum, Finset.prod_range_succ', Nat.add_zero, mul_comm]
  refine congrArg (· * _) (Finset.prod_congr rfl fun j _ => ?_)
  rw [show k + 1 + (j + 1) = k + 2 + j by omega]

/-- `(q)_n` divides `(q^{k+1}; q)_{k+1} / (1 - q)` for `n ≤ k`. -/
theorem qPochhammer_dvd_shiftedPochhammer {n k : ℕ} (h : n ≤ k) :
    qPochhammer n ∣ shiftedPochhammer k :=
  (qPochhammer_dvd_qPochhammer h).trans
    (Dvd.dvd.mul_left (qPochhammer_dvd_prod_one_sub_X_pow (k + 1) k) _)

/-- For a unit `v` and a natural number `m`: `{m} · v^m = -(1 - q^m)` with `q = v²`, where
`{m} = v^m - v^{-m}`. -/
theorem balancedNum_natCast_mul_pow {𝕜 : Type*} [Field 𝕜] (v : 𝕜ˣ) (m : ℕ) :
    balancedNum v (m : ℤ) * (v : 𝕜) ^ m = -(1 - ((v : 𝕜) ^ 2) ^ m) := by
  have hv : (v : 𝕜) ^ m ≠ 0 := pow_ne_zero _ v.ne_zero
  unfold balancedNum
  rw [zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, sub_mul,
    inv_mul_cancel₀ hv, ← pow_mul, ← pow_two, ← pow_mul, mul_comm 2 m]
  ring

/-- The sum of the exponents `k + 1, k + 2, …, 2k + 1` is `k (3k + 5) / 2 + 1`. -/
theorem sum_range_succ_add_eq (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (k + 1 + j) = k * (3 * k + 5) / 2 + 1 := by
  have h1 : (∑ j ∈ Finset.range (k + 1), (k + 1 + j)) * 2 = k * (3 * k + 5) + 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, add_mul,
      Finset.sum_range_id_mul_two, smul_eq_mul, Nat.add_sub_cancel]
    ring
  omega

/-- In a field with a unit `v`, with `q = v²`:
`{2k+1}{2k}⋯{k+1} · v^{k(3k+5)/2} = (-1)^k {1} · shiftedPochhammer k (q)`. -/
theorem balancedFallingProd_mul_pow_eq {𝕜 : Type*} [Field 𝕜] (v : 𝕜ˣ) (k : ℕ) :
    balancedFallingProd v (2 * k + 1 : ℕ) (k + 1) * (v : 𝕜) ^ (k * (3 * k + 5) / 2) =
      (-1) ^ k * balancedNum v 1 * aeval ((v : 𝕜) ^ 2) (shiftedPochhammer k) := by
  -- the product `{2k+1}⋯{k+1}`, read upwards
  have hB : balancedFallingProd v (2 * k + 1 : ℕ) (k + 1) =
      ∏ j ∈ Finset.range (k + 1), balancedNum v ((k + 1 + j : ℕ) : ℤ) := by
    unfold balancedFallingProd
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    congr 1
    push_cast
    omega
  -- multiplied by `v^{(k+1) + ⋯ + (2k+1)}` it is `(-1)^{k+1} (1 - q^{k+1}) ⋯ (1 - q^{2k+1})`
  have hprod : balancedFallingProd v (2 * k + 1 : ℕ) (k + 1) *
      (v : 𝕜) ^ (k * (3 * k + 5) / 2 + 1) =
      (-1) ^ (k + 1) * ((1 - (v : 𝕜) ^ 2) * aeval ((v : 𝕜) ^ 2) (shiftedPochhammer k)) := by
    rw [hB, ← sum_range_succ_add_eq, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    have hq : (1 - (v : 𝕜) ^ 2) * aeval ((v : 𝕜) ^ 2) (shiftedPochhammer k) =
        ∏ j ∈ Finset.range (k + 1), (1 - ((v : 𝕜) ^ 2) ^ (k + 1 + j)) := by
      have := congrArg (aeval ((v : 𝕜) ^ 2)) (one_sub_X_mul_shiftedPochhammer k)
      simpa [map_prod] using this
    rw [hq, Finset.prod_congr rfl fun j _ => balancedNum_natCast_mul_pow v (k + 1 + j),
      Finset.prod_neg, Finset.card_range]
  have h1 : balancedNum v 1 * (v : 𝕜) = -(1 - (v : 𝕜) ^ 2) := by
    have := balancedNum_natCast_mul_pow v 1
    simpa using this
  refine mul_right_cancel₀ v.ne_zero ?_
  rw [mul_assoc, ← pow_succ, hprod]
  calc (-1 : 𝕜) ^ (k + 1) * ((1 - (v : 𝕜) ^ 2) * aeval ((v : 𝕜) ^ 2) (shiftedPochhammer k))
      = (-1) ^ k * (-(1 - (v : 𝕜) ^ 2)) * aeval ((v : 𝕜) ^ 2) (shiftedPochhammer k) := by ring
    _ = (-1) ^ k * balancedNum v 1 * aeval ((v : 𝕜) ^ 2) (shiftedPochhammer k) * (v : 𝕜) := by
        rw [← h1]; ring

end HabiroRingB

end
