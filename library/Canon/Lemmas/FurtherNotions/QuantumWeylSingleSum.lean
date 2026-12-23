/-
Lusztig's operator on an integrable module of a quantum group as a single sum.
-/
import Canon.Lemmas.FurtherTheory.QuantumWeyl.LusztigOperator

/-!
# Lusztig's operator as a single sum

On the vectors of weight `n` for the index `i`, Lusztig's operator `T''_{i,-1}` is the sum of
`(-1)^b q_i^(a c - b) E_i^(a) F_i^(b) E_i^(c)` over `a - b + c = -n`.  The terms with `c > 0` add up
to zero, so that it is also the sum of `(-q_i)^(-b) E_i^(a) F_i^(b)` over `b - a = n`
(`quantumWeylT_apply_eq_finsum`).  Both sums are evaluated on the strings of the vectors killed by
`E_i`, the second by an identity for Gaussian binomials.
-/

open QuantumGroup QuantumGroup.Uq

namespace FurtherNotions.QuantumWeylSingleSum

section QIdentity

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- The `(j + 1)`-st difference of `a ↦ [m + a choose j]` vanishes:
`∑_a (-1)^a [j + 1 choose a] [m + a choose j] = 0`. -/
theorem sum_qBinomial_succ_mul_qBinomial (m j : ℕ) :
    ∑ a ∈ Finset.range (j + 2), (-1 : R) ^ a * qBinomial v (j + 1) a * qBinomial v (m + a) j =
      0 := by
  induction j with
  | zero => simp [Finset.sum_range_succ]
  | succ j ih =>
    have h1 : ∑ a ∈ Finset.range (j + 3), (-1 : R) ^ a * ((v ^ (-(a : ℤ)) : Rˣ) : R) *
        qBinomial v (j + 1) a * qBinomial v (m + a) (j + 1) =
        ∑ a ∈ Finset.range (j + 2), (-1 : R) ^ a * ((v ^ (-(a : ℤ)) : Rˣ) : R) *
          qBinomial v (j + 1) a * qBinomial v (m + a) (j + 1) := by
      rw [Finset.sum_range_succ, qBinomial_eq_zero_of_lt v (Nat.lt_succ_self (j + 1)), mul_zero,
        zero_mul, add_zero]
    have h2 : ∀ a ∈ Finset.range (j + 2), (-1 : R) ^ (a + 1) * qBinomial v (j + 1 + 1) (a + 1) *
        qBinomial v (m + (a + 1)) (j + 1) =
        (-1 : R) ^ (a + 1) * ((v ^ (-((a + 1 : ℕ) : ℤ)) : Rˣ) : R) * qBinomial v (j + 1) (a + 1) *
          qBinomial v (m + (a + 1)) (j + 1) -
        (-1 : R) ^ a * ((v ^ (-(a : ℤ)) : Rˣ) : R) * qBinomial v (j + 1) a *
          qBinomial v (m + a) (j + 1) -
        ((v ^ ((m : ℤ) + 1) : Rˣ) : R) *
          ((-1 : R) ^ a * qBinomial v (j + 1) a * qBinomial v (m + a) j) := fun a _ => by
      have hH := qBinomial_succ_succ v (m + a) j
      have e1 : ((v ^ (((j + 1 : ℕ) : ℤ) - a) : Rˣ) : R) * ((v ^ (-((j : ℤ) + 1)) : Rˣ) : R) =
          ((v ^ (-(a : ℤ)) : Rˣ) : R) := val_zpow_mul_val_zpow v (by push_cast; ring)
      have e2 : ((v ^ (((j + 1 : ℕ) : ℤ) - a) : Rˣ) : R) *
          ((v ^ (((m + a : ℕ) : ℤ) - j) : Rˣ) : R) = ((v ^ ((m : ℤ) + 1) : Rˣ) : R) :=
        val_zpow_mul_val_zpow v (by push_cast; ring)
      rw [qBinomial_succ_succ v (j + 1) a, ← add_assoc m a 1, Nat.cast_add a 1, Nat.cast_one]
      linear_combination ((-1 : R) ^ (a + 1) * ((v ^ (((j + 1 : ℕ) : ℤ) - a) : Rˣ) : R) *
          qBinomial v (j + 1) a) * hH +
        ((-1 : R) ^ (a + 1) * qBinomial v (j + 1) a * qBinomial v (m + a) (j + 1)) * e1 +
        ((-1 : R) ^ (a + 1) * qBinomial v (j + 1) a * qBinomial v (m + a) j) * e2
    rw [Finset.sum_range_succ', Finset.sum_congr rfl h2, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ih, mul_zero, sub_zero]
    rw [Finset.sum_range_succ'] at h1
    simp only [← h1]
    simp

/-- The scalar of the single sum on the strings:
`∑_a (-1)^a v^a [m + a choose j] [j choose a] = (-1)^j v^(j (m + 1))`. -/
theorem sum_zpow_mul_qBinomial_mul_qBinomial (m j : ℕ) :
    ∑ a ∈ Finset.range (j + 1), (-1 : R) ^ a * ((v ^ (a : ℤ) : Rˣ) : R) *
        qBinomial v (m + a) j * qBinomial v j a =
      (-1 : R) ^ j * ((v ^ ((j : ℤ) * (m + 1)) : Rˣ) : R) := by
  rcases j with _ | j
  · simp
  induction m with
  | zero =>
    rw [Finset.sum_eq_single (j + 1)]
    · simp
    · intro a ha haj
      rw [qBinomial_eq_zero_of_lt v (by have := Finset.mem_range.mp ha; omega), mul_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
  | succ m ih =>
    have h : ∀ a ∈ Finset.range (j + 1 + 1), (-1 : R) ^ a * ((v ^ (a : ℤ) : Rˣ) : R) *
        qBinomial v (m + 1 + a) (j + 1) * qBinomial v (j + 1) a =
        ((v ^ ((j : ℤ) + 1) : Rˣ) : R) * ((-1 : R) ^ a * ((v ^ (a : ℤ) : Rˣ) : R) *
          qBinomial v (m + a) (j + 1) * qBinomial v (j + 1) a) +
        ((v ^ ((j : ℤ) - m) : Rˣ) : R) *
          ((-1 : R) ^ a * qBinomial v (j + 1) a * qBinomial v (m + a) j) := fun a _ => by
      have e : ((v ^ (a : ℤ) : Rˣ) : R) * ((v ^ (-(((m + a : ℕ) : ℤ) - j)) : Rˣ) : R) =
          ((v ^ ((j : ℤ) - m) : Rˣ) : R) := val_zpow_mul_val_zpow v (by push_cast; ring)
      rw [add_right_comm m 1 a, qBinomial_succ_succ' v (m + a) j]
      linear_combination ((-1 : R) ^ a * qBinomial v (j + 1) a * qBinomial v (m + a) j) * e
    have e : ((v ^ ((j : ℤ) + 1) : Rˣ) : R) * ((v ^ (((j + 1 : ℕ) : ℤ) * (m + 1)) : Rˣ) : R) =
        ((v ^ (((j + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) + 1)) : Rˣ) : R) :=
      val_zpow_mul_val_zpow v (by push_cast; ring)
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ih,
      sum_qBinomial_succ_mul_qBinomial, mul_zero, add_zero, ← e]
    ring

end QIdentity

section Operator

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {v : kˣ}
  {E F K K' : Module.End k V}

/-- The single sum `∑ (-u)^b E^(a) F^(b)` over `b - a = N - 2 j` on the vector `F^(j) η` of the
string of a vector `η` of weight `N ≥ 0` killed by `E`, for `u = v` or `u = v⁻¹`. -/
theorem finsum_dividedPower_apply_primitive (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1)
    (hKK' : K * K' = 1) (hK'K : K' * K = 1) (hKE : K * E = (v : k) ^ (2 : ℤ) • (E * K))
    (hKF : K * F = (v : k) ^ (-2 : ℤ) • (F * K))
    (hEF : E * F - F * E = ((v : k) - (v : k)⁻¹)⁻¹ • (K - K')) {u : kˣ}
    (hu : ∀ n m, qBinomial u n m = qBinomial v n m)
    {η : V} {N : ℕ} (hη : K η = (v : k) ^ (N : ℤ) • η) (hE : E η = 0) {j : ℕ} (hj : j ≤ N) :
    (∑ᶠ a : ℕ, if 0 ≤ (N : ℤ) - 2 * j + a then
        (((-u) ^ ((N : ℤ) - 2 * j + a).toNat : kˣ) : k) • dividedPowerB v E a
          (dividedPowerB v F ((N : ℤ) - 2 * j + a).toNat (dividedPowerB v F j η)) else 0) =
      ((-1 : k) ^ (N + j) * ((u ^ ((N : ℤ) - 2 * j + j * ((N : ℤ) - j + 1)) : kˣ) : k)) •
        dividedPowerB v F (N - j) η := by
  have hterm : ∀ a : ℕ, (if 0 ≤ (N : ℤ) - 2 * j + a then
        (((-u) ^ ((N : ℤ) - 2 * j + a).toNat : kˣ) : k) • dividedPowerB v E a
          (dividedPowerB v F ((N : ℤ) - 2 * j + a).toNat (dividedPowerB v F j η)) else 0) =
      (((-1 : k) ^ N * ((u ^ ((N : ℤ) - 2 * j) : kˣ) : k)) * ((-1 : k) ^ a *
        ((u ^ (a : ℤ) : kˣ) : k) * qBinomial u (N - j + a) j * qBinomial u j a)) •
          dividedPowerB v F (N - j) η := fun a => by
    split_ifs with h
    · obtain ⟨b, hb⟩ : ∃ b : ℕ, (N : ℤ) - 2 * j + a = b := ⟨_, (Int.toNat_of_nonneg h).symm⟩
      have e1 : N + a - (b + j) = j := by omega
      have e2 : b + j - a = N - j := by omega
      have e3 : b + j = N - j + a := by omega
      have e4 : b = N - j + a - j := by omega
      have hs : (((-u) ^ b : kˣ) : k) = (-1 : k) ^ N * ((u ^ ((N : ℤ) - 2 * j) : kˣ) : k) *
          ((-1 : k) ^ a * ((u ^ (a : ℤ) : kˣ) : k)) := by
        rw [neg_pow, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
          mul_mul_mul_comm, val_zpow_mul_val_zpow u hb, zpow_natCast, ← pow_add,
          show N + a = b + 2 * j by omega, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      rw [hb, Int.toNat_natCast, ← Module.End.mul_apply (dividedPowerB v F b),
        dividedPower_mul_dividedPower v F (KBinomial.qFactorial_ne_zero hv _),
        LinearMap.smul_apply, map_smul,
        dividedPower_apply_dividedPower_apply_of_primitive_nat hv hKK' hK'K hKE hKF hEF hη hE
          (by omega) (by omega), e1, e2, smul_smul, smul_smul, hs, ← hu, ← hu, e3]
      congr 1
      rw [e4, qBinomial_symm u (by omega)]
      ring
    · rw [qBinomial_eq_zero_of_lt u (show N - j + a < j by omega), mul_zero, zero_mul, mul_zero,
        zero_smul]
  simp only [hterm]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (j + 1)), ← Finset.sum_smul,
    ← Finset.mul_sum, sum_zpow_mul_qBinomial_mul_qBinomial]
  · rw [mul_mul_mul_comm, ← pow_add, val_zpow_mul_val_zpow u rfl, Nat.cast_sub hj]
  · intro a ha
    by_contra h
    refine ha ?_
    simp only [Finset.coe_range, Set.mem_Iio, not_lt] at h
    simp only [qBinomial_eq_zero_of_lt u (Nat.lt_of_succ_le h), mul_zero, zero_smul]

end Operator

section Module

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ} {R : LatticeDatum C Λ} {M : Type*} [AddCommGroup M] [Module k M] [Module (Uq k q R) M]
  [IsScalarTower k (Uq k q R) M]

/-- **Lusztig's operator as a single sum.** On the vectors with `K_i x = q_i^n x` the operator
`T''_{i,-1}` is `∑ (-q_i)^(-b) E_i^(a) F_i^(b)` over the natural numbers `a`, `b` with
`b - a = n`. -/
theorem quantumWeylT_apply_eq_finsum (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤) (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) {n : ℤ} {x : M}
    (hx : K k q R (R.root i) • x = (((q ^ C.d i) ^ n : kˣ) : k) • x) :
    quantumWeylT q R M i x = ∑ᶠ a : ℕ, if 0 ≤ n + a then
      (((-(q ^ C.d i)⁻¹) ^ (n + a).toNat : kˣ) : k) • dividedPowerB (q ^ C.d i) (E k q R i) a •
        dividedPowerB (q ^ C.d i) (F k q R i) (n + a).toNat • x else 0 := by
  have hlin (n : ℤ) : IsLinearMap k fun x : M => ∑ᶠ a : ℕ, if 0 ≤ n + a then
      (((-(q ^ C.d i)⁻¹) ^ (n + a).toNat : kˣ) : k) • dividedPowerB (q ^ C.d i) (E k q R i) a •
        dividedPowerB (q ^ C.d i) (F k q R i) (n + a).toNat • x else 0 := by
    have h : (fun x : M => ∑ᶠ a : ℕ, if 0 ≤ n + a then
        (((-(q ^ C.d i)⁻¹) ^ (n + a).toNat : kˣ) : k) • dividedPowerB (q ^ C.d i) (E k q R i) a •
          dividedPowerB (q ^ C.d i) (F k q R i) (n + a).toNat • x else 0) = fun x : M => ∑ᶠ a : ℕ,
        (if 0 ≤ n + a then (((-(q ^ C.d i)⁻¹) ^ (n + a).toNat : kˣ) : k) •
          (dividedPowerB (q ^ C.d i) (E k q R i) a *
            dividedPowerB (q ^ C.d i) (F k q R i) (n + a).toNat) else 0) • x :=
      funext fun x => finsum_congr fun a => by
        split_ifs
        · rw [smul_assoc, mul_smul]
        · rw [zero_smul]
    rw [h]
    refine isLinearMap_finsum_smul _ fun x => ?_
    obtain ⟨B, hB⟩ := exists_forall_dividedPower_smul_eq_zero (q ^ C.d i) hF x
    refine (Set.finite_Iio (B + n.natAbs + 1)).subset fun a ha => ?_
    by_contra h
    refine ha ?_
    dsimp only
    split_ifs
    · rw [smul_assoc, mul_smul, hB _ (by rw [Set.mem_Iio, not_lt] at h; omega), smul_zero,
        smul_zero]
    · rw [zero_smul]
  have key : ∀ x, quantumWeylT q R M i x =
      weightwise q R M (fun wt => (hlin (wt (R.root i) / (C.d i : ℤ))).mk' _) x := by
    refine string_induction_of_iSup_weightSpace hq hsup i hE hF (by simp)
      (fun x y hx hy => by simp only [map_add, hx, hy]) fun N j η hj hEη hKη => ?_
    rw [FurtherTheory.QuantumWeyl.quantumWeylT_dividedPower_smul hq i hsup hE hF hj hEη hKη,
      weightwise_apply_of_K_root_smul hq hsup i (fun n => (hlin n).mk' _)
        (K_root_smul_dividedPower_F_smul i hKη j), IsLinearMap.mk'_apply]
    simp only [dividedPower_smul_eq, ← inv_zpow']
    exact (finsum_dividedPower_apply_primitive (pow_ne_one_of_not_root hq i)
      (isQuantumSl2Triple q R M i).K_mul_K' (isQuantumSl2Triple q R M i).K'_mul_K
      (toEnd_K_root_mul_E q R M i) (toEnd_K_root_mul_F q R M i) (toEnd_E_mul_F_sub q R M i)
      (fun n m => qBinomial_inv _ n m) (by rw [toEnd_apply, hKη, Units.val_zpow_eq_zpow_val])
      hEη hj).symm
  rw [key, weightwise_apply_of_K_root_smul hq hsup i (fun n => (hlin n).mk' _) hx,
    IsLinearMap.mk'_apply]

end Module

end FurtherNotions.QuantumWeylSingleSum
