/-
The differential operator of a functional on the invariants `E Nʲ - j Nʲ⁻¹ ψ⁺ ψ⁻` of `gl(1|1)`.
-/
import Canon.Lemmas.LieSuper.Duflo
import Canon.Lemmas.LieSuper.Duflo.Gl11Invariants

/-!
# Differential operators on the invariants of `S(gl(1|1))`

Let `F` be a functional on the symmetric algebra of `gl(1|1)` that vanishes on the left
multiples of `e`, `p` and `q`: a power series in the coordinate of `N` alone.  Its differential
operator treats `e`, `p`, `q` as constants, and on the invariants `Pⱼ = e nʲ - j nʲ⁻¹ p q` it is
`∂_F Pⱼ = ∑ₘ (j choose m) F (nᵐ) Pⱼ₋ₘ`.
-/

namespace LieSuper

namespace Duflo

open UniversalEnveloping SuperSymmetricAlgebra

variable {k : Type*} [Field k] [CharZero k] (F : SuperSymmetricAlgebra (gl11 k) →ₗ[k] k)

/-- The differential operator of a functional that vanishes on the left multiples of `e`
commutes with the multiplication by `e`. -/
theorem diffOp_symE_mul (hE : F ∘ₗ LinearMap.mulLeft k (symE k) = 0)
    (u : SuperSymmetricAlgebra (gl11 k)) :
    diffOp (gl11 k) F (symE k * u) = symE k * diffOp (gl11 k) F u := by
  have h := diffOp_ι_mul_of_even F (gl11E_mem k) u
  have hE' : F ∘ₗ LinearMap.mulLeft k (SuperSymmetricAlgebra.ι (gl11 k) (gl11E k)) = 0 := hE
  rw [hE', ← zero_smul k (0 : SuperSymmetricAlgebra (gl11 k) →ₗ[k] k), diffOp_smul, zero_smul,
    LinearMap.zero_apply, zero_add] at h
  exact h

/-- If `F` vanishes on the left multiples of `p`, so does its derivative `v ↦ F (n v)`. -/
theorem comp_mulLeft_symN_comp_mulLeft_symP (hP : F ∘ₗ LinearMap.mulLeft k (symP k) = 0) :
    (F ∘ₗ LinearMap.mulLeft k (symN k)) ∘ₗ LinearMap.mulLeft k (symP k) = 0 := by
  ext u
  have h := LinearMap.congr_fun hP (symN k * u)
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply] at h
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulLeft_apply, LinearMap.zero_apply, ← mul_assoc, symN_mul, mul_assoc, h]

/-- If `F` vanishes on the left multiples of `q`, so does its derivative `v ↦ F (n v)`. -/
theorem comp_mulLeft_symN_comp_mulLeft_symQ (hQ : F ∘ₗ LinearMap.mulLeft k (symQ k) = 0) :
    (F ∘ₗ LinearMap.mulLeft k (symN k)) ∘ₗ LinearMap.mulLeft k (symQ k) = 0 := by
  ext u
  have h := LinearMap.congr_fun hQ (symN k * u)
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply] at h
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulLeft_apply, LinearMap.zero_apply, ← mul_assoc, symN_mul, mul_assoc, h]

/-- If `F` vanishes on the left multiples of `p` and of `q`, then `∂_F (p q) = F 1 p q`. -/
theorem diffOp_symP_mul_symQ (hP : F ∘ₗ LinearMap.mulLeft k (symP k) = 0)
    (hQ : F ∘ₗ LinearMap.mulLeft k (symQ k) = 0) :
    diffOp (gl11 k) F (symP k * symQ k) = F 1 • (symP k * symQ k) := by
  have h1 : F (symP k * symQ k) = 0 := LinearMap.congr_fun hP (symQ k)
  have h2 : F (symP k) = 0 := by
    have h := LinearMap.congr_fun hP 1
    rwa [LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_one] at h
  have h3 : F (symQ k) = 0 := by
    have h := LinearMap.congr_fun hQ 1
    rwa [LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_one] at h
  have h := diffOp_ι_mul_ι F (gl11P_mem k) (gl11Q_mem k)
  change diffOp (gl11 k) F (symP k * symQ k) = F (symP k * symQ k) • 1 + F (symP k) • symQ k +
    (-1 : k) ^ ((1 : ZMod 2).val * (1 : ZMod 2).val) • (F (symQ k) • symP k) +
    F 1 • (symP k * symQ k) at h
  rw [h, h1, h2, h3, zero_smul, zero_smul, zero_smul, smul_zero, zero_add, zero_add, zero_add]

/-- The differential operator of a functional that vanishes on the left multiples of `p` and of
`q` treats `p q` as a constant: `∂_F (nʲ p q) = ∂_F (nʲ) p q`. -/
theorem diffOp_symN_pow_mul (hP : F ∘ₗ LinearMap.mulLeft k (symP k) = 0)
    (hQ : F ∘ₗ LinearMap.mulLeft k (symQ k) = 0) (j : ℕ) :
    diffOp (gl11 k) F (symN k ^ j * (symP k * symQ k)) =
      diffOp (gl11 k) F (symN k ^ j) * (symP k * symQ k) := by
  induction j generalizing F with
  | zero =>
    rw [pow_zero, one_mul, diffOp_symP_mul_symQ F hP hQ, diffOp_one, smul_mul_assoc, one_mul]
  | succ j ih =>
    have h1 := diffOp_ι_mul_of_even F (gl11N_mem k) (symN k ^ j * (symP k * symQ k))
    have h2 := diffOp_ι_mul_of_even F (gl11N_mem k) (symN k ^ j)
    change diffOp (gl11 k) F (symN k * (symN k ^ j * (symP k * symQ k))) =
      diffOp (gl11 k) (F ∘ₗ LinearMap.mulLeft k (symN k)) (symN k ^ j * (symP k * symQ k)) +
        symN k * diffOp (gl11 k) F (symN k ^ j * (symP k * symQ k)) at h1
    change diffOp (gl11 k) F (symN k * symN k ^ j) =
      diffOp (gl11 k) (F ∘ₗ LinearMap.mulLeft k (symN k)) (symN k ^ j) +
        symN k * diffOp (gl11 k) F (symN k ^ j) at h2
    rw [pow_succ', mul_assoc, h1, h2, ih F hP hQ,
      ih _ (comp_mulLeft_symN_comp_mulLeft_symP F hP) (comp_mulLeft_symN_comp_mulLeft_symQ F hQ),
      add_mul, mul_assoc]

/-- The differential operator of a functional `F` that vanishes on the left multiples of `e`,
`p` and `q`, on the invariants `Pⱼ` of `gl(1|1)`: `∂_F Pⱼ = ∑ₘ (j choose m) F (nᵐ) Pⱼ₋ₘ`. -/
theorem diffOp_gl11Inv (hE : F ∘ₗ LinearMap.mulLeft k (symE k) = 0)
    (hP : F ∘ₗ LinearMap.mulLeft k (symP k) = 0) (hQ : F ∘ₗ LinearMap.mulLeft k (symQ k) = 0)
    (j : ℕ) :
    diffOp (gl11 k) F (gl11Inv k j) =
      ∑ m ∈ Finset.range (j + 1), ((j.choose m : k) * F (symN k ^ m)) • gl11Inv k (j - m) := by
  rcases j with _ | m
  · have h := diffOp_symE_mul F hE 1
    rw [mul_one, diffOp_one, mul_smul_comm, mul_one] at h
    rw [gl11Inv_zero, h, zero_add, Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one,
      one_mul, pow_zero, Nat.sub_zero, gl11Inv_zero]
  · have hN : ∀ i : ℕ, diffOp (gl11 k) F (symN k ^ i) =
        ∑ r ∈ Finset.range (i + 1), i.choose r • (F (symN k ^ r) • symN k ^ (i - r)) :=
      fun i => diffOp_ι_pow F (gl11N_mem k) i
    have hX : symE k * ∑ r ∈ Finset.range (m + 1 + 1),
          (m + 1).choose r • (F (symN k ^ r) • symN k ^ (m + 1 - r)) =
        ∑ r ∈ Finset.range (m + 1 + 1), (((m + 1).choose r : k) * F (symN k ^ r)) •
          (symE k * symN k ^ (m + 1 - r)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Nat.cast_smul_eq_nsmul k, smul_smul, mul_smul_comm]
    have hY : ((m + 1 : ℕ) : k) • ((∑ r ∈ Finset.range (m + 1),
          m.choose r • (F (symN k ^ r) • symN k ^ (m - r))) * (symP k * symQ k)) =
        ∑ r ∈ Finset.range (m + 1 + 1), (((m + 1).choose r : k) * F (symN k ^ r)) •
          (((m + 1 - r : ℕ) : k) • (symN k ^ (m + 1 - r - 1) * (symP k * symQ k))) := by
      rw [Finset.sum_range_succ _ (m + 1), Nat.sub_self, Nat.cast_zero, zero_smul, smul_zero,
        add_zero, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hc : (m.choose r : k) * ((m + 1 : ℕ) : k) =
          ((m + 1).choose r : k) * ((m + 1 - r : ℕ) : k) := by
        exact_mod_cast Nat.choose_mul_succ_eq m r
      rw [show m + 1 - r - 1 = m - r by omega, ← Nat.cast_smul_eq_nsmul k, smul_smul,
        smul_mul_assoc, smul_smul, smul_smul]
      congr 1
      linear_combination F (symN k ^ r) * hc
    rw [gl11Inv_succ, map_sub, map_smul, diffOp_symE_mul F hE, diffOp_symN_pow_mul F hP hQ, hN,
      hN, hX, hY, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← smul_sub, gl11Inv]

end Duflo

end LieSuper
