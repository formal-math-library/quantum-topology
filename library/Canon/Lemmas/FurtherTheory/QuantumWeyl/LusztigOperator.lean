/-
Lusztig's operator and the quantum Weyl group element of an index.
-/
import Canon.Lemmas.FurtherTheory.QuantumWeyl.SlTwoRMatrix

/-!
# The quantum Weyl group element through Lusztig's operator

Let `M` be a finite-dimensional module of a quantum group at `q = s⁴` that is the sum of its weight
spaces.  Lusztig's operator `T_i = T''_{i,-1}` reverses the strings of the index `i`
(`quantumWeylT_dividedPower_smul`), so it is surjective, and the operator `w_i` of `M`, whose
values on these strings are prescribed, is the only one with `w_i T_i = q_i^(H_i²/4)`
(`isStringReversal_iff_apply_quantumWeylT`).
-/

namespace FurtherTheory

namespace QuantumWeyl

open QuantumGroup QuantumGroup.Uq

section General

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ} {R : LatticeDatum C Λ} {M : Type*} [AddCommGroup M] [Module k M] [Module (Uq k q R) M]
  [IsScalarTower k (Uq k q R) M]

/-- Lusztig's operator reverses the strings: `T_i (F_i^(j) η)` is the multiple
`(-1)^(N + j) q_i^(-(N - 2 j + j (N - j + 1)))` of `F_i^(N-j) η`, for `η` of weight `N ≥ j` killed
by `E_i`. -/
theorem quantumWeylT_dividedPower_smul (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤) (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) {η : M} {N j : ℕ} (hj : j ≤ N)
    (hEη : E k q R i • η = 0)
    (hKη : K k q R (R.root i) • η = (((q ^ C.d i) ^ (N : ℤ) : kˣ) : k) • η) :
    quantumWeylT q R M i (dividedPowerB (q ^ C.d i) (F k q R i) j • η) =
      ((-1 : k) ^ (N + j) *
          (((q ^ C.d i) ^ (-((N : ℤ) - 2 * j + j * ((N : ℤ) - j + 1))) : kˣ) : k)) •
        dividedPowerB (q ^ C.d i) (F k q R i) (N - j) • η := by
  rw [quantumWeylT, dif_pos ⟨hE, hF⟩, weightwise_apply_of_K_root_smul hq hsup i
    (fun n => (isLinearMap_braidSum (q ^ C.d i)⁻¹ (q ^ C.d i) (exists_toEnd_pow_apply_eq_zero hE)
      (exists_toEnd_pow_apply_eq_zero hF) n).mk' _) (K_root_smul_dividedPower_F_smul i hKη j),
    dividedPower_smul_eq, dividedPower_smul_eq, ← inv_zpow']
  exact braidSum_apply_dividedPower_apply_primitive (pow_ne_one_of_not_root hq i)
    (isQuantumSl2Triple q R M i).K_mul_K' (isQuantumSl2Triple q R M i).K'_mul_K
    (toEnd_K_root_mul_E q R M i) (toEnd_K_root_mul_F q R M i) (toEnd_E_mul_F_sub q R M i)
    (fun n m => qBinomial_inv _ n m) (by rw [toEnd_apply, hKη, Units.val_zpow_eq_zpow_val]) hEη hj

end General

section Normalised

open Crystal (IsStringReversal)

variable {I : Type*} {C : CartanDatum I} {K : Type*} [Field K] {s : Kˣ} {M : Type*}
  [AddCommGroup M] [Module K M] [Module (Uq K (s ^ 4) (RootDatum.rootLattice C)) M]
  [IsScalarTower K (Uq K (s ^ 4) (RootDatum.rootLattice C)) M] [FiniteDimensional K M]

/-- An operator has the values `(-1)^a q_i^(a + n²/4) F_i^(n-a) v` at the vectors `F_i^(a) v` of
the strings of the index `i` if and only if its composite with Lusztig's operator `T_i` is
multiplication by `q_i^(m²/4)` on the vectors of weight `m` for this index. -/
theorem isStringReversal_iff_apply_quantumWeylT (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace (s ^ 4) (RootDatum.rootLattice C) M wt = ⊤) (i : I)
    (W : Module.End K M) :
    IsStringReversal (s ^ C.d i)
        (toEnd (s ^ 4) (RootDatum.rootLattice C) M (E K (s ^ 4) (RootDatum.rootLattice C) i))
        (toEnd (s ^ 4) (RootDatum.rootLattice C) M (F K (s ^ 4) (RootDatum.rootLattice C) i))
        (toEnd (s ^ 4) (RootDatum.rootLattice C) M
          (Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i))) W ↔
      ∀ μ : I → ℤ, ∀ v ∈ weightSpace (s ^ 4) (RootDatum.rootLattice C) M (C.weight μ),
        W (quantumWeylT (s ^ 4) (RootDatum.rootLattice C) M i v) =
          ((s ^ ((C.d i : ℤ) * μ i ^ 2) : Kˣ) : K) • v := by
  have hE := exists_E_pow_smul_eq_zero_of_finiteDimensional (C := C) (M := M) hs i
  have hF := exists_F_pow_smul_eq_zero_of_finiteDimensional (C := C) (M := M) hs i
  let T := quantumWeylT (s ^ 4) (RootDatum.rootLattice C) M i
  let D := weightwise (s ^ 4) (RootDatum.rootLattice C) M fun wt =>
    ((s ^ ((C.d i : ℤ) * (wt ((RootDatum.rootLattice C).root i) / (C.d i : ℤ)) ^ 2) : Kˣ) : K) •
      (LinearMap.id : M →ₗ[K] M)
  have hD : ∀ μ : I → ℤ, ∀ v ∈ weightSpace (s ^ 4) (RootDatum.rootLattice C) M (C.weight μ),
      D v = ((s ^ ((C.d i : ℤ) * μ i ^ 2) : Kˣ) : K) • v := fun μ v hv => by
    rw [weightwise_apply_of_mem (iSupIndep_weightSpace hs) hsup _ hv, LinearMap.smul_apply,
      LinearMap.id_apply, weight_rootLattice_root,
      Int.mul_ediv_cancel_left _ (by exact_mod_cast (C.d_pos i).ne')]
  have hWT : ∀ W' : Module.End K M, IsStringReversal (s ^ C.d i)
      (toEnd (s ^ 4) (RootDatum.rootLattice C) M (E K (s ^ 4) (RootDatum.rootLattice C) i))
      (toEnd (s ^ 4) (RootDatum.rootLattice C) M (F K (s ^ 4) (RootDatum.rootLattice C) i))
      (toEnd (s ^ 4) (RootDatum.rootLattice C) M
        (Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i))) W' →
      W' ∘ₗ T = D := by
    refine fun W' hW' => LinearMap.ext fun x =>
      string_induction_of_iSup_weightSpace hs hsup i hE hF (P := fun x => (W' ∘ₗ T) x = D x)
        (by simp) (fun a b ha hb => by rw [map_add, map_add, ha, hb])
        (fun N j η hj hEη hKη => ?_) x
    have h := hW' N (N - j) η (Nat.sub_le N j) hEη
      (by rw [toEnd_apply, hKη, pow_symmetrizer_pow_four])
    rw [pow_symmetrizer_pow_four, dividedPowerInt_toEnd_apply, dividedPowerInt_toEnd_apply,
      Nat.sub_sub_self hj] at h
    rw [LinearMap.comp_apply, quantumWeylT_dividedPower_smul hs i hsup hE hF hj hEη hKη, map_smul,
      h, smul_smul, weightwise_apply_of_K_root_smul hs hsup i (fun m =>
        ((s ^ ((C.d i : ℤ) * m ^ 2) : Kˣ) : K) • (LinearMap.id : M →ₗ[K] M))
        (K_root_smul_dividedPower_F_smul i hKη j), LinearMap.smul_apply, LinearMap.id_apply]
    congr 1
    rw [mul_mul_mul_comm, ← pow_add, show N + j + (N - j) = 2 * N by omega, pow_mul, neg_one_sq,
      one_pow, one_mul, ← Units.val_mul, ← zpow_natCast (s ^ 4) (C.d i), ← zpow_natCast s 4,
      ← zpow_mul, ← zpow_mul, ← pow_mul, ← zpow_natCast s (C.d i * (4 * (N - j) + N ^ 2)),
      ← zpow_add]
    congr 2
    push_cast [Nat.cast_sub hj]
    ring
  refine ⟨fun hW μ v hv => (LinearMap.congr_fun (hWT W hW) v).trans (hD μ v hv), fun h => ?_⟩
  obtain ⟨W', hW'⟩ := exists_isStringReversal hs hsup i
  have hT : Function.Surjective T := fun y => by
    refine string_induction_of_iSup_weightSpace hs hsup i hE hF (P := fun y => ∃ x, T x = y)
      ⟨0, map_zero T⟩ (fun a b ⟨x, hx⟩ ⟨y, hy⟩ => ⟨x + y, by rw [map_add, hx, hy]⟩)
      (fun N j η hj hEη hKη => ?_) y
    have h := quantumWeylT_dividedPower_smul hs i hsup hE hF (Nat.sub_le N j) hEη hKη
    rw [Nat.sub_sub_self hj] at h
    exact ⟨_, (map_smul T _ _).trans ((congrArg _ h).trans (inv_smul_smul₀ (mul_ne_zero
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (Units.ne_zero _)) _))⟩
  rwa [(LinearMap.cancel_right hT).1 ((linearMap_ext_coord (iSup_coord_eq_top hs hsup)
    fun μ v hv => (h μ v hv).trans (hD μ v hv).symm).trans (hWT W' hW').symm)]

end Normalised

end QuantumWeyl

end FurtherTheory
