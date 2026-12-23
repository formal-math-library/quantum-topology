/-
Dominance is decided at the simple coroots, and the fundamental representations are faithful.
-/
import Canon.Lemmas.Lie.HighestWeightCharacter.MatrixForm
import Canon.Lemmas.Lie.CompactReal.Conjugation
import Canon.Lemmas.Lie.CartanWeightSpace
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The fundamental representations

A linear form that takes natural numbers at the simple coroots is dominant, so Chevalley
generators have irreducible matrix representations with highest weight vectors of the fundamental
weights.  Together they are faithful, and none of them has a trace or a nontrivial commutant.

## Main results

* `LieAlgebra.IsKilling.isDominantWeight_of_forall_mem_support`
* `LieAlgebra.Basis.exists_fundamental_representations`
* `LieAlgebra.Basis.trace_eq_zero`, `LieAlgebra.Basis.eq_zero_of_forall_map_eq_zero`
-/

open LieModule Module
open scoped Matrix.Norms.Operator

namespace LieAlgebra.IsKilling

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [IsTriangularizable K H L]

/-- A form that takes natural numbers at the simple coroots takes them at all positive ones. -/
theorem isDominantWeight_of_forall_mem_support (b : (rootSystem H).Base) {μ : Dual K H}
    (hμ : ∀ α ∈ b.support, ∃ n : ℕ, μ (coroot α.1) = n) : IsDominantWeight H b μ := by
  intro α hα
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (b.height α).natAbs = N := ⟨_, rfl⟩
  induction N using Nat.strongRecOn generalizing α with
  | ind N ih =>
    obtain ⟨j, hj, hjα⟩ := hα.exists_mem_support_pos_pairingIn
    rcases eq_or_ne α j with rfl | hne
    · exact hμ α hj
    let P := rootSystem H
    set k := P.reflectionPerm j α with hk
    have hkpos : b.IsPos k := hα.reflectionPerm hj hne
    have hroot : P.root k = P.root α + (-P.pairingIn ℤ α j) • P.root j := by
      rw [hk, RootPairing.root_reflectionPerm, neg_smul, RootPairing.reflection_apply_root' ℤ,
        sub_eq_add_neg]
    have hheight : b.height k = b.height α + -P.pairingIn ℤ α j * b.height j :=
      b.height_add_zsmul hroot
    have hlt : (b.height k).natAbs < N := by
      have h1 := (P.zero_lt_pairingIn_iff' ℤ).1 hjα
      have h2 : 0 < b.height k := hkpos
      rw [RootPairing.Base.height_one_of_mem_support hj, mul_one] at hheight
      rw [← hN]
      omega
    obtain ⟨m, hm⟩ := ih _ hlt k hkpos rfl
    obtain ⟨r, hr⟩ := hμ j hj
    have hcor : P.coroot k = P.coroot α - (P.pairingIn ℤ j α : K) • P.coroot j := by
      rw [hk, RootPairing.coroot_reflectionPerm, RootPairing.coreflection_apply_coroot,
        ← RootPairing.algebraMap_pairingIn (P := P) ℤ, algebraMap_int_eq, eq_intCast]
    obtain ⟨z, hz⟩ := Int.eq_ofNat_of_zero_le hjα.le
    refine ⟨m + z * r, ?_⟩
    have h3 := congrArg μ hcor
    rw [map_sub, map_smul, hz, rootSystem_coroot_apply, rootSystem_coroot_apply,
      rootSystem_coroot_apply, hm, hr, smul_eq_mul] at h3
    push_cast at h3 ⊢
    linear_combination -h3

end LieAlgebra.IsKilling

namespace LieAlgebra.Basis

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {H : LieSubalgebra ℂ L} (b : Basis ι H) {n : Type*} [Fintype n] [DecidableEq n]
  (φ : L →ₗ[ℂ] Matrix n n ℂ) (hφ : ∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x)

/-- There are irreducible matrix representations with highest weight vectors of the fundamental
weights. -/
theorem exists_fundamental_representations [IsKilling ℂ L] [DecidableEq ι] :
    ∃ (k : ι → ℕ) (ρ : ∀ i, L →ₗ[ℂ] Matrix (Fin (k i)) (Fin (k i)) ℂ)
      (v : ∀ i, Fin (k i) → ℂ), ∀ i, v i ≠ 0 ∧
      (∀ x y, ρ i ⁅x, y⁆ = ρ i x * ρ i y - ρ i y * ρ i x) ∧
      (∀ W : Submodule ℂ (Fin (k i) → ℂ), (∀ x, ∀ w ∈ W, (ρ i x).mulVec w ∈ W) →
        W = ⊥ ∨ W = ⊤) ∧
      ∀ j, (ρ i (b.h j)).mulVec (v i) = (if i = j then 1 else 0 : ℂ) • v i := by
  let := b.isCartanSubalgebra
  choose μ hμ using fun i : ι => b.exists_dual fun j => (if i = j then 1 else 0 : ℂ)
  have hdom : ∀ i, LieAlgebra.IsKilling.IsDominantWeight H b.base (μ i) := fun i =>
    LieAlgebra.IsKilling.isDominantWeight_of_forall_mem_support b.base fun α hα => by
      obtain ⟨j, hj⟩ := b.baseSupportEquiv.surjective ⟨α, hα⟩
      have h := b.coroot_eq_h' j
      rw [hj] at h
      exact ⟨if i = j then 1 else 0, by rw [h, hμ]; split_ifs <;> simp⟩
  choose k ρ _ hρ hirr v hv _ hwt using fun i =>
    LieAlgebra.IsKilling.exists_irreducible_highest_matrix H (hdom i)
  refine ⟨k, ρ, v, fun i => ⟨hv i, hρ i, hirr i, fun j => ?_⟩⟩
  rw [show b.h j = ((b.h' j : H) : L) from rfl, hwt, hμ]

omit [FiniteDimensional ℂ L] [DecidableEq n] in
include b hφ in
/-- A representation has trace zero: the Lie algebra is spanned by brackets. -/
theorem trace_eq_zero (x : L) : (φ x).trace = 0 := by
  have hbr : ∀ u w, (φ ⁅u, w⁆).trace = 0 := fun u w => by
    rw [hφ, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  have hx : x ∈ LieSubalgebra.lieSpan ℂ L (Set.range b.e ∪ Set.range b.f) := by
    rw [b.span_ef]
    exact LieSubalgebra.mem_top x
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem u hu =>
    rcases hu with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have h := hbr (b.h i) (b.e i)
      rw [(b.sl2 i).lie_h_e_nsmul, map_nsmul, Matrix.trace_smul] at h
      simpa using h
    · have h := hbr (b.h i) (b.f i)
      rw [(b.sl2 i).lie_h_f_nsmul, map_neg, map_nsmul, Matrix.trace_neg, Matrix.trace_smul] at h
      simpa using h
  | zero => simp
  | add u w _ _ hu hw => rw [map_add, Matrix.trace_add, hu, hw, add_zero]
  | smul t u _ hu => rw [map_smul, Matrix.trace_smul, hu, smul_zero]
  | lie u w _ _ _ _ => exact hbr u w

/-- The fundamental representations together are faithful. -/
theorem eq_zero_of_forall_map_eq_zero [DecidableEq ι] {k : ι → ℕ}
    (ρ : ∀ i, L →ₗ[ℂ] Matrix (Fin (k i)) (Fin (k i)) ℂ)
    (hρ : ∀ i x y, ρ i ⁅x, y⁆ = ρ i x * ρ i y - ρ i y * ρ i x) (v : ∀ i, Fin (k i) → ℂ)
    (hv : ∀ i, v i ≠ 0)
    (hwt : ∀ i j, (ρ i (b.h j)).mulVec (v i) = (if i = j then 1 else 0 : ℂ) • v i) {x : L}
    (hx : ∀ i, ρ i x = 0) : x = 0 := by
  obtain ⟨C, hb, hC⟩ := b.exists_cartanDatum
  let I : LieIdeal ℂ L :=
    { (⨅ i, LinearMap.ker (ρ i) : Submodule ℂ L) with
      lie_mem := fun {y z} hz => by
        simp only [Submodule.carrier_eq_coe, SetLike.mem_coe, Submodule.mem_iInf,
          LinearMap.mem_ker] at hz ⊢
        intro i
        rw [hρ, hz i, mul_zero, zero_mul, sub_zero] }
  have hI : I = ⊥ := b.eq_bot_of_forall_mem_cartan C hb hC I fun y hy hyH => by
    have hy' : y ∈ Submodule.span ℂ (Set.range b.h) := by
      rwa [← b.coe_cartan_eq_span, LieSubalgebra.mem_toSubmodule]
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hy'
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : ρ i (∑ j, c j • b.h j) = 0 := by
      have h0 : ∑ j, c j • b.h j ∈ (⨅ i, LinearMap.ker (ρ i) : Submodule ℂ L) := hy
      exact (Submodule.mem_iInf _).1 h0 i
    have h2 := congrArg (fun M => M.mulVec (v i)) h1
    simp only [map_sum, map_smul, Matrix.sum_mulVec, Matrix.smul_mulVec, hwt, smul_smul,
      mul_ite, mul_one, mul_zero, ← Finset.sum_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Matrix.zero_mulVec, smul_eq_zero, hv i, or_false] at h2
    rw [h2, zero_smul]
  have hxI : x ∈ I := show x ∈ (⨅ i, LinearMap.ker (ρ i) : Submodule ℂ L) from
    (Submodule.mem_iInf _).2 hx
  rwa [hI, LieSubmodule.mem_bot] at hxI

end LieAlgebra.Basis
