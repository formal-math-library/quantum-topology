/-
Primitive elements in finite-dimensional subalgebras in characteristic zero.
-/
import Canon.Lemmas.Hopf.PrimitivelyGenerated
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Primitive elements of finite degree

In a bialgebra over a field of characteristic zero the powers of a nonzero primitive element are
linearly independent, so a primitive element of a finite-dimensional subalgebra is zero.
-/

open scoped TensorProduct

namespace Bialgebra

variable {k : Type*} [Field k] {H : Type*} [Ring H] [Bialgebra k H]

/-- The contraction of a power of a primitive element. -/
theorem contractLeft_pow_of_primitive {y : H}
    (hy : Coalgebra.comul (R := k) y = y ⊗ₜ[k] 1 + 1 ⊗ₜ[k] y) (m : ℕ) (φ : H →ₗ[k] k) :
    contractLeft φ (y ^ m) =
      ∑ i ∈ Finset.range (m + 1), ((m.choose i : k) * φ (y ^ i)) • y ^ (m - i) := by
  induction m generalizing φ with
  | zero =>
    have h := contractLeft_algebraMap φ (1 : k)
    simpa [Algebra.algebraMap_eq_smul_one] using h
  | succ m ih =>
    rw [pow_succ', contractLeft_mul_of_primitive φ hy, ih, ih, Finset.sum_range_succ' _ (m + 1)]
    have e : ∀ i ∈ Finset.range (m + 1),
        (((m + 1).choose (i + 1) : k) * φ (y ^ (i + 1))) • y ^ (m + 1 - (i + 1)) =
          ((m.choose i : k) * (φ ∘ₗ LinearMap.mulLeft k y) (y ^ i)) • y ^ (m - i) +
            ((m.choose (i + 1) : k) * φ (y ^ (i + 1))) • y ^ (m - i) := by
      intro i _
      rw [Nat.choose_succ_succ, Nat.cast_add, add_mul, add_smul, Nat.add_sub_add_right,
        LinearMap.comp_apply, LinearMap.mulLeft_apply, ← pow_succ']
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, add_assoc]
    congr 1
    rw [Finset.sum_range_succ (fun i => ((m.choose (i + 1) : k) * φ (y ^ (i + 1))) • y ^ (m - i)) m,
      Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_smul, add_zero, Finset.mul_sum,
      Finset.sum_range_succ' _ m]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => ?_) ?_
    · rw [mul_smul_comm, ← pow_succ']
      congr 2
      have := Finset.mem_range.mp hi
      omega
    · rw [mul_smul_comm, ← pow_succ']
      simp

/-- **A primitive element of a finite-dimensional subalgebra is zero** in characteristic zero. -/
theorem eq_zero_of_primitive_of_mem [CharZero k] (S : Subalgebra k H) [FiniteDimensional k S]
    {y : H} (hyS : y ∈ S) (hy : Coalgebra.comul (R := k) y = y ⊗ₜ[k] 1 + 1 ⊗ₜ[k] y) : y = 0 := by
  classical
  have hε : Coalgebra.counit (R := k) y = 0 := by
    have h := congrArg
      ((TensorProduct.lid k H).toLinearMap ∘ₗ (Coalgebra.counit (R := k)).rTensor H) hy
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul, map_add,
      LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, Bialgebra.counit_one, map_add,
      LinearEquiv.coe_coe, TensorProduct.lid_tmul, TensorProduct.lid_tmul, one_smul, add_comm,
      left_eq_add] at h
    by_contra hne
    rcases smul_eq_zero.mp h with h1 | h1
    · exact hne h1
    · have := congrArg (Coalgebra.counit (R := k)) h1
      simp at this
  by_contra hy0
  have hli : ∀ m, LinearIndependent k fun i : Fin m => y ^ (i : ℕ) := by
    intro m
    induction m with
    | zero => exact linearIndependent_empty_type
    | succ m ih =>
      rw [linearIndependent_finSucc']
      refine ⟨ih, fun hmem => ?_⟩
      simp only [Fin.val_last] at hmem
      change y ^ m ∈ Submodule.span k (Set.range fun i : Fin m => y ^ (i : ℕ)) at hmem
      rcases Nat.lt_or_ge m 2 with hm | hm
      · interval_cases m
        · simp [Set.range_eq_empty] at hmem
          exact hy0 (by rw [← mul_one y, hmem, mul_zero])
        · have h2 : y ∈ Submodule.span k ({1} : Set H) := by
            refine Submodule.span_mono ?_ (by simpa using hmem)
            rintro x hx
            simpa [eq_comm] using hx
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h2
          rw [← hc, map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one] at hε
          exact hy0 (by rw [← hc, hε, zero_smul])
      obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun k |>.mp hmem
      have hdual : ∀ j : Fin m, ∃ φ : H →ₗ[k] k,
          ∀ i : Fin m, φ (y ^ (i : ℕ)) = if i = j then 1 else 0 := fun j => by
        obtain ⟨φ, hφ⟩ := LinearMap.exists_extend ((Module.Basis.span ih).coord j)
        refine ⟨φ, fun i => ?_⟩
        have h := LinearMap.congr_fun hφ (Module.Basis.span ih i)
        rw [LinearMap.comp_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_apply] at h
        simpa [Module.Basis.span_apply] using h
      obtain ⟨φ, hφ⟩ := hdual ⟨1, by omega⟩
      have hφi : ∀ i : Fin m, φ (y ^ (i : ℕ)) = if (i : ℕ) = 1 then 1 else 0 := fun i => by
        rw [hφ]
        simp [Fin.ext_iff]
      have hD : ∀ i : Fin m, contractLeft φ (y ^ (i : ℕ)) = ((i : ℕ) : k) • y ^ ((i : ℕ) - 1) := by
        intro i
        rw [contractLeft_pow_of_primitive hy, Finset.sum_eq_single 1]
        · rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
          · simp [h0]
          · rw [Nat.choose_one_right, show (1 : ℕ) = ((⟨1, by omega⟩ : Fin m) : ℕ) from rfl, hφi,
              if_pos rfl, mul_one]
        · intro j hj hne
          have := Finset.mem_range.mp hj
          rw [show j = ((⟨j, by omega⟩ : Fin m) : ℕ) from rfl, hφi, if_neg hne, mul_zero,
            zero_smul]
        · intro hni
          have : (i : ℕ) = 0 := by simp at hni; omega
          simp [this]
      have h1 : contractLeft φ (y ^ m) = (m : k) • y ^ (m - 1) + φ (y ^ m) • (1 : H) := by
        rw [contractLeft_pow_of_primitive hy, Finset.sum_range_succ, Finset.sum_eq_single 1]
        · rw [Nat.choose_one_right, show (1 : ℕ) = ((⟨1, by omega⟩ : Fin m) : ℕ) from rfl, hφi,
            if_pos rfl, mul_one, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero]
        · intro j hj hne
          rw [show j = ((⟨j, Finset.mem_range.mp hj⟩ : Fin m) : ℕ) from rfl, hφi, if_neg hne,
            mul_zero, zero_smul]
        · intro hni
          exact absurd (Finset.mem_range.mpr (by omega)) hni
      have h2 : contractLeft φ (y ^ m) = ∑ i : Fin m, c i • ((i : ℕ) : k) • y ^ ((i : ℕ) - 1) := by
        rw [← hc, map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hD]
      obtain ⟨ψ, hψ⟩ := hdual ⟨m - 1, by omega⟩
      have hψ' : ∀ (j : ℕ) (hj : j < m), ψ (y ^ j) = if j = m - 1 then 1 else 0 := fun j hj => by
        have := hψ ⟨j, hj⟩
        simpa [Fin.ext_iff] using this
      have h3 : ψ (1 : H) = 0 := by
        rw [← pow_zero y, hψ' 0 (by omega), if_neg (by omega)]
      have h4 := congrArg ψ (h1.symm.trans h2)
      rw [map_add, map_smul, map_smul, hψ' (m - 1) (by omega), if_pos rfl, h3, smul_zero, add_zero,
        smul_eq_mul, mul_one, map_sum, Finset.sum_eq_zero fun i _ => by
          rw [map_smul, map_smul, hψ' _ (by omega)]
          split_ifs
          · exact absurd i.2 (by omega)
          · simp] at h4
      exact Nat.cast_ne_zero.mpr (by omega) h4
  have hle : ∀ m, m ≤ Module.finrank k S := fun m => by
    have hS : LinearIndependent k fun i : Fin m => (⟨y ^ (i : ℕ), pow_mem hyS _⟩ : S) :=
      LinearIndependent.of_comp S.val.toLinearMap (hli m)
    simpa using hS.fintype_card_le_finrank
  exact absurd (hle (Module.finrank k S + 1)) (by omega)

end Bialgebra
