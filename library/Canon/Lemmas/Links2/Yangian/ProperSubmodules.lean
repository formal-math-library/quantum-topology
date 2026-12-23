import Canon.Lemmas.Checks.YangianHighestWeight

/-!
# Proper submodules of a highest weight module of the Yangian

In finite type a highest weight module of the Yangian has a largest proper submodule.

## Main results

* `Published2.Links.Yangian.notMem_sSup_ne_top`: the highest weight vector lies outside the sum of
  all proper submodules.
-/

namespace Published2.Links.Yangian

open Checks.YangianHighestWeight QuantumGroup QuantumGroup.Yangian

variable {I : Type*} [Fintype I] {C : CartanDatum I} {ħ : ℂ} {V : Type*} [AddCommGroup V]
  [Module ℂ V] [Module (Yangian C ħ) V] [IsScalarTower ℂ (Yangian C ħ) V]

/-- In finite type some combination of the `ξ_{i,0}` has the value one on every simple root. -/
theorem exists_sum_mul_pairing_eq_one (hC : C.IsFiniteType) :
    ∃ t : I → ℂ, ∀ j, ∑ i, t i * C.pairing i j = 1 := by
  classical
  set M : Matrix I I ℂ := (Matrix.of C.pairing).map (Int.cast : ℤ → ℂ)
  have hM : IsUnit (Matrix.det M) := by
    rw [isUnit_iff_ne_zero, ← Int.cast_det]
    exact_mod_cast hC.det_pairing_ne_zero
  refine ⟨Matrix.vecMul (fun _ => 1) M⁻¹, fun j => ?_⟩
  have h := congrFun (Matrix.vecMul_vecMul (fun _ => (1 : ℂ)) M⁻¹ M) j
  rwa [Matrix.nonsing_inv_mul _ hM, Matrix.vecMul_one] at h

/-- In finite type the highest weight vector lies outside the sum of all proper submodules. -/
theorem notMem_sSup_ne_top (hC : C.IsFiniteType) {c : I → ℕ → ℂ} {v : V}
    (hv : IsHighestWeightVector C ħ c v) :
    v ∉ sSup {N : Submodule (Yangian C ħ) V | N ≠ ⊤} := by
  obtain ⟨t, ht⟩ := exists_sum_mul_pairing_eq_one hC
  set f : Module.End ℂ V := Algebra.lsmul ℂ ℂ V (grading C ħ t)
  set Λ := ∑ i, t i * c i 0
  have hfv : f v = Λ • v := grading_smul hv
  -- the vectors killed by a polynomial in `f` that does not vanish at `Λ`
  let W : Submodule ℂ V :=
    { carrier := {u | ∃ p : Polynomial ℂ, p.eval Λ ≠ 0 ∧ Polynomial.aeval f p u = 0}
      zero_mem' := ⟨1, by simp, by simp⟩
      add_mem' := by
        rintro u w ⟨p, hp, hpu⟩ ⟨q, hq, hqw⟩
        refine ⟨p * q, by rw [Polynomial.eval_mul]; exact mul_ne_zero hp hq, ?_⟩
        rw [map_add, map_mul, Module.End.mul_apply, Module.End.mul_apply, hqw, map_zero, add_zero,
          ← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, hpu, map_zero]
      smul_mem' := by
        rintro a u ⟨p, hp, hpu⟩
        exact ⟨p, hp, by rw [map_smul, hpu, smul_zero]⟩ }
  have hvW : v ∉ W := by
    rintro ⟨p, hp, hpv⟩
    have h : Polynomial.aeval f p v = p.eval Λ • v :=
      Module.End.aeval_apply_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 hfv, hv.1⟩
    exact hv.1 ((smul_eq_zero.1 (h ▸ hpv)).resolve_left hp)
  have hspan : Submodule.span ℂ {v} ⊔ W = ⊤ := by
    rw [eq_top_iff, ← span_word_eq_top hv, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    rcases w with _ | ⟨a, w⟩
    · exact Submodule.mem_sup_left (by simp [word])
    · refine Submodule.mem_sup_right
        ⟨Polynomial.X - Polynomial.C (Λ - (a :: w).length), ?_, ?_⟩
      · simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_sub_cancel]
        exact Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
      · rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.sub_apply,
          Module.algebraMap_end_apply, sub_eq_zero]
        exact grading_smul_word ht hv (a :: w)
  have hle : ∀ N : Submodule (Yangian C ħ) V, N ≠ ⊤ → ∀ u ∈ N, u ∈ W := by
    intro N hN u hu
    obtain ⟨y, hy, w, ⟨p, hp, hpw⟩, rfl⟩ := Submodule.mem_sup.1 (hspan ▸ Submodule.mem_top : u ∈ _)
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    by_cases ha : a = 0
    · rw [ha, zero_smul, zero_add]
      exact ⟨p, hp, hpw⟩
    refine absurd (eq_top_iff.2 ?_) hN
    rw [← hv.2.2.2, Submodule.span_singleton_le_iff_mem]
    have h : Polynomial.aeval f p (a • v + w) = (p.eval Λ * a) • v := by
      rw [map_add, hpw, add_zero, map_smul,
        Module.End.aeval_apply_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 hfv, hv.1⟩,
        smul_smul, mul_comm]
    have h' : Polynomial.aeval f p (a • v + w) ∈ N := by
      have : Polynomial.aeval f p = Algebra.lsmul ℂ ℂ V (Polynomial.aeval (grading C ħ t) p) :=
        Polynomial.aeval_algHom_apply (Algebra.lsmul ℂ ℂ V) (grading C ħ t) p
      rw [this]
      exact N.smul_mem _ hu
    rw [h] at h'
    have h'' := N.smul_of_tower_mem (p.eval Λ * a)⁻¹ h'
    rwa [inv_smul_smul₀ (mul_ne_zero hp ha)] at h''
  intro hmem
  refine hvW ?_
  rw [sSup_eq_iSup'] at hmem
  exact Submodule.iSup_induction _ (motive := (· ∈ W)) hmem (fun N u hu => hle N N.2 u hu)
    W.zero_mem fun _ _ => W.add_mem

end Published2.Links.Yangian
