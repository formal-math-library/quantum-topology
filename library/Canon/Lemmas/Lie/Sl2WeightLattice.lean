import Canon.Lemmas.Lie.Sl2Weyl
import Canon.Lemmas.Lie.WeightLattice

/-!
# The weight lattice and the root lattice of `sl₂`

A linear form on the Cartan subalgebra of `sl₂` lies in the weight lattice exactly when its value
at `h` is an integer, and in the root lattice exactly when this value is an even integer.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.Sl2Chevalley

open SpecialLinear LieModule LieAlgebra.IsKilling Module

variable (K : Type*) [Field K] [CharZero K]

/-- A linear form on the Cartan subalgebra of `sl₂` lies in the weight lattice exactly when its
value at `h` is an integer. -/
theorem mem_weightLattice_iff (μ : Dual K (cartan K)) :
    μ ∈ weightLattice (cartan K) ↔ ∃ n : ℤ, μ (hCartan K) = n := by
  constructor
  · intro hμ
    refine (exists_root_apply_two K).elim fun α hα => (hμ α).elim fun n hn => ⟨n, ?_⟩
    rw [apply_coroot, hα, div_self two_ne_zero, one_mul] at hn
    exact hn
  · rintro ⟨n, hn⟩ α
    change ∃ m : ℤ, μ (coroot α.1) = m
    rw [apply_coroot, hn]
    refine (root_apply_hCartan K α).elim (fun h => ⟨n, ?_⟩) fun h => ⟨-n, ?_⟩
    · rw [h, div_self two_ne_zero, one_mul]
    · rw [h, neg_div, div_self two_ne_zero, neg_one_mul, Int.cast_neg]

/-- A linear form on the Cartan subalgebra of `sl₂` lies in the root lattice exactly when its
value at `h` is an even integer. -/
theorem mem_rootLattice_iff (μ : Dual K (cartan K)) :
    μ ∈ rootLattice (cartan K) ↔ ∃ n : ℤ, μ (hCartan K) = 2 * n := by
  constructor
  · intro hμ
    induction hμ using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨α, rfl⟩ := hx
      refine (root_apply_hCartan K α).elim (fun h => ⟨1, ?_⟩) fun h => ⟨-1, ?_⟩
      · exact h.trans (by norm_num)
      · exact h.trans (by norm_num)
    | zero => exact ⟨0, by rw [LinearMap.zero_apply, Int.cast_zero, mul_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨m, hm⟩ := hx
      obtain ⟨n, hn⟩ := hy
      exact ⟨m + n, by rw [LinearMap.add_apply, hm, hn, Int.cast_add, mul_add]⟩
    | neg x _ hx =>
      obtain ⟨m, hm⟩ := hx
      exact ⟨-m, by rw [LinearMap.neg_apply, hm, Int.cast_neg, mul_neg]⟩
  · rintro ⟨n, hn⟩
    refine (exists_root_apply_two K).elim fun α hα => ?_
    have h1 : μ = n • (rootSystem (cartan K)).root α := by
      apply dual_ext
      have h2 : (rootSystem (cartan K)).root α (hCartan K) = 2 := hα
      rw [hn, LinearMap.smul_apply, h2, zsmul_eq_mul, mul_comm]
    rw [h1]
    exact zsmul_mem (root_mem_rootLattice (cartan K) α) n

end LieAlgebra.Sl2Chevalley
