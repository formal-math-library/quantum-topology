/-
Maps of a Lie algebra that act by scalars on the parts of a grading.
-/
import Mathlib.Algebra.Lie.Derivation.Killing
import Mathlib.LinearAlgebra.DirectSum.Finite

/-!
# Scalar maps on the parts of a decomposition

A decomposition of a module and a scalar for each part give an endomorphism. For a Lie algebra it
is a derivation when the scalars add along the bracket, hence inner when the Killing form is
nondegenerate, and an automorphism when they multiply.

## Main results

* `LieAlgebra.exists_ad_eq_smul`: additive scalars are given by an inner derivation.
* `LieAlgebra.exists_lieEquiv_eq_smul`: multiplicative scalars are given by an automorphism.
* `Module.End.maxGenEigenspace_le_of_eq_smul`: a scalar met in one part only.
-/

noncomputable section

open Module Module.End

namespace Module.End

variable {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- An endomorphism with given scalars on the parts of a decomposition. -/
theorem exists_eq_smul (V : ι → Submodule K M) (hi : iSupIndep V) (ht : ⨆ i, V i = ⊤) (f : ι → K) :
    ∃ D : Module.End K M, ∀ i, ∀ y ∈ V i, D y = f i • y := by
  classical
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi ht
  refine ⟨(DirectSum.toModule K ι M fun i ↦ f i • (V i).subtype) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap V) hint).symm.toLinearMap, fun i y hy ↦ ?_⟩
  have h1 : (LinearEquiv.ofBijective (DirectSum.coeLinearMap V) hint).symm y =
      DirectSum.lof K ι (fun i ↦ V i) i ⟨y, hy⟩ := by
    rw [LinearEquiv.symm_apply_eq, DirectSum.lof_eq_of]
    exact (DirectSum.coeLinearMap_of V i ⟨y, hy⟩).symm
  simp [h1]

/-- When an endomorphism acts by scalars on the parts of a decomposition and `c` is met in one
part only, the generalised eigenvectors of `c` lie in that part. -/
theorem maxGenEigenspace_le_of_eq_smul (T : Module.End K M) (V : ι → Submodule K M)
    (ht : ⨆ i, V i = ⊤) (f : ι → K) (hT : ∀ i, ∀ y ∈ V i, T y = f i • y) (i₀ : ι) (c : K)
    (hc : ∀ i, i ≠ i₀ → V i ≠ ⊥ → f i ≠ c) (hi₀ : ∀ y ∈ V i₀, T y = c • y) :
    T.maxGenEigenspace c ≤ V i₀ := by
  intro y hy
  have hle : ⨆ i, V i ≤ V i₀ ⊔ ⨆ (a : K) (_ : a ≠ c), T.maxGenEigenspace a := by
    refine iSup_le fun i ↦ ?_
    rcases eq_or_ne i i₀ with rfl | hne
    · exact le_sup_left
    rcases eq_or_ne (V i) ⊥ with hb | hb
    · rw [hb]; exact bot_le
    refine le_sup_of_le_right (le_iSup₂_of_le (f i) (hc i hne hb) fun z hz ↦ ?_)
    exact eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.mpr (hT i z hz))
  obtain ⟨p, hp, q, hq, hpq⟩ :=
    Submodule.mem_sup.1 (hle (ht ▸ Submodule.mem_top : y ∈ ⨆ i, V i))
  have hpc : p ∈ T.maxGenEigenspace c :=
    eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.mpr (hi₀ p hp))
  have hqc : q ∈ T.maxGenEigenspace c := by
    rw [eq_sub_of_add_eq' hpq]
    exact sub_mem hy hpc
  have hq0 : q = 0 :=
    Submodule.disjoint_def.1 (independent_maxGenEigenspace T c) q hqc hq
  rwa [← hpq, hq0, add_zero]

end Module.End

namespace LieAlgebra

variable {K L ι : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- Scalars that add along the bracket are given by an inner derivation. -/
theorem exists_ad_eq_smul [FiniteDimensional K L] [IsKilling K L] (V : ι → Submodule K L)
    (hi : iSupIndep V) (ht : ⨆ i, V i = ⊤) (f : ι → K)
    (hf : ∀ i j, ∀ u ∈ V i, ∀ v ∈ V j, ⁅u, v⁆ ≠ 0 → ∃ k, ⁅u, v⁆ ∈ V k ∧ f k = f i + f j) :
    ∃ s : L, ∀ i, ∀ y ∈ V i, ⁅s, y⁆ = f i • y := by
  obtain ⟨D, hD⟩ := Module.End.exists_eq_smul V hi ht f
  have hder : ∀ y z : L, D ⁅y, z⁆ = ⁅y, D z⁆ - ⁅z, D y⁆ := by
    intro y z
    have hy : y ∈ ⨆ i, V i := by rw [ht]; trivial
    have hz : z ∈ ⨆ i, V i := by rw [ht]; trivial
    induction hy using Submodule.iSup_induction' with
    | zero => simp
    | add u v _ _ hu hv => simp only [add_lie, map_add, lie_add, hu, hv]; abel
    | mem a u hu =>
      induction hz using Submodule.iSup_induction' with
      | zero => simp
      | add v w _ _ hv hw => simp only [add_lie, map_add, lie_add, hv, hw]; abel
      | mem b v hv =>
        rw [hD _ _ hu, hD _ _ hv, lie_smul, lie_smul, ← lie_skew v u, smul_neg, sub_neg_eq_add]
        by_cases h0 : ⁅u, v⁆ = 0
        · simp [h0]
        · obtain ⟨k, hk, hfk⟩ := hf a b u hu v hv h0
          rw [hD _ _ hk, hfk, add_smul, add_comm]
  obtain ⟨s, hs⟩ := LieDerivation.IsKilling.exists_eq_ad (⟨D, hder⟩ : LieDerivation K L L)
  refine ⟨s, fun i y hy ↦ ?_⟩
  have := DFunLike.congr_fun hs y
  rw [← LieDerivation.coeFn_coe, LieDerivation.coe_ad_apply_eq_ad_apply, ad_apply] at this
  exact this.trans (hD i y hy)

/-- Nonzero scalars that multiply along the bracket are given by an automorphism. -/
theorem exists_lieEquiv_eq_smul (V : ι → Submodule K L)
    (hi : iSupIndep V) (ht : ⨆ i, V i = ⊤) (f : ι → K) (hne : ∀ i, f i ≠ 0)
    (hf : ∀ i j, ∀ u ∈ V i, ∀ v ∈ V j, ⁅u, v⁆ ≠ 0 → ∃ k, ⁅u, v⁆ ∈ V k ∧ f k = f i * f j) :
    ∃ G : L ≃ₗ⁅K⁆ L, ∀ i, ∀ y ∈ V i, G y = f i • y := by
  obtain ⟨D, hD⟩ := Module.End.exists_eq_smul V hi ht f
  obtain ⟨D', hD'⟩ := Module.End.exists_eq_smul V hi ht fun i ↦ (f i)⁻¹
  have hmem : ∀ y, y ∈ ⨆ i, V i := fun y ↦ by rw [ht]; trivial
  have hinv : ∀ y, D' (D y) = y ∧ D (D' y) = y := by
    intro y
    induction hmem y using Submodule.iSup_induction' with
    | zero => simp
    | add u v _ _ hu hv => simp [map_add, hu, hv]
    | mem i u hu =>
      rw [hD i u hu, hD' i u hu, map_smul, map_smul, hD i u hu, hD' i u hu, smul_smul, smul_smul,
        mul_inv_cancel₀ (hne i), inv_mul_cancel₀ (hne i), one_smul]
      exact ⟨rfl, rfl⟩
  have hlie : ∀ y z : L, D ⁅y, z⁆ = ⁅D y, D z⁆ := by
    intro y z
    induction hmem y using Submodule.iSup_induction' with
    | zero => simp
    | add u v _ _ hu hv => simp only [add_lie, map_add, hu, hv]
    | mem a u hu =>
      induction hmem z using Submodule.iSup_induction' with
      | zero => simp
      | add v w _ _ hv hw => simp only [map_add, lie_add, hv, hw]
      | mem b v hv =>
        rw [hD _ _ hu, hD _ _ hv, lie_smul, smul_lie, smul_smul]
        by_cases h0 : ⁅u, v⁆ = 0
        · simp [h0]
        · obtain ⟨k, hk, hfk⟩ := hf a b u hu v hv h0
          rw [hD _ _ hk, hfk, mul_comm]
  exact ⟨{ D with
    map_lie' := fun {y z} ↦ hlie y z
    invFun := D'
    left_inv := fun y ↦ (hinv y).1
    right_inv := fun y ↦ (hinv y).2 }, hD⟩

end LieAlgebra
