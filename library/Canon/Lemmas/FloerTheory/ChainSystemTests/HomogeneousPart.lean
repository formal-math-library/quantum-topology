/-
The homogeneous part of an equivariant chain homotopy.
-/
import Canon.FloerAnalysis.Naturality.ChainSystem
import Canon.Lemmas.LinearAlgebra.InternalSum

/-!
# Homotopies of degree one

For graded complexes and maps of degree zero the part of degree one of an equivariant chain homotopy
is an equivariant chain homotopy.

## Main results

* `FloerAnalysis.exists_homogeneous_homotopy`
-/

open DirectSum

namespace FloerAnalysis

variable {A R M M' : Type*} [DecidableEq A] [AddCommGroup A] [CommRing R] [AddCommGroup M]
  [Module R M] [AddCommGroup M'] [Module R M'] {𝒜 : A → Submodule R M} {ℬ : A → Submodule R M'}
  [Decomposition 𝒜] [Decomposition ℬ]

/-- A linear map has a part of any degree. -/
theorem exists_homogeneousPart (𝒜 : A → Submodule R M) (ℬ : A → Submodule R M') [Decomposition 𝒜]
    [Decomposition ℬ] (H : M →ₗ[R] M') (c : A) :
    ∃ K : M →ₗ[R] M', ∀ i, ∀ v ∈ 𝒜 i, K v = decompose ℬ (H v) (i + c) := by
  refine ⟨toModule R A M' (fun i => (ℬ (i + c)).subtype ∘ₗ component R A (fun i => ℬ i) (i + c) ∘ₗ
    (decomposeLinearEquiv ℬ).toLinearMap ∘ₗ H ∘ₗ (𝒜 i).subtype) ∘ₗ
    (decomposeLinearEquiv 𝒜).toLinearMap, fun i v hv => ?_⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, decomposeLinearEquiv_apply,
    decompose_of_mem 𝒜 hv]
  exact toModule_lof R i _

/-- **For graded complexes and maps of degree zero an equivariant chain homotopy can be chosen of
the degree opposite to that of the differentials.** -/
theorem exists_homogeneous_homotopy {U δ : Module.End R M} {U' δ' : Module.End R M'}
    {φ ψ : M →ₗ[R] M'} {c u : A} (hU : ∀ i, ∀ v ∈ 𝒜 i, U v ∈ 𝒜 (i + u))
    (hδ : ∀ i, ∀ v ∈ 𝒜 i, δ v ∈ 𝒜 (i + -c)) (hU' : ∀ i, ∀ v ∈ ℬ i, U' v ∈ ℬ (i + u))
    (hδ' : ∀ i, ∀ v ∈ ℬ i, δ' v ∈ ℬ (i + -c)) (hφ : ∀ i, ∀ v ∈ 𝒜 i, φ v ∈ ℬ i)
    (hψ : ∀ i, ∀ v ∈ 𝒜 i, ψ v ∈ ℬ i) (h : AreEquivariantlyHomotopic U δ U' δ' φ ψ) :
    ∃ H : M →ₗ[R] M', (∀ i, ∀ v ∈ 𝒜 i, H v ∈ ℬ (i + c)) ∧ H ∘ₗ U = U' ∘ₗ H ∧
      φ - ψ = δ' ∘ₗ H + H ∘ₗ δ := by
  obtain ⟨-, -, H, hH, e⟩ := h
  obtain ⟨K, hK⟩ := exists_homogeneousPart 𝒜 ℬ H c
  refine ⟨K, fun i v hv => by rw [hK i v hv]; exact SetLike.coe_mem _,
    decompose_lhom_ext 𝒜 fun i => LinearMap.ext fun v => ?_,
    decompose_lhom_ext 𝒜 fun i => LinearMap.ext fun v => ?_⟩
  · have h1 := LinearMap.congr_fun hH v
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h1 ⊢
    rw [hK _ _ (hU i v v.2), hK i v v.2, h1, 
      ← coe_decompose_map ℬ ℬ (add_left_injective u) hU' _ (add_right_comm i c u)]
  · have h1 := LinearMap.congr_fun e v
    have h2 : (φ - ψ) v ∈ ℬ i := sub_mem (hφ i v v.2) (hψ i v v.2)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, Submodule.subtype_apply] at h1 ⊢
    rw [hK _ _ (hδ i v v.2), hK i v v.2, 
      ← coe_decompose_map ℬ ℬ (add_left_injective (-c)) hδ' _ rfl, neg_add_cancel_right,
      add_neg_cancel_right, ← Submodule.coe_add, ← DirectSum.add_apply, ← decompose_add, ← h1,
      decompose_of_mem_same _ h2]

end FloerAnalysis
