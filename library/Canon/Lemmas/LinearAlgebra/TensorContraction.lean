import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Tensors over a field whose contractions lie in given subspaces

Over a field, a tensor `t` of `M ⊗ N` is determined by its contractions with the linear forms on
one factor: expanding `t` along a basis of `M`, the coefficients are contractions of `t`.  Hence
a tensor all of whose contractions in the first factor lie in the range of a linear map
`g : N' → N` comes from `M ⊗ N'`, and likewise on the other side; a tensor whose contractions on
both sides lie in the ranges of `f : M' → M` and of an injective `g : N' → N` comes from
`M' ⊗ N'`.

## Main statements

* `TensorProduct.mem_range_lTensor_of_forall_dual`,
  `TensorProduct.mem_range_rTensor_of_forall_dual`: the one-sided statements.
* `TensorProduct.mem_range_map_of_forall_dual`: the two-sided statement.
-/

open scoped TensorProduct

namespace TensorProduct

variable {K M N M' N' : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N]
  [Module K N] [AddCommGroup M'] [Module K M'] [AddCommGroup N'] [Module K N']

/-- Over a field, a tensor of `M ⊗ N` all of whose contractions with linear forms on `M` lie in
the range of `g : N' → N` lies in the range of `id ⊗ g`. -/
theorem mem_range_lTensor_of_forall_dual (g : N' →ₗ[K] N) (t : M ⊗[K] N)
    (h : ∀ φ : Module.Dual K M, TensorProduct.lid K N (φ.rTensor N t) ∈ LinearMap.range g) :
    t ∈ LinearMap.range (g.lTensor M) := by
  classical
  let 𝒞 := Module.Basis.ofVectorSpace K M
  have ht : t = (equivFinsuppOfBasisLeft 𝒞).symm (equivFinsuppOfBasisLeft 𝒞 t) :=
    ((equivFinsuppOfBasisLeft 𝒞).symm_apply_apply t).symm
  rw [ht, equivFinsuppOfBasisLeft_symm_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨n', hn'⟩ := h (𝒞.coord i)
  rw [equivFinsuppOfBasisLeft_apply, ← hn']
  exact ⟨𝒞 i ⊗ₜ n', LinearMap.lTensor_tmul _ _ _ _⟩

/-- Over a field, a tensor of `M ⊗ N` all of whose contractions with linear forms on `N` lie in
the range of `f : M' → M` lies in the range of `f ⊗ id`. -/
theorem mem_range_rTensor_of_forall_dual (f : M' →ₗ[K] M) (t : M ⊗[K] N)
    (h : ∀ ψ : Module.Dual K N, TensorProduct.rid K M (ψ.lTensor M t) ∈ LinearMap.range f) :
    t ∈ LinearMap.range (f.rTensor N) := by
  classical
  let 𝒞 := Module.Basis.ofVectorSpace K N
  have ht : t = (equivFinsuppOfBasisRight 𝒞).symm (equivFinsuppOfBasisRight 𝒞 t) :=
    ((equivFinsuppOfBasisRight 𝒞).symm_apply_apply t).symm
  rw [ht, equivFinsuppOfBasisRight_symm_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨m', hm'⟩ := h (𝒞.coord i)
  rw [equivFinsuppOfBasisRight_apply, ← hm']
  exact ⟨m' ⊗ₜ 𝒞 i, LinearMap.rTensor_tmul _ _ _ _⟩

/-- Over a field, a tensor of `M ⊗ N` whose contractions with linear forms on `M` lie in the
range of an injective map `g : N' → N` and whose contractions with linear forms on `N` lie in
the range of `f : M' → M` lies in the range of `f ⊗ g`. -/
theorem mem_range_map_of_forall_dual (f : M' →ₗ[K] M) (g : N' →ₗ[K] N)
    (hg : Function.Injective g) (t : M ⊗[K] N)
    (h₁ : ∀ φ : Module.Dual K M, TensorProduct.lid K N (φ.rTensor N t) ∈ LinearMap.range g)
    (h₂ : ∀ ψ : Module.Dual K N, TensorProduct.rid K M (ψ.lTensor M t) ∈ LinearMap.range f) :
    t ∈ LinearMap.range (TensorProduct.map f g) := by
  obtain ⟨t', rfl⟩ := mem_range_lTensor_of_forall_dual g t h₁
  obtain ⟨r, hr⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hg)
  have h₃ : ∀ ψ' : Module.Dual K N', TensorProduct.rid K M (ψ'.lTensor M t') ∈
      LinearMap.range f := by
    intro ψ'
    have h := h₂ (ψ' ∘ₗ r)
    have e : (ψ' ∘ₗ r).lTensor M (g.lTensor M t') = ψ'.lTensor M t' := by
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearMap.comp_assoc, hr,
        LinearMap.comp_id]
    rwa [e] at h
  obtain ⟨t'', rfl⟩ := mem_range_rTensor_of_forall_dual f t' h₃
  refine ⟨t'', ?_⟩
  rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor]

end TensorProduct
