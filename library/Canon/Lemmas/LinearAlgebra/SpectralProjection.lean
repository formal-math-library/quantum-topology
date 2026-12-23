/-
Spectral projections and functions of a diagonalisable endomorphism.
-/
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Spectral projections of an endomorphism

For an endomorphism `h` of a finite-dimensional vector space, the Lagrange basis polynomials of
the set of eigenvalues of `h`, evaluated at `h`, are the spectral projections of `h`: they fix the
eigenvectors of one eigenvalue and kill those of the others.  Summing them with coefficients
gives the operators `φ(h)` and, on a tensor product, `φ(h ⊗ 1, 1 ⊗ h')`, which act as scalars on
eigenvectors; for operators whose eigenvectors span the space this determines them.

## Main definitions

* `Module.End.eigenProj h μ`: the spectral projection of `h` at the eigenvalue `μ`.
* `Module.End.spectralFun h φ`: the operator `φ(h)`.
* `Module.End.spectralFun₂ h h' φ`: the operator `φ(h ⊗ 1, 1 ⊗ h')` on the tensor product.

## Main results

* `Module.End.spectralFun_apply_of_apply_eq_smul`, `Module.End.spectralFun₂_apply_tmul`: the
  values on eigenvectors.
* `Module.End.ext_of_iSup_eigenspace`, `Module.End.ext_tmul_of_iSup_eigenspace`: linear maps are
  determined by their values on eigenvectors when these span.
-/

open scoped TensorProduct

namespace Module.End

variable {K V W M : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [AddCommGroup M] [Module K M]

open Classical in
/-- The spectral projection of an endomorphism `h` of a finite-dimensional vector space at an
eigenvalue `μ`: the polynomial in `h` given by the Lagrange basis polynomial at `μ` with respect
to the set of all eigenvalues of `h`. It fixes the eigenvectors of eigenvalue `μ` and kills the
eigenvectors of the other eigenvalues; when the eigenvectors of `h` span the space, it is the
projection onto the `μ`-eigenspace along the sum of the other eigenspaces. -/
noncomputable def eigenProj (h : Module.End K V) (μ : h.Eigenvalues) : Module.End K V :=
  Polynomial.aeval h (Lagrange.basis Finset.univ (fun ν : h.Eigenvalues => (ν : K)) μ)

/-- A spectral projection fixes the eigenvectors of its eigenvalue. -/
theorem eigenProj_apply_self (h : Module.End K V) (μ : h.Eigenvalues) {v : V}
    (hv : h v = (μ : K) • v) : eigenProj h μ v = v := by
  classical
  have hinj : Set.InjOn (fun ν : h.Eigenvalues => (ν : K)) (Finset.univ : Finset h.Eigenvalues) :=
    fun a _ b _ hab => Subtype.ext hab
  rw [eigenProj, aeval_apply_of_mem_apply_eq_smul hv]
  rw [Lagrange.eval_basis_self hinj (Finset.mem_univ μ), one_smul]

/-- A spectral projection kills the eigenvectors of the other eigenvalues. -/
theorem eigenProj_apply_of_ne (h : Module.End K V) (μ : h.Eigenvalues) {ν : K} {v : V}
    (hv : h v = ν • v) (hμ : (μ : K) ≠ ν) : eigenProj h μ v = 0 := by
  classical
  rcases eq_or_ne v 0 with rfl | hne
  · simp
  have hν : h.HasEigenvalue ν :=
    hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr hv, hne⟩
  rw [eigenProj, aeval_apply_of_mem_apply_eq_smul hv]
  let ν' : h.Eigenvalues := ⟨ν, hν⟩
  have hne' : μ ≠ ν' := fun e => hμ (congrArg Subtype.val e)
  have := Lagrange.eval_basis_of_ne (v := fun ν : h.Eigenvalues => (ν : K)) hne'
    (Finset.mem_univ ν')
  rw [show ν = (ν' : K) from rfl, this, zero_smul]

/-- The operator `φ(h)` for an endomorphism `h` of a finite-dimensional vector space and a
function `φ` on the field: the sum over the eigenvalues `μ` of `h` of `φ μ` times the spectral
projection at `μ`. It acts on each eigenvector of eigenvalue `μ` as the scalar `φ μ`. -/
noncomputable def spectralFun (h : Module.End K V) (φ : K → K) : Module.End K V :=
  ∑ μ : h.Eigenvalues, φ μ • eigenProj h μ

/-- `φ(h)` acts on an eigenvector of `h` of eigenvalue `ν` as the scalar `φ ν`. -/
theorem spectralFun_apply_of_apply_eq_smul (h : Module.End K V) (φ : K → K) {ν : K} {v : V}
    (hv : h v = ν • v) : spectralFun h φ v = φ ν • v := by
  classical
  rcases eq_or_ne v 0 with rfl | hne
  · simp
  have hν : h.HasEigenvalue ν :=
    hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr hv, hne⟩
  let ν' : h.Eigenvalues := ⟨ν, hν⟩
  rw [spectralFun, LinearMap.sum_apply, Finset.sum_eq_single ν']
  · rw [LinearMap.smul_apply, eigenProj_apply_self h ν' hv]
    rfl
  · intro μ _ hμ
    rw [LinearMap.smul_apply, eigenProj_apply_of_ne h μ hv (fun e => hμ (Subtype.ext e)),
      smul_zero]
  · intro hn
    exact absurd (Finset.mem_univ _) hn

/-- The operator `φ(h ⊗ 1, 1 ⊗ h')` on a tensor product of two finite-dimensional vector spaces
with endomorphisms `h` and `h'`, for a function `φ` of two variables: the sum over the
eigenvalues `μ` of `h` and `ν` of `h'` of `φ μ ν` times the tensor product of the spectral
projections at `μ` and at `ν`. It acts on `v ⊗ w`, for eigenvectors `v` of `h` and `w` of `h'`
of eigenvalues `μ` and `ν`, as the scalar `φ μ ν`. -/
noncomputable def spectralFun₂ (h : Module.End K V) (h' : Module.End K W) (φ : K → K → K) :
    Module.End K (V ⊗[K] W) :=
  ∑ μ : h.Eigenvalues, ∑ ν : h'.Eigenvalues,
    φ μ ν • TensorProduct.map (eigenProj h μ) (eigenProj h' ν)

/-- `φ(h ⊗ 1, 1 ⊗ h')` acts on the tensor product of two eigenvectors as a scalar. -/
theorem spectralFun₂_apply_tmul (h : Module.End K V) (h' : Module.End K W) (φ : K → K → K)
    {μ ν : K} {v : V} {w : W} (hv : h v = μ • v) (hw : h' w = ν • w) :
    spectralFun₂ h h' φ (v ⊗ₜ[K] w) = φ μ ν • (v ⊗ₜ[K] w) := by
  classical
  rcases eq_or_ne v 0 with rfl | hne
  · simp
  rcases eq_or_ne w 0 with rfl | hne'
  · simp
  have hμ : h.HasEigenvalue μ :=
    hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr hv, hne⟩
  have hν : h'.HasEigenvalue ν :=
    hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr hw, hne'⟩
  let μ₀ : h.Eigenvalues := ⟨μ, hμ⟩
  let ν₀ : h'.Eigenvalues := ⟨ν, hν⟩
  rw [spectralFun₂, LinearMap.sum_apply, Finset.sum_eq_single μ₀]
  · rw [LinearMap.sum_apply, Finset.sum_eq_single ν₀]
    · rw [LinearMap.smul_apply, TensorProduct.map_tmul, eigenProj_apply_self h μ₀ hv,
        eigenProj_apply_self h' ν₀ hw]
      rfl
    · intro ν' _ hν'
      rw [LinearMap.smul_apply, TensorProduct.map_tmul,
        eigenProj_apply_of_ne h' ν' hw (fun e => hν' (Subtype.ext e)), TensorProduct.tmul_zero,
        smul_zero]
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · intro μ' _ hμ'
    rw [LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun ν' _ => ?_
    rw [LinearMap.smul_apply, TensorProduct.map_tmul,
      eigenProj_apply_of_ne h μ' hv (fun e => hμ' (Subtype.ext e)), TensorProduct.zero_tmul,
      smul_zero]
  · intro hn
    exact absurd (Finset.mem_univ _) hn

omit [FiniteDimensional K V] in
/-- Two linear maps that agree on the eigenvectors of an endomorphism whose eigenvectors span
the space are equal. -/
theorem ext_of_iSup_eigenspace {h : Module.End K V} (hh : ⨆ μ : K, eigenspace h μ = ⊤)
    {f g : V →ₗ[K] M} (hfg : ∀ (μ : K) (v : V), h v = μ • v → f v = g v) : f = g := by
  have hle : (⊤ : Submodule K V) ≤ LinearMap.eqLocus f g := by
    rw [← hh]
    refine iSup_le fun μ v hv => ?_
    exact hfg μ v (mem_eigenspace_iff.mp hv)
  ext v
  exact hle (Submodule.mem_top (x := v))

omit [FiniteDimensional K V] [FiniteDimensional K W] in
/-- Two linear maps on a tensor product that agree on the tensors `v ⊗ w` of eigenvectors of two
endomorphisms whose eigenvectors span are equal. -/
theorem ext_tmul_of_iSup_eigenspace {h : Module.End K V} {h' : Module.End K W}
    (hh : ⨆ μ : K, eigenspace h μ = ⊤) (hh' : ⨆ μ : K, eigenspace h' μ = ⊤)
    {f g : V ⊗[K] W →ₗ[K] M}
    (hfg : ∀ (μ ν : K) (v : V) (w : W), h v = μ • v → h' w = ν • w →
      f (v ⊗ₜ[K] w) = g (v ⊗ₜ[K] w)) : f = g := by
  apply TensorProduct.ext
  refine ext_of_iSup_eigenspace hh fun μ v hv => ?_
  refine ext_of_iSup_eigenspace hh' fun ν w hw => ?_
  exact hfg μ ν v w hv hw

omit [FiniteDimensional K V] [FiniteDimensional K W] in
/-- Two linear maps on a threefold tensor product `(U ⊗ V) ⊗ W` that agree on the tensors
`(u ⊗ v) ⊗ w` of eigenvectors of three endomorphisms whose eigenvectors span are equal. -/
theorem ext_tmul_tmul_of_iSup_eigenspace {U : Type*} [AddCommGroup U] [Module K U]
    {h₀ : Module.End K U} {h : Module.End K V} {h' : Module.End K W}
    (hh₀ : ⨆ μ : K, eigenspace h₀ μ = ⊤) (hh : ⨆ μ : K, eigenspace h μ = ⊤)
    (hh' : ⨆ μ : K, eigenspace h' μ = ⊤) {f g : (U ⊗[K] V) ⊗[K] W →ₗ[K] M}
    (hfg : ∀ (κ μ ν : K) (u : U) (v : V) (w : W), h₀ u = κ • u → h v = μ • v → h' w = ν • w →
      f ((u ⊗ₜ[K] v) ⊗ₜ[K] w) = g ((u ⊗ₜ[K] v) ⊗ₜ[K] w)) : f = g := by
  apply TensorProduct.ext
  apply TensorProduct.ext
  refine ext_of_iSup_eigenspace hh₀ fun κ u hu => ?_
  refine ext_of_iSup_eigenspace hh fun μ v hv => ?_
  refine ext_of_iSup_eigenspace hh' fun ν w hw => ?_
  exact hfg κ μ ν u v w hu hv hw

omit [FiniteDimensional K V] [FiniteDimensional K W] in
/-- Two linear maps on a threefold tensor product `U ⊗ (V ⊗ W)` that agree on the tensors
`u ⊗ (v ⊗ w)` of eigenvectors of three endomorphisms whose eigenvectors span are equal. -/
theorem ext_tmul_tmul_of_iSup_eigenspace' {U : Type*} [AddCommGroup U] [Module K U]
    {h₀ : Module.End K U} {h : Module.End K V} {h' : Module.End K W}
    (hh₀ : ⨆ μ : K, eigenspace h₀ μ = ⊤) (hh : ⨆ μ : K, eigenspace h μ = ⊤)
    (hh' : ⨆ μ : K, eigenspace h' μ = ⊤) {f g : U ⊗[K] (V ⊗[K] W) →ₗ[K] M}
    (hfg : ∀ (κ μ ν : K) (u : U) (v : V) (w : W), h₀ u = κ • u → h v = μ • v → h' w = ν • w →
      f (u ⊗ₜ[K] (v ⊗ₜ[K] w)) = g (u ⊗ₜ[K] (v ⊗ₜ[K] w))) : f = g := by
  apply TensorProduct.ext
  refine ext_of_iSup_eigenspace hh₀ fun κ u hu => ?_
  apply TensorProduct.ext
  refine ext_of_iSup_eigenspace hh fun μ v hv => ?_
  refine ext_of_iSup_eigenspace hh' fun ν w hw => ?_
  exact hfg κ μ ν u v w hu hv hw

/-- Tensor products of linear maps intertwining endomorphisms intertwine the operators
`φ(h₁ ⊗ 1, 1 ⊗ h₂)`, when the eigenvectors of the endomorphisms of the sources span. -/
theorem map_comp_spectralFun₂_of_comp_eq {V' W' : Type*} [AddCommGroup V'] [Module K V']
    [FiniteDimensional K V'] [AddCommGroup W'] [Module K W'] [FiniteDimensional K W']
    {h₁ : Module.End K V} {h₂ : Module.End K W} {h₁' : Module.End K V'} {h₂' : Module.End K W'}
    (hh₁ : ⨆ μ : K, eigenspace h₁ μ = ⊤) (hh₂ : ⨆ μ : K, eigenspace h₂ μ = ⊤)
    {f : V →ₗ[K] V'} {g : W →ₗ[K] W'} (hf : f ∘ₗ h₁ = h₁' ∘ₗ f) (hg : g ∘ₗ h₂ = h₂' ∘ₗ g)
    (φ : K → K → K) :
    TensorProduct.map f g ∘ₗ spectralFun₂ h₁ h₂ φ =
      spectralFun₂ h₁' h₂' φ ∘ₗ TensorProduct.map f g := by
  refine ext_tmul_of_iSup_eigenspace hh₁ hh₂ fun μ ν v w hv hw => ?_
  have hfv : h₁' (f v) = μ • f v := by
    have := LinearMap.congr_fun hf v
    simp only [LinearMap.comp_apply] at this
    rw [← this, hv, map_smul]
  have hgw : h₂' (g w) = ν • g w := by
    have := LinearMap.congr_fun hg w
    simp only [LinearMap.comp_apply] at this
    rw [← this, hw, map_smul]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, spectralFun₂_apply_tmul h₁ h₂ φ hv hw,
    TensorProduct.map_tmul, spectralFun₂_apply_tmul h₁' h₂' φ hfv hgw, map_smul,
    TensorProduct.map_tmul]

/-- The operators `φ(h ⊗ 1, 1 ⊗ h')` multiply as the functions do, when the eigenvectors of both
endomorphisms span. -/
theorem spectralFun₂_mul {h : Module.End K V} {h' : Module.End K W}
    (hh : ⨆ μ : K, eigenspace h μ = ⊤) (hh' : ⨆ μ : K, eigenspace h' μ = ⊤) (φ ψ : K → K → K) :
    spectralFun₂ h h' φ * spectralFun₂ h h' ψ = spectralFun₂ h h' fun μ ν => φ μ ν * ψ μ ν := by
  refine ext_tmul_of_iSup_eigenspace hh hh' fun μ ν v w hv hw => ?_
  rw [Module.End.mul_apply, spectralFun₂_apply_tmul h h' ψ hv hw, map_smul,
    spectralFun₂_apply_tmul h h' φ hv hw, spectralFun₂_apply_tmul h h' _ hv hw, smul_smul,
    mul_comm]

/-- The operator `φ(h ⊗ 1, 1 ⊗ h')` of the constant function `1` is the identity, when the
eigenvectors of both endomorphisms span. -/
theorem spectralFun₂_one {h : Module.End K V} {h' : Module.End K W}
    (hh : ⨆ μ : K, eigenspace h μ = ⊤) (hh' : ⨆ μ : K, eigenspace h' μ = ⊤) :
    spectralFun₂ h h' (fun _ _ => 1) = 1 := by
  refine ext_tmul_of_iSup_eigenspace hh hh' fun μ ν v w hv hw => ?_
  rw [spectralFun₂_apply_tmul h h' _ hv hw, one_smul, Module.End.one_apply]

end Module.End
