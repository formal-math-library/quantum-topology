/-
The coevaluation of a finitely generated projective module.
-/
import Mathlib.LinearAlgebra.Coevaluation
import Mathlib.LinearAlgebra.Contraction

/-!
# The coevaluation of a finitely generated projective module

For a finitely generated projective module `M` over a commutative ring `R` the canonical map
`M* ⊗ M → End M` is bijective (`dualTensorHomEquiv`).  The element of `M ⊗ M*` that corresponds
to the identity is the coevaluation element `∑ vⱼ ⊗ fⱼ`, for any finite family with
`v = ∑ fⱼ(v) vⱼ`; with the evaluation `M* ⊗ M → R` it satisfies the two zigzag identities, so
that `M*` is a dual of `M`.  Mathlib's `coevaluation` is the case of a vector space of finite
dimension.

* `Module.projectiveCoevaluation R M : R →ₗ[R] M ⊗[R] Module.Dual R M`.
* `Module.contractLeft_assoc_projectiveCoevaluation`,
  `Module.contractLeft_assoc_projectiveCoevaluation'`: the zigzag identities.
* `Module.projectiveCoevaluationElement_eq_sum`: the coevaluation element decomposes along a
  decomposition of the identity into idempotents.
* `Module.projectiveCoevaluationElement_eq_sum_basis`: for a finite basis `b` the coevaluation
  element is `∑ b i ⊗ b.coord i`.
* `Module.projectiveCoevaluation_eq_coevaluation`: over a field it is Mathlib's `coevaluation`.
-/

open TensorProduct

namespace Module

variable (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]

section Tensor

variable {R M}

/-- Contracting the middle factors of `s ⊗ v`, for a tensor `s = ∑ w ⊗ f` of `M ⊗ M*`, gives
the value at `v` of the endomorphism `∑ f(·) w` of `s`. -/
theorem lTensor_contractLeft_assoc_tmul (s : M ⊗[R] Module.Dual R M) (v : M) :
    (contractLeft R M).lTensor M (TensorProduct.assoc R M (Module.Dual R M) M (s ⊗ₜ[R] v)) =
      dualTensorHom R M M (TensorProduct.comm R M (Module.Dual R M) s) v ⊗ₜ[R] (1 : R) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul w f =>
    rw [TensorProduct.comm_tmul, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
      contractLeft_apply, dualTensorHom_apply, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  | add a b ha hb =>
    rw [TensorProduct.add_tmul, map_add, map_add, ha, hb, map_add, map_add,
      LinearMap.add_apply, TensorProduct.add_tmul]

/-- Contracting the first two factors of `g ⊗ s`, for a tensor `s = ∑ w ⊗ f` of `M ⊗ M*`,
gives the composite of `g` with the endomorphism `∑ f(·) w` of `s`. -/
theorem rTensor_contractLeft_assoc_symm_tmul (g : Module.Dual R M)
    (s : M ⊗[R] Module.Dual R M) :
    (contractLeft R M).rTensor (Module.Dual R M)
        ((TensorProduct.assoc R (Module.Dual R M) M (Module.Dual R M)).symm (g ⊗ₜ[R] s)) =
      (1 : R) ⊗ₜ[R] (g ∘ₗ dualTensorHom R M M (TensorProduct.comm R M (Module.Dual R M) s)) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul w f =>
    rw [TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
      contractLeft_apply]
    have h : g ∘ₗ dualTensorHom R M M (f ⊗ₜ[R] w) = g w • f := by
      ext v
      rw [LinearMap.comp_apply, dualTensorHom_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul, smul_eq_mul, mul_comm]
    rw [h, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add a b ha hb =>
    rw [TensorProduct.tmul_add, map_add, map_add, ha, hb, map_add, map_add, LinearMap.comp_add,
      TensorProduct.tmul_add]

/-- Acting on a tensor `s = ∑ w ⊗ f` of `M ⊗ M*` by `α` on the first factor and by the
transpose of `β` on the second composes its endomorphism `∑ f(·) w` with `α` on the left and
with `β` on the right. -/
theorem dualTensorHom_comm_map_transpose (α β : Module.End R M)
    (s : M ⊗[R] Module.Dual R M) :
    dualTensorHom R M M (TensorProduct.comm R M (Module.Dual R M)
        (TensorProduct.map α (Module.Dual.transpose (R := R) β) s)) =
      α ∘ₗ dualTensorHom R M M (TensorProduct.comm R M (Module.Dual R M) s) ∘ₗ β := by
  induction s using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, LinearMap.zero_comp, LinearMap.comp_zero]
  | tmul v f =>
    refine LinearMap.ext fun w => ?_
    rw [TensorProduct.map_tmul, TensorProduct.comm_tmul, dualTensorHom_apply,
      Module.Dual.transpose_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, TensorProduct.comm_tmul, dualTensorHom_apply, map_smul]
  | add s s' hs hs' =>
    rw [map_add, map_add, map_add, hs, hs', map_add, map_add, LinearMap.add_comp,
      LinearMap.comp_add]

end Tensor

variable [Module.Finite R M] [Module.Projective R M]

/-- The coevaluation element of a finitely generated projective module `M`: the element of
`M ⊗ M*` that corresponds to the identity of `M`. -/
noncomputable def projectiveCoevaluationElement : M ⊗[R] Module.Dual R M :=
  TensorProduct.comm R (Module.Dual R M) M ((dualTensorHomEquiv R M M).symm LinearMap.id)

/-- The coevaluation of a finitely generated projective module `M`: the linear map
`R → M ⊗ M*` that sends `1` to the element corresponding to the identity of `M`. -/
noncomputable def projectiveCoevaluation : R →ₗ[R] M ⊗[R] Module.Dual R M :=
  LinearMap.toSpanSingleton R _ (projectiveCoevaluationElement R M)

theorem projectiveCoevaluation_apply_one :
    projectiveCoevaluation R M 1 = projectiveCoevaluationElement R M :=
  one_smul R _

/-- The endomorphism of `M` that corresponds to the coevaluation element is the identity. -/
theorem dualTensorHom_comm_projectiveCoevaluationElement :
    dualTensorHom R M M
        (TensorProduct.comm R M (Module.Dual R M) (projectiveCoevaluationElement R M)) =
      LinearMap.id := by
  have h : TensorProduct.comm R M (Module.Dual R M) (projectiveCoevaluationElement R M) =
      (dualTensorHomEquiv R M M).symm LinearMap.id :=
    (TensorProduct.comm R (Module.Dual R M) M).symm_apply_apply _
  rw [h]
  exact (dualTensorHomEquiv R M M).apply_symm_apply LinearMap.id

/-- An element of `M ⊗ M*` is determined by its endomorphism of `M`. -/
theorem dualTensorHom_comm_injective :
    Function.Injective fun s : M ⊗[R] Module.Dual R M =>
      dualTensorHom R M M (TensorProduct.comm R M (Module.Dual R M) s) :=
  (dualTensorHom_bijective (R := R) (M := M) (N := M)).1.comp
    (TensorProduct.comm R M (Module.Dual R M)).injective

/-- If finitely many endomorphisms `p i` of `M` are idempotent and add up to the identity, the
coevaluation element is the sum of its images under `p i` on the first factor and the transpose
of `p i` on the second. -/
theorem projectiveCoevaluationElement_eq_sum {ι : Type*} (s : Finset ι)
    (p : ι → Module.End R M) (hp : ∀ i ∈ s, p i ∘ₗ p i = p i)
    (hsum : ∑ i ∈ s, p i = LinearMap.id) :
    projectiveCoevaluationElement R M =
      ∑ i ∈ s, TensorProduct.map (p i) (Module.Dual.transpose (R := R) (p i))
        (projectiveCoevaluationElement R M) := by
  apply dualTensorHom_comm_injective R M
  change dualTensorHom R M M (TensorProduct.comm R M (Module.Dual R M) _) =
    dualTensorHom R M M (TensorProduct.comm R M (Module.Dual R M) _)
  rw [map_sum, map_sum, dualTensorHom_comm_projectiveCoevaluationElement, ← hsum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [dualTensorHom_comm_map_transpose, dualTensorHom_comm_projectiveCoevaluationElement,
    LinearMap.id_comp, hp i hi]

/-- For a finite basis `b` of `M` the coevaluation element is `∑ b i ⊗ b.coord i`, the sum of the
tensors of the basis vectors with the coordinate forms. -/
theorem projectiveCoevaluationElement_eq_sum_basis {ι : Type*} [Fintype ι]
    (b : Module.Basis ι R M) :
    projectiveCoevaluationElement R M = ∑ i, b i ⊗ₜ[R] b.coord i := by
  classical
  apply dualTensorHom_comm_injective R M
  change dualTensorHom R M M (TensorProduct.comm R M (Module.Dual R M) _) =
    dualTensorHom R M M (TensorProduct.comm R M (Module.Dual R M) _)
  rw [dualTensorHom_comm_projectiveCoevaluationElement, map_sum, map_sum]
  refine b.ext fun j => ?_
  rw [LinearMap.id_apply, LinearMap.sum_apply]
  simp only [TensorProduct.comm_tmul, dualTensorHom_apply, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  simp

/-- Over a field the coevaluation of a vector space of finite dimension is Mathlib's
`coevaluation`. -/
theorem projectiveCoevaluation_eq_coevaluation (K : Type*) [Field K] (V : Type*) [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] :
    projectiveCoevaluation K V = coevaluation K V := by
  refine LinearMap.ext_ring ?_
  rw [projectiveCoevaluation_apply_one, coevaluation_apply_one]
  exact projectiveCoevaluationElement_eq_sum_basis K V (Module.Basis.ofVectorSpace K V)

/-- The first zigzag identity of the coevaluation and the evaluation of a finitely generated
projective module: `(id ⊗ ev) ∘ (coev ⊗ id)` is the identity of `M`, up to the unit
isomorphisms. -/
theorem contractLeft_assoc_projectiveCoevaluation' :
    (contractLeft R M).lTensor M ∘ₗ
        (TensorProduct.assoc R M (Module.Dual R M) M).toLinearMap ∘ₗ
          (projectiveCoevaluation R M).rTensor M =
      (TensorProduct.rid R M).symm.toLinearMap ∘ₗ (TensorProduct.lid R M).toLinearMap := by
  apply TensorProduct.ext'
  intro r v
  have h := lTensor_contractLeft_assoc_tmul (projectiveCoevaluationElement R M) v
  rw [dualTensorHom_comm_projectiveCoevaluationElement, LinearMap.id_apply] at h
  have hr : projectiveCoevaluation R M r = r • projectiveCoevaluationElement R M := rfl
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul, hr,
    ← TensorProduct.smul_tmul', map_smul, LinearEquiv.coe_toLinearMap, map_smul, h,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    TensorProduct.lid_tmul, TensorProduct.rid_symm_apply, TensorProduct.smul_tmul']

/-- The second zigzag identity of the coevaluation and the evaluation of a finitely generated
projective module: `(ev ⊗ id) ∘ (id ⊗ coev)` is the identity of `M*`, up to the unit
isomorphisms. -/
theorem contractLeft_assoc_projectiveCoevaluation :
    (contractLeft R M).rTensor (Module.Dual R M) ∘ₗ
        (TensorProduct.assoc R (Module.Dual R M) M (Module.Dual R M)).symm.toLinearMap ∘ₗ
          (projectiveCoevaluation R M).lTensor (Module.Dual R M) =
      (TensorProduct.lid R (Module.Dual R M)).symm.toLinearMap ∘ₗ
        (TensorProduct.rid R (Module.Dual R M)).toLinearMap := by
  apply TensorProduct.ext'
  intro g r
  have h := rTensor_contractLeft_assoc_symm_tmul g (projectiveCoevaluationElement R M)
  rw [dualTensorHom_comm_projectiveCoevaluationElement, LinearMap.comp_id] at h
  have hr : projectiveCoevaluation R M r = r • projectiveCoevaluationElement R M := rfl
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul, hr,
    TensorProduct.tmul_smul, map_smul, LinearEquiv.coe_toLinearMap, map_smul, h,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    TensorProduct.rid_tmul, TensorProduct.lid_symm_apply, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end Module
