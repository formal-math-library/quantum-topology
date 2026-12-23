/-
Duals of representations of a subalgebra over a domain inside an algebra with a coproduct and an
antipode over its fraction field: the evaluation and the coevaluation are intertwiners.
-/
import Canon.Lemmas.Hopf.SubalgebraRep
import Canon.Lemmas.LinearAlgebra.ProjectiveCoevaluation

/-!
# Duals of representations of an integral form

Let `A` be a domain with fraction field `K`, let `H` be a `K`-algebra with an algebra map
`Δ : H → H ⊗[K] H`, an algebra map `ε : H → K` and a linear map `anti : H → H` such that
`∑ anti(h₁) h₂ = ε(h) = ∑ h₁ anti(h₂)`, and let `S` be an `A`-subalgebra of `H`, flat over `A`
and stable under `anti`, such that `Δ` maps `S` into the image of `S ⊗[A] S` and `ε` maps `S`
into `A`.

Let `ρ` be a representation of the base change `k ⊗[A] S` on a `k`-module `V` and `ρ'` a
representation on the dual module in which `1 ⊗ x` acts as the transpose of `ρ (1 ⊗ anti x)`.
Then the evaluation `V* ⊗ V → k` intertwines `ρ' ⊗ ρ` and the representation through the
counit (`Subalgebra.isRepHom_contractLeft_tensorRep`), and, when `V` is finitely generated and
projective, so does the coevaluation `k → V ⊗ V*`
(`Subalgebra.isRepHom_projectiveCoevaluation_tensorRep`).
-/

open TensorProduct Hopf

namespace Subalgebra

section Restrict

variable {A K H : Type*} [CommRing A] [Field K] [Algebra A K]
  [Ring H] [Algebra K H] [Algebra A H] [IsScalarTower A K H] (S : Subalgebra A H)
variable (anti : H →ₗ[K] H) (hS : ∀ x : S, anti x ∈ S)

/-- The restriction to `S` of a `K`-linear endomorphism of `H` that preserves `S`. -/
noncomputable def antipodeRestrict : S →ₗ[A] S :=
  ((anti.restrictScalars A).comp S.val.toLinearMap).codRestrict (Subalgebra.toSubmodule S) hS

/-- The restriction of `anti` to `S` is compatible with `anti`. -/
@[simp]
theorem coe_antipodeRestrict (x : S) : (S.antipodeRestrict anti hS x : H) = anti x := rfl

/-- Compatibility of `μ ∘ (anti ⊗ id)` on `S ⊗[A] S` and on `H ⊗[K] H`. -/
theorem coe_mul'_rTensor_antipodeRestrict (u : S ⊗[A] S) :
    ((LinearMap.mul' A S ((S.antipodeRestrict anti hS).rTensor S u) : S) : H) =
      LinearMap.mul' K H (anti.rTensor H (S.tensorVal (K := K) u)) := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero, ZeroMemClass.coe_zero]
  | tmul a b =>
    simp only [LinearMap.rTensor_tmul, LinearMap.mul'_apply, tensorVal_tmul, Subalgebra.coe_mul,
      coe_antipodeRestrict]
  | add a b ha hb => simp only [map_add, Subalgebra.coe_add, ha, hb]

/-- Compatibility of `μ ∘ (id ⊗ anti)` on `S ⊗[A] S` and on `H ⊗[K] H`. -/
theorem coe_mul'_lTensor_antipodeRestrict (u : S ⊗[A] S) :
    ((LinearMap.mul' A S ((S.antipodeRestrict anti hS).lTensor S u) : S) : H) =
      LinearMap.mul' K H (anti.lTensor H (S.tensorVal (K := K) u)) := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero, ZeroMemClass.coe_zero]
  | tmul a b =>
    simp only [LinearMap.lTensor_tmul, LinearMap.mul'_apply, tensorVal_tmul, Subalgebra.coe_mul,
      coe_antipodeRestrict]
  | add a b ha hb => simp only [map_add, Subalgebra.coe_add, ha, hb]

end Restrict

section Dual

variable {A K H : Type*} [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Ring H] [Algebra K H] [Algebra A H] [IsScalarTower A K H] (S : Subalgebra A H)
variable {k : Type*} [CommRing k] [Algebra A k]
variable {V : Type*} [AddCommGroup V] [Module k V]
variable (Δ : H →ₐ[K] H ⊗[K] H) (hΔ : ∀ x : S, Δ x ∈ (S.tensorVal (K := K)).range)
variable (ε : H →ₐ[K] K) (hε : ∀ x : S, ε x ∈ (algebraMap A K).range)
variable (anti : H →ₗ[K] H) (hS : ∀ x : S, anti x ∈ S)
variable (ρ : k ⊗[A] S →ₐ[k] Module.End k V)
  (ρ' : k ⊗[A] S →ₐ[k] Module.End k (Module.Dual k V))

/-- An element of `S` whose image in `H` is the scalar `ε x` acts on a representation of
`k ⊗[A] S` as the image in `k` of the restricted counit of `x`. -/
theorem rho_one_tmul_of_coe_eq_algebraMap {x m : S} (hm : (m : H) = algebraMap K H (ε x)) :
    ρ ((1 : k) ⊗ₜ[A] m) = algebraMap A k (S.counitRestrict ε hε x) • (1 : Module.End k V) := by
  have e : m = algebraMap A S (S.counitRestrict ε hε x) := by
    apply Subtype.val_injective
    rw [hm, ← algebraMap_counitRestrict (K := K) S ε hε x, ← IsScalarTower.algebraMap_apply]
    rfl
  rw [e, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, ← algebraMap_smul k,
    map_smul]
  exact congrArg _ (map_one ρ)

variable {ρ ρ'} in
omit [IsFractionRing A K] in
/-- The evaluation after the action of `u` in `S ⊗[A] S` through the dual representation and
`ρ` is the evaluation after the action of `∑ anti(u₁) u₂` on the second factor. -/
theorem contractLeft_comp_pairRep
    (hρ' : ∀ x : S, ρ' ((1 : k) ⊗ₜ[A] x) =
      Module.Dual.transpose (R := k) (ρ ((1 : k) ⊗ₜ[A] S.antipodeRestrict anti hS x)))
    (u : S ⊗[A] S) :
    contractLeft k V ∘ₗ S.pairRep ρ' ρ u =
      contractLeft k V ∘ₗ LinearMap.lTensor (Module.Dual k V)
        (ρ ((1 : k) ⊗ₜ[A] LinearMap.mul' A S ((S.antipodeRestrict anti hS).rTensor S u))) := by
  induction u using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero, map_zero, tmul_zero, map_zero, LinearMap.lTensor_zero]
  | tmul a b =>
    refine TensorProduct.ext' fun f v => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, pairRep_tmul, TensorProduct.map_tmul,
      contractLeft_apply, LinearMap.lTensor_tmul, contractLeft_apply, hρ',
      Module.Dual.transpose_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      LinearMap.mul'_apply, ← Module.End.mul_apply, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  | add u u' hu hu' =>
    rw [map_add, LinearMap.comp_add, hu, hu', map_add, map_add, tmul_add, map_add,
      LinearMap.lTensor_add, LinearMap.comp_add]

/-- The evaluation `V* ⊗ V → k` intertwines the tensor product of the dual of a representation
`ρ` of `k ⊗[A] S` with `ρ` and the representation through the counit. -/
theorem isRepHom_contractLeft_tensorRep [Module.Flat A S]
    (hanti : ∀ h : H, LinearMap.mul' K H (anti.rTensor H (Δ h)) = algebraMap K H (ε h))
    (hρ' : ∀ x : S, ρ' ((1 : k) ⊗ₜ[A] x) =
      Module.Dual.transpose (R := k) (ρ ((1 : k) ⊗ₜ[A] S.antipodeRestrict anti hS x))) :
    IsRepHom (S.tensorRep Δ hΔ ρ' ρ) (S.counitRep k ε hε) (contractLeft k V) := by
  refine S.isRepHom_of_one_tmul (ρ := S.tensorRep Δ hΔ ρ' ρ) (σ := S.counitRep k ε hε)
    (f := contractLeft k V) fun x => ?_
  rw [S.tensorRep_one_tmul Δ hΔ ρ' ρ (S.tensorVal_comulRestrict Δ hΔ x),
    S.contractLeft_comp_pairRep anti hS hρ',
    S.rho_one_tmul_of_coe_eq_algebraMap ε hε ρ (x := x)
      ((S.coe_mul'_rTensor_antipodeRestrict anti hS _).trans
        ((congrArg _ (congrArg _ (S.tensorVal_comulRestrict Δ hΔ x))).trans (hanti x))),
    counitRep_one_tmul]
  refine TensorProduct.ext' fun f v => ?_
  rw [LinearMap.comp_apply, LinearMap.lTensor_tmul, contractLeft_apply, LinearMap.smul_apply,
    Module.End.one_apply, LinearMap.map_smul, LinearMap.comp_apply, contractLeft_apply,
    LinearMap.smul_apply, Module.End.one_apply]

variable {ρ ρ'} in
omit [IsFractionRing A K] in
/-- The endomorphism of `V` that corresponds to the image of a tensor `t` of `V ⊗ V*` under the
action of `u` in `S ⊗[A] S` through `ρ` and the dual representation, when `t` corresponds to the
identity: it is the action of `∑ u₁ anti(u₂)`. -/
theorem dualTensorHom_comm_pairRep
    (hρ' : ∀ x : S, ρ' ((1 : k) ⊗ₜ[A] x) =
      Module.Dual.transpose (R := k) (ρ ((1 : k) ⊗ₜ[A] S.antipodeRestrict anti hS x)))
    {t : V ⊗[k] Module.Dual k V}
    (ht : dualTensorHom k V V (TensorProduct.comm k V (Module.Dual k V) t) = LinearMap.id)
    (u : S ⊗[A] S) :
    dualTensorHom k V V (TensorProduct.comm k V (Module.Dual k V) (S.pairRep ρ ρ' u t)) =
      ρ ((1 : k) ⊗ₜ[A] LinearMap.mul' A S ((S.antipodeRestrict anti hS).lTensor S u)) := by
  induction u using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero, map_zero, tmul_zero, map_zero, LinearMap.zero_apply, map_zero,
      map_zero]
  | tmul a b =>
    have e : ((1 : k) ⊗ₜ[A] (a * S.antipodeRestrict anti hS b) : k ⊗[A] S) =
        ((1 : k) ⊗ₜ[A] a) * ((1 : k) ⊗ₜ[A] S.antipodeRestrict anti hS b) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [pairRep_tmul, hρ', Module.dualTensorHom_comm_map_transpose, ht, LinearMap.id_comp,
      LinearMap.lTensor_tmul, LinearMap.mul'_apply, e, map_mul]
    rfl
  | add u u' hu hu' =>
    rw [map_add, LinearMap.add_apply, map_add, map_add, hu, hu', map_add, map_add, tmul_add,
      map_add]

/-- The coevaluation `k → V ⊗ V*` of a finitely generated projective module intertwines the
representation through the counit and the tensor product of a representation `ρ` of
`k ⊗[A] S` with its dual. -/
theorem isRepHom_projectiveCoevaluation_tensorRep [Module.Flat A S] [Module.Finite k V]
    [Module.Projective k V]
    (hanti : ∀ h : H, LinearMap.mul' K H (anti.lTensor H (Δ h)) = algebraMap K H (ε h))
    (hρ' : ∀ x : S, ρ' ((1 : k) ⊗ₜ[A] x) =
      Module.Dual.transpose (R := k) (ρ ((1 : k) ⊗ₜ[A] S.antipodeRestrict anti hS x))) :
    IsRepHom (S.counitRep k ε hε) (S.tensorRep Δ hΔ ρ ρ')
      (Module.projectiveCoevaluation k V) := by
  refine S.isRepHom_of_one_tmul (ρ := S.counitRep k ε hε) (σ := S.tensorRep Δ hΔ ρ ρ')
    (f := Module.projectiveCoevaluation k V) fun x => ?_
  have ht : dualTensorHom k V V (TensorProduct.comm k V (Module.Dual k V)
      (Module.projectiveCoevaluationElement k V)) = LinearMap.id :=
    Module.dualTensorHom_comm_projectiveCoevaluationElement k V
  have h1 := S.dualTensorHom_comm_pairRep anti hS hρ' ht (S.comulRestrict Δ hΔ x)
  rw [S.rho_one_tmul_of_coe_eq_algebraMap ε hε ρ (x := x)
      ((S.coe_mul'_lTensor_antipodeRestrict anti hS _).trans
        ((congrArg _ (congrArg _ (S.tensorVal_comulRestrict Δ hΔ x))).trans (hanti x)))] at h1
  have h2 : S.pairRep ρ ρ' (S.comulRestrict Δ hΔ x) (Module.projectiveCoevaluationElement k V) =
      algebraMap A k (S.counitRestrict ε hε x) • Module.projectiveCoevaluationElement k V := by
    apply Module.dualTensorHom_comm_injective k V
    change dualTensorHom k V V (TensorProduct.comm k V (Module.Dual k V) _) =
      dualTensorHom k V V (TensorProduct.comm k V (Module.Dual k V) _)
    rw [h1, map_smul, map_smul, ht]
    rfl
  rw [S.tensorRep_one_tmul Δ hΔ ρ ρ' (S.tensorVal_comulRestrict Δ hΔ x), counitRep_one_tmul]
  refine LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, LinearMap.smul_apply, Module.End.one_apply, map_smul,
    LinearMap.comp_apply, Module.projectiveCoevaluation_apply_one, h2]

end Dual

end Subalgebra
