/-
The operators of the convolution algebra of a coalgebra on `C ⊗ V`, and their traces.
-/
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Coalgebra.Convolution

/-!
# Convolution algebras acting on tensor products

For a coalgebra `C` and a vector space `V`, a linear map `β : C → End V` acts on `C ⊗ V` by
`c ⊗ v ↦ ∑ c₁ ⊗ β(c₂) v`.

* `Hopf.comulOperator`: this is a ring homomorphism from the convolution algebra.
* `Hopf.comulOperator_injective`: it is injective.
* `Hopf.trace_comulOperator`: its trace only depends on the linear form `tr ∘ β`.
-/

open Coalgebra TensorProduct WithConv

namespace Hopf

variable {k C V : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
  [AddCommGroup V] [Module k V]

variable (k C V) in
/-- The linear map sending `β` to the operator `c ⊗ v ↦ ∑ c₁ ⊗ β(c₂) v`. -/
noncomputable def comulOperatorLin :
    (C →ₗ[k] Module.End k V) →ₗ[k] Module.End k (C ⊗[k] V) :=
  LinearMap.lcomp k _
      ((TensorProduct.assoc k C C V).toLinearMap ∘ₗ (comul (R := k)).rTensor V) ∘ₗ
    LinearMap.lTensorHom C ∘ₗ (TensorProduct.lift.equiv (RingHom.id k) C V V).toLinearMap

/-- The operator on a pure tensor, for a representation `∑ c₁ ⊗ c₂` of `Δ c`. -/
theorem comulOperatorLin_tmul (β : C →ₗ[k] Module.End k V) (c : C) (v : V) :
    comulOperatorLin k C V β (c ⊗ₜ[k] v) =
      ∑ i ∈ (ℛ k c).index, (ℛ k c).left i ⊗ₜ[k] β ((ℛ k c).right i) v := by
  simp only [comulOperatorLin, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lcomp_apply,
    LinearMap.rTensor_tmul]
  rw [← (ℛ k c).eq]
  simp [sum_tmul, map_sum]

variable (k C V) in
/-- The convolution algebra of maps `C → End V` acting on `C ⊗ V`. -/
noncomputable def comulOperator :
    WithConv (C →ₗ[k] Module.End k V) →+* Module.End k (C ⊗[k] V) where
  toFun x := comulOperatorLin k C V x.ofConv
  map_zero' := map_zero _
  map_add' _ _ := map_add _ _ _
  map_one' := by
    ext c v
    simp only [AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
      LinearMap.coe_restrictScalars, Module.End.one_apply, comulOperatorLin_tmul,
      LinearMap.convOne_apply, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    have e : ∑ i ∈ (ℛ k c).index, counit (R := k) ((ℛ k c).right i) • (ℛ k c).left i = c := by
      have := congrArg (TensorProduct.rid k C) (lTensor_counit_comul (R := k) c)
      conv_lhs at this => rw [← (ℛ k c).eq]
      simpa only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, one_smul] using this
    rw [← sum_tmul, e]
  map_mul' f g := by
    ext c v
    let G : C ⊗[k] (C ⊗[k] C) →ₗ[k] C ⊗[k] V :=
      (LinearMap.applyₗ v ∘ₗ LinearMap.mul' k (Module.End k V) ∘ₗ
        TensorProduct.map f.ofConv g.ofConv).lTensor C
    have e : ∀ (u : C) (w : C), comulOperatorLin k C V f.ofConv (u ⊗ₜ[k] g.ofConv w v) =
        G (TensorProduct.assoc k C C C (comul (R := k) u ⊗ₜ[k] w)) := by
      intro u w
      rw [comulOperatorLin_tmul, ← (ℛ k u).eq]
      simp [G, sum_tmul, map_sum]
    simp only [AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
      LinearMap.coe_restrictScalars, Module.End.mul_apply]
    rw [comulOperatorLin_tmul g.ofConv, map_sum, Finset.sum_congr rfl fun i _ => e _ _]
    have h := congrArg G (coassoc_apply (R := k) c)
    rw [← (ℛ k c).eq] at h
    simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul] at h
    rw [h, comulOperatorLin_tmul]
    simp [G, LinearMap.convMul_apply]

/-- `comulOperator` is injective. -/
theorem comulOperator_injective : Function.Injective (comulOperator k C V) := by
  intro f g h
  have key : ∀ (β : C →ₗ[k] Module.End k V) (c : C) (v : V), β c v =
      TensorProduct.lid k V ((counit (R := k)).rTensor V
        (comulOperatorLin k C V β (c ⊗ₜ[k] v))) := by
    intro β c v
    rw [comulOperatorLin_tmul]
    conv_lhs => rw [← sum_counit_smul (ℛ k c)]
    simp [map_sum]
  ext c v
  rw [key f.ofConv, key g.ofConv, show comulOperatorLin k C V f.ofConv =
    comulOperatorLin k C V g.ofConv from h]

variable [FiniteDimensional k C] [FiniteDimensional k V]

/-- The trace of `comulOperator β` is that of `c ↦ ∑ tr β(c₂) • c₁`. -/
theorem trace_comulOperator (x : WithConv (C →ₗ[k] Module.End k V)) :
    LinearMap.trace k (C ⊗[k] V) (comulOperator k C V x) = LinearMap.trace k C
      ((TensorProduct.rid k C).toLinearMap ∘ₗ
        (LinearMap.trace k V ∘ₗ x.ofConv).lTensor C ∘ₗ comul) := by
  obtain ⟨t, ht⟩ :=
    (dualTensorHomEquiv k C (Module.End k V)).surjective x.ofConv
  change LinearMap.trace k (C ⊗[k] V) (comulOperatorLin k C V x.ofConv) = _
  rw [← ht]
  induction t using TensorProduct.induction_on generalizing x with
  | zero => simp
  | add u v hu hv =>
    simp only [map_add, LinearMap.comp_add, LinearMap.lTensor_add, LinearMap.add_comp,
      hu (toConv _) rfl, hv (toConv _) rfl]
  | tmul φ T =>
    set op : C →ₗ[k] C := (TensorProduct.rid k C).toLinearMap ∘ₗ φ.lTensor C ∘ₗ comul with hop
    have h1 : comulOperatorLin k C V (dualTensorHomEquiv k C (Module.End k V) (φ ⊗ₜ[k] T)) =
        TensorProduct.map op T := by
      ext c v
      simp only [AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
        LinearMap.coe_restrictScalars, comulOperatorLin_tmul, hop, TensorProduct.map_tmul,
        LinearMap.comp_apply]
      conv_rhs => rw [← (ℛ k c).eq]
      simp [map_sum, sum_tmul, TensorProduct.smul_tmul]
    have h2 : (TensorProduct.rid k C).toLinearMap ∘ₗ (LinearMap.trace k V ∘ₗ
        dualTensorHomEquiv k C (Module.End k V) (φ ⊗ₜ[k] T)).lTensor C ∘ₗ comul =
        LinearMap.trace k V T • op := by
      ext c
      simp only [hop, LinearMap.comp_apply, LinearMap.smul_apply]
      rw [← (ℛ k c).eq]
      simp [map_sum, Finset.smul_sum, smul_smul, mul_comm]
    rw [h1, LinearMap.trace_tensorProduct']
    refine Eq.trans ?_ (congrArg (LinearMap.trace k C) h2).symm
    rw [map_smul, smul_eq_mul, mul_comm]

end Hopf
