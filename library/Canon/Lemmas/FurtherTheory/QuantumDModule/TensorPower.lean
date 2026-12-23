import Canon.Lemmas.Hopf.IndicatorCyclic
import Canon.QuantumGroup.QuantumDModule.Operators

/-!
# Tensor powers of a representation and the operators of the braid group

The space of the `n`-fold tensor power of a representation is Mathlib's tensor power of its space,
and the braiding of two factors that do not both exist is the identity.
-/

noncomputable section

namespace FurtherTheory.QuantumDModule

universe u v x

open TensorProduct Hopf.RibbonCompletion

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]

/-- The space of `V^{⊗n}` is Mathlib's tensor power of the space of `V`, for all `n` at once: the
equivalences carry the tensor product with one more vector to the product of the tensor algebra. The
action is that of `Hopf.tensorPowerRep`. -/
theorem exists_equiv_tensorPower (V : Hopf.FDRep k U) :
    ∃ e : ∀ n, (tensorPower V n).V ≃ₗ[k] ⨂[k]^n V.V,
      e 0 (1 : k) = PiTensorProduct.tprod k Fin.elim0 ∧
        (∀ n (x : (tensorPower V n).V) (v : V.V), e (n + 1) (x ⊗ₜ[k] v) =
          TensorPower.mulEquiv (e n x ⊗ₜ[k] PiTensorProduct.tprod k fun _ : Fin 1 => v)) ∧
        ∀ n, Hopf.IsRepHom (tensorPower V n).ρ (Hopf.tensorPowerRep V.ρ n) (e n).toLinearMap := by
  let one : V.V ≃ₗ[k] ⨂[k]^1 V.V :=
    (PiTensorProduct.subsingletonEquiv (R := k) (s := fun _ => V.V) (0 : Fin 1)).symm
  let e : ∀ n, (tensorPower V n).V ≃ₗ[k] ⨂[k]^n V.V := fun n => Nat.rec
    (PiTensorProduct.isEmptyEquiv (R := k) (s := fun _ : Fin 0 => V.V) (Fin 0)).symm
    (fun _ e => (TensorProduct.congr e one).trans TensorPower.mulEquiv) n
  refine ⟨e, ?_, fun n x v => ?_, fun n => ?_⟩
  · change (PiTensorProduct.isEmptyEquiv (s := fun _ : Fin 0 => V.V) (Fin 0)).symm (1 : k) = _
    exact (LinearEquiv.symm_apply_eq _).2 (PiTensorProduct.isEmptyEquiv_apply_tprod _ _).symm
  · change TensorPower.mulEquiv (e n x ⊗ₜ[k] one v) = _
    rw [show one v = _ from PiTensorProduct.subsingletonEquiv_symm_apply' _ _]
  · induction n with
    | zero =>
      exact fun u => LinearMap.ext fun x => congrArg (fun y => e 0 (Hopf.trivialRep k U u y))
        ((e 0).symm_apply_apply x).symm
    | succ n ih =>
      have h : (e (n + 1)).toLinearMap =
          (Hopf.lastFactorEquiv k V.V n).toLinearMap ∘ₗ TensorProduct.map (e n).toLinearMap .id :=
        TensorProduct.ext' fun x v => rfl
      rw [h]
      exact Hopf.IsRepHom.comp (Hopf.isRepHom_lastFactorEquiv V.ρ n) (ih.tensor (.id V.ρ))

variable (𝓡 : Hopf.RibbonCompletion k U) {M : Type x} [AddCommGroup M] [Module k M]

/-- Where the factors `i + 1` and `i + 2` do not both exist, the operator is the identity. -/
theorem braidOperator_of_le (V : Hopf.FDRep k U) (hV : 𝓡.category V) {n i : ℕ} (h : n ≤ i + 1) :
    𝓡.braidOperator M V hV n i = 1 := by
  have key : 𝓡.powerBraiding V hV n i = 1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rcases n with _ | n
      · rfl
      · have e : 𝓡.powerBraiding V hV (n + 2) i = (𝓡.powerBraiding V hV (n + 1) i).rTensor V.V :=
          if_neg (by omega)
        rw [e, ih (by omega)]
        exact LinearMap.rTensor_id _ _
  rw [braidOperator, key]
  exact LinearMap.rTensor_id _ _

end FurtherTheory.QuantumDModule
