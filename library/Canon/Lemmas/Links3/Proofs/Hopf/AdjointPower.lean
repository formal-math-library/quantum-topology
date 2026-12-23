/-
The adjoint action on a tensor power, factor by factor and through the iterated coproduct.
-/
import Canon.Bridge.Proofs.HenningsSmall.SlotForms
import Canon.Lemmas.Hopf.TensorPowerRep

/-!
# The adjoint action on a tensor power

The adjoint action of a Hopf algebra on its tensor powers, written as a convolution of actions on
the single factors, is the tensor power of the adjoint representation.

## Main result

* `Published3.Links.AdjointPower.adjointPowerAct_eq`: the two actions are equal.
-/

open scoped TensorProduct
open Coalgebra WithConv Canon.LegActions

namespace Published3.Links.AdjointPower

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {n : ℕ}

/-- One more factor at the end carries the adjoint action on a factor to the one on this factor. -/
theorem intertwines_snoc (w : H) (i : Fin n) :
    Intertwines ((Hopf.lastFactorEquiv k H n).toLinearMap ∘ₗ (TensorProduct.mk k _ H).flip w)
      (convAct (sideAct (k := k) (H := H) (i, true)) * convAct (sideAct (i, false)))
      (convAct (sideAct (k := k) (H := H) (i.castSucc, true)) *
        convAct (sideAct (i.castSucc, false))) := fun y z => by
  induction z using PiTensorProduct.induction_on with
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul_tprod r x =>
    simp only [map_smul]
    refine congrArg _ ?_
    have h1 : (Fin.snoc x w : Fin (n + 1) → H) i.castSucc = x i :=
      Fin.snoc_castSucc (α := fun _ => H) w x i
    have h2 : (Fin.snoc (Function.update x i (Hopf.adjoint k y (x i))) w : Fin (n + 1) → H) =
        Function.update (Fin.snoc x w : Fin (n + 1) → H) i.castSucc (Hopf.adjoint k y (x i)) :=
      Fin.snoc_update (α := fun _ => H) w x i _
    have h3 : ∀ f : Fin n → H,
        ((Hopf.lastFactorEquiv k H n).toLinearMap ∘ₗ (TensorProduct.mk k _ H).flip w)
          (PiTensorProduct.tprod k f) = PiTensorProduct.tprod k (Fin.snoc f w) :=
      fun f => Hopf.lastFactorEquiv_tmul f w
    rw [Hopf.sideConv_tprod, h3, h3]
    refine Eq.trans ?_ (Hopf.sideConv_tprod _ _ _).symm
    rw [h1, h2]

/-- **The adjoint action on a tensor power is the tensor power of the adjoint representation.** -/
theorem adjointPowerAct_eq (n : ℕ) (y : H) :
    adjointPowerAct (k := k) n y = Hopf.tensorPowerRep
      (AlgHom.ofLinearMap (Hopf.adjoint k : H →ₗ[k] Module.End k H)
        (LinearMap.ext Hopf.adjoint_one_left)
        fun x z => LinearMap.ext fun v => Hopf.adjoint_mul_left x z v) n y := by
  generalize hρ : AlgHom.ofLinearMap (Hopf.adjoint k : H →ₗ[k] Module.End k H) _ _ = ρ
  replace hρ : ∀ x v, ρ x v = Hopf.adjoint k x v := fun x v => by rw [← hρ]; rfl
  induction n generalizing y with
  | zero =>
    refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
    simp only [LinearMap.compMultilinearMap_apply, Hopf.tensorPowerRep_zero_apply]
    simp [adjointPowerAct, Algebra.algebraMap_eq_smul_one]
  | succ n ih =>
    refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
    induction f using Fin.snocCases with
    | _ f v =>
      simp only [LinearMap.compMultilinearMap_apply, Hopf.tensorPowerRep_succ_apply]
      rw [adjointPowerAct, List.finRange_succ_last, List.map_append, List.prod_append,
        List.map_map, List.map_singleton, List.prod_singleton, (ℛ k y).convMul_apply,
        Hopf.tensorRep, AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
      conv_rhs => rw [← (ℛ k y).eq]
      simp only [map_sum, LinearMap.sum_apply, Module.End.mul_apply, Algebra.TensorProduct.map_tmul,
        Module.endTensorEndAlgHom_apply, TensorProduct.AlgebraTensorModule.map_tmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 := Intertwines.prod _ _ (List.finRange n)
        (fun j _ => intertwines_snoc (k := k) (Hopf.adjoint k ((ℛ k y).right i) v) j)
        ((ℛ k y).left i) (PiTensorProduct.tprod k f)
      have h2 : Function.update (Fin.snoc f v : Fin (n + 1) → H) (Fin.last n)
          (Hopf.adjoint k ((ℛ k y).right i) v) =
            Fin.snoc f (Hopf.adjoint k ((ℛ k y).right i) v) :=
        Fin.update_snoc_last (α := fun _ => H) _ _ _
      have h3 : (Fin.snoc f v : Fin (n + 1) → H) (Fin.last n) = v :=
        Fin.snoc_last (α := fun _ => H) _ _
      rw [Hopf.sideConv_tprod, h3, h2, hρ, ← ih, ← Hopf.lastFactorEquiv_tmul]
      exact h1.symm

end Published3.Links.AdjointPower
