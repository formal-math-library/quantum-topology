import Canon.DrinfeldCategory.Constraint
import Canon.Lemmas.Links3.Proofs.DrinfeldCategory.FreeModules
import Canon.Other.Proofs.FiniteType.DrinfeldQuantization.Braided

/-!
# The associativity constraint of a series

The proofs about the Drinfeld category attach to a series `Φ` in `U(g)^{⊗3}[[ℏ]]` a series of linear
maps `(V ⊗ W) ⊗ Z → V ⊗ (W ⊗ Z)`: the action of `Φ` followed by the reassociation. For an invertible
`Φ` with invariant coefficients it is the official constraint, the reassociation followed by the
action of `Φ`.

## Main results

* `Published3.Links.DrinfeldCategory.associatorSeries_eq`: the two series of linear maps agree.
-/

universe u

open CategoryTheory TopologicallyFreeLieModule
open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

namespace Published3.Links.DrinfeldCategory

open Canon.FiniteType (TopologicallyFreeModule EnvelopingPower)

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]
  (X Y Z : TopologicallyFreeLieModule k g)

/-- The action of `U(g)^{⊗3}` on `((V ⊗ W) ⊗ Z)[[ℏ]]` that the proofs use. -/
private noncomputable def leftAction :
    EnvelopingPower k g 3 →ₐ[k] PowerSeries (Module.End k ((X.V ⊗[k] Y.V) ⊗[k] Z.V)) :=
  TopologicallyFreeModule.tripleAction (toProofs.obj X) (toProofs.obj Y) (toProofs.obj Z)

/-- The reassociation carries the action that the proofs use to the official one. -/
private theorem mapAlgHom_leftAction :
    (PowerSeries.mapAlgHom ((TensorProduct.assoc k X.V Y.V Z.V).conjAlgEquiv k).toAlgHom).comp
      (leftAction X Y Z) = act₃ X Y Z := by
  refine PiTensorProduct.algHom_ext fun i => UniversalEnvelopingAlgebra.hom_ext k
    (LieHom.ext fun x => ?_)
  change PowerSeries.mapAlgHom ((TensorProduct.assoc k X.V Y.V Z.V).conjAlgEquiv k).toAlgHom
      (TopologicallyFreeModule.tripleAction (toProofs.obj X) (toProofs.obj Y) (toProofs.obj Z)
        (Canon.FiniteType.leg i x)) =
    act₃ X Y Z (PiTensorProduct.singleAlgHom i (UniversalEnvelopingAlgebra.ι k x))
  rw [TopologicallyFreeModule.tripleAction, EnvelopingPower.lift_leg, act₃,
    PiTensorProduct.liftCommute_single]
  fin_cases i
  · refine Eq.trans ?_ (congrArg (PowerSeries.mapAlgHom
      (Module.End.rTensorAlgHom k X.V (Y.V ⊗[k] Z.V))) (act_ι X x).symm)
    exact PowerSeries.ext fun n => TensorProduct.ext_threefold' fun u v w => rfl
  · refine Eq.trans ?_ (congrArg (fun a => PowerSeries.mapAlgHom
      (Module.End.lTensorAlgHom k (Y.V ⊗[k] Z.V) X.V) (PowerSeries.mapAlgHom
        (Module.End.rTensorAlgHom k Y.V Z.V) a)) (act_ι Y x).symm)
    exact PowerSeries.ext fun n => TensorProduct.ext_threefold' fun u v w => rfl
  · refine Eq.trans ?_ (congrArg (fun a => PowerSeries.mapAlgHom
      (Module.End.lTensorAlgHom k (Y.V ⊗[k] Z.V) X.V) (PowerSeries.mapAlgHom
        (Module.End.lTensorAlgHom k Z.V Y.V) a)) (act_ι Z x).symm)
    exact PowerSeries.ext fun n => TensorProduct.ext_threefold' fun u v w => rfl

/-- The two actions of an element of `U(g)^{⊗3}` correspond under the reassociation. -/
private theorem coeff_act₃_comp_assoc (u : EnvelopingPower k g 3) (n : ℕ) :
    PowerSeries.coeff n (act₃ X Y Z u) ∘ₗ (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap =
      (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap ∘ₗ
        PowerSeries.coeff n (leftAction X Y Z u) := by
  rw [← mapAlgHom_leftAction]
  exact LinearMap.ext fun v => congrArg (fun w => TensorProduct.assoc k X.V Y.V Z.V
    (PowerSeries.coeff n (leftAction X Y Z u) w))
      ((TensorProduct.assoc k X.V Y.V Z.V).symm_apply_apply v)

/-- **Associativity constraint.** For an invertible series with invariant coefficients the series of
linear maps of the proofs is the official constraint. -/
theorem associatorSeries_eq {Φ : PowerSeries (EnvelopingPower k g 3)} (h₁ : IsUnit Φ)
    (h₂ : ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3) :
    TopologicallyFreeModule.associatorSeries (toProofs.obj X) (toProofs.obj Y) (toProofs.obj Z) Φ =
      (toProofs.map (associator Φ X Y Z).hom).series := by
  funext n
  have h : assocSeries Φ X Y Z n =
      PowerSeries.coeff n (actSeries₃ X Y Z Φ) ∘ₗ
        (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap := by
    rw [assocSeries, FormalHom.comp_const, assocUnit_of_isUnit h₁ h₂]
    rfl
  refine Eq.trans ?_ h.symm
  rw [actSeries₃, PowerSeries.coeff_extend, FormalHom.sum_comp]
  refine (FormalHom.comp_sum _ _ _).trans (Finset.sum_congr rfl fun p _ => ?_)
  exact (coeff_act₃_comp_assoc X Y Z _ _).symm

end Published3.Links.DrinfeldCategory
