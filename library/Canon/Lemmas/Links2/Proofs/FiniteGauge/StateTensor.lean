import Canon.Lemmas.Links2.Proofs.FiniteGauge.PulledCocycle
import Canon.Lemmas.Links2.Proofs.FiniteGauge.StateProduct
import Canon.Other.Proofs.Lemmas.FiniteGauge.UnionBundle
import Canon.Published2.FiniteGauge.StateTensor

/-!
# The state space of a disjoint union of surfaces in the proofs

The proofs identify the tensor product of the state spaces of two closed oriented surfaces with the
state space of their disjoint union by the product of states.  This is the official isometry, for
every cocycle of a finite group.

## Main results

* `Published2.Links.FiniteGauge.twistedStateEquiv_productStateEquiv`: the two maps agree.
-/

open AlgebraicTopology Canon.FiniteGauge groupCohomology
open BordismB.ClosedOrientedManifold (ofOther)
open scoped TensorProduct

namespace Published2.Links.FiniteGauge

variable {G : Type} [Group G] [Finite G] {α : (Fin 3 → G) → Circle}

/-- **The identifications of the tensor product of two state spaces with the state space of the
disjoint union agree**: on every tensor they give states with the same values. -/
theorem twistedStateEquiv_productStateEquiv (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (X Y : Canon.ClosedOrientedManifold 2)
    (s : (twistedStateSpace X.orientation fun g => Additive.ofMul (α g)).1 ⊗[ℂ]
      (twistedStateSpace Y.orientation fun g => Additive.ofMul (α g)).1)
    (τ : PathTransport (X.carrier ⊕ Y.carrier) G)
    (y : singularChain (X.carrier ⊕ Y.carrier) 2) :
    twistedStateEquiv hα (ofOther (X.disjointUnion Y))
        (productStateEquiv ((isCircleCocycle_iff α).2 hα) X Y s) τ y =
      Published2.FiniteGauge.stateTensorEquiv α hα (ofOther X) (ofOther Y)
        (TensorProduct.congr (twistedStateEquiv hα (ofOther X))
          (twistedStateEquiv hα (ofOther Y)) s) τ y := by
  let ev (Z : BordismB.ClosedOrientedManifold 2) (τ : PathTransport Z.carrier G)
      (y : singularChain Z.carrier 2) : _root_.FiniteGauge.StateSpace α hα Z →ₗ[ℂ] ℂ :=
    { toFun := fun u => u τ y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine congrArg (fun L : _ →ₗ[ℂ] ℂ => L s) (TensorProduct.ext'
    (g := ev (ofOther (X.disjointUnion Y)) τ y ∘ₗ
      (twistedStateEquiv hα (ofOther (X.disjointUnion Y))).toLinearMap ∘ₗ
        (productStateEquiv ((isCircleCocycle_iff α).2 hα) X Y).toLinearMap)
    (h := ev ((ofOther X).sum (ofOther Y)) τ y ∘ₗ
      (Published2.FiniteGauge.stateTensorEquiv α hα (ofOther X)
        (ofOther Y)).toLinearEquiv.toLinearMap ∘ₗ
        (TensorProduct.congr (twistedStateEquiv hα (ofOther X))
          (twistedStateEquiv hα (ofOther Y))).toLinearMap) fun v w => ?_)
  refine Eq.trans ?_ (twistedStateEquiv_productState hα v w τ y)
  exact congrArg (fun u => twistedStateEquiv hα (ofOther (X.disjointUnion Y)) u τ y)
    (productStateEquiv_tmul _ v w)

end Published2.Links.FiniteGauge
