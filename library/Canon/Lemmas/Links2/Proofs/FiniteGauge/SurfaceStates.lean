import Canon.Lemmas.FiniteGauge.StateSpaceTensor
import Canon.Lemmas.Links2.Proofs.FiniteGauge.Amplitude
import Canon.Published2.FiniteGauge.StateTensor
import Canon.Published2.FiniteGauge.StateUnit

/-!
# The states of the empty surface and of a disjoint union: the two versions agree

The official state spaces of the gauge theory of a finite group exist in every dimension. The proofs
in dimension three have state spaces of surfaces for a cocycle of three arguments, with isomorphisms
of their own for the empty surface and for disjoint unions. These are the official ones.

## Main results

* `Published2.Links.FiniteGauge.isStateFun_iff`: the functions with the laws of a state are the
  official states.
* `Published2.Links.FiniteGauge.stateEquiv_stateUnitEquiv`: the states of the empty surface.
* `Published2.Links.FiniteGauge.stateEquiv_stateTensorEquiv`: the states of a disjoint union.
-/

open AlgebraicTopology BordismB FiniteGauge groupCohomology
open scoped TensorProduct

namespace Published2.Links.FiniteGauge

variable {G : Type*} [Group G] [Finite G] {α : G → G → G → Circle}

/-- **The laws of a state.** For a closed oriented surface, a function of path transports and chains
has the laws of a state in the sense of the proofs, with respect to the fundamental cycles, exactly
when it is an element of the official state space. -/
theorem isStateFun_iff (hα : IsMulCocycle₃B α) {S : ClosedOrientedManifold 2}
    {f : PathTransport S.carrier G → singularChain S.carrier 2 → ℂ} :
    IsStateFun α (Manifold.IsFundamentalCycle S.orientation) f ↔
      ∃ s : StateSpace (fun g : Fin 3 → G => α (g 0) (g 1) (g 2)) hα.isMulCocycleOf S,
        ∀ τ y, s τ y = f τ y := by
  refine ⟨fun h => ⟨(stateEquiv hα S).symm ⟨f, h⟩, fun _ _ => rfl⟩, fun ⟨s, hs⟩ => ?_⟩
  obtain rfl : (stateEquiv hα S s).1 = f := funext fun τ => funext (hs τ)
  exact (stateEquiv hα S s).2

/-- **The states of the empty surface.** The isomorphism of the complex numbers with the states of
the empty surface in the proofs is the official one, for every `3`-cocycle of a finite group. -/
theorem stateEquiv_stateUnitEquiv (hα : IsMulCocycle₃B α) (z : ℂ) :
    stateEquiv hα (ClosedOrientedManifold.empty 2)
      (Published2.FiniteGauge.stateUnitEquiv _ hα.isMulCocycleOf (ClosedOrientedManifold.empty 2) z) =
        StateSpace₃.unitEquiv α hα z :=
  Subtype.ext (funext fun τ => funext fun y => (StateSpace₃.unitEquiv_apply z τ y).symm)

/-- **The states of a disjoint union.** The isomorphism of the proofs from the tensor product of the
state spaces of two surfaces to the state space of their disjoint union is the official one, for
every `3`-cocycle of a finite group. -/
theorem stateEquiv_stateTensorEquiv (hα : IsMulCocycle₃B α) (S S' : ClosedOrientedManifold 2)
    (t : StateSpace (fun g : Fin 3 → G => α (g 0) (g 1) (g 2)) hα.isMulCocycleOf S ⊗[ℂ]
      StateSpace (fun g : Fin 3 → G => α (g 0) (g 1) (g 2)) hα.isMulCocycleOf S') :
    stateEquiv hα (S.sum S')
      (Published2.FiniteGauge.stateTensorEquiv _ hα.isMulCocycleOf S S' t) =
        StateSpace₃.tensorEquiv α hα S S'
          (TensorProduct.congr (stateEquiv hα S) (stateEquiv hα S') t) := by
  induction t with
  | zero => simp
  | add t t' h h' => simp only [map_add, h, h']
  | tmul f f' =>
    refine Subtype.ext (funext fun τ => funext fun y => ?_)
    obtain ⟨y₁, y₂, rfl⟩ := exists_eq_singularChainPush_add 2 y
    refine Eq.trans ?_
      (StateSpace₃.tensorEquiv_tmul_apply (stateEquiv hα S f) (stateEquiv hα S' f') τ y₁ y₂).symm
    exact congrArg (fun p : singularChain S.carrier 2 × singularChain S'.carrier 2 =>
      f (τ.comap ContinuousMap.sumInl) p.1 * f' (τ.comap ContinuousMap.sumInr) p.2)
      (sumChainEquiv_symm_apply 2 y₁ y₂)

end Published2.Links.FiniteGauge
