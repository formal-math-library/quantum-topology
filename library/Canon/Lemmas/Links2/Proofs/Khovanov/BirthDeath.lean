/-
The chain maps of the birth and of the death of a circle, in the two forms of the library.
-/
import Canon.Bridge.Proofs.LinkHomology.Generators
import Canon.Khovanov.BirthDeath
import Canon.Lemmas.Khovanov.AddLoop
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.AddCircle
import Canon.Other.Proofs.Lemmas.LinkHomology.MorseMoves

/-!
# Birth and death of a circle on the two forms of the Khovanov chains

The proofs about Khovanov homology write the chain maps of the birth and the death of a circle as
matrices on the labelled states of a diagram, `Canon.LinkHomology.birthChains` and
`Canon.LinkHomology.deathChains`.  Officially they are the unit and the counit on the tensor factor
of the new circle, `KhovanovB.birthMap` and `KhovanovB.deathMap`.  The chains of a planar diagram
are the same in both forms, and so are the two maps, over every commutative ring.

## Main results

* `Published2.Links.Khovanov.chainEquiv`: the chains of a planar diagram in the two forms.
* `Published2.Links.Khovanov.birthChains_comp_chainEquiv`: the births agree.
* `Published2.Links.Khovanov.deathChains_comp_chainEquiv`: the deaths agree.
-/

open scoped TensorProduct
open Diagram Diagram.PD KhovanovB Canon.LinkHomology

namespace Published2.Links.Khovanov

variable (R : Type*) [CommRing R]

/-- The chains of a planar diagram in the two forms: functions on the enhanced states of its code
and functions on its generators. -/
noncomputable def chainEquiv (E : Canon.UnorientedDiagram) (h : E.IsPlanar) :
    (EnhancedState (ofUnoriented E h) → R) ≃ₗ[R] (KhovanovGenerator E → R) :=
  LinearEquiv.funCongrLeft R R (generatorEquiv E h).symm

variable {R}

/-- The value of a chain at a generator. -/
theorem chainEquiv_apply (E : Canon.UnorientedDiagram) (h : E.IsPlanar)
    (y : EnhancedState (ofUnoriented E h) → R) (x : EnhancedState (ofUnoriented E h)) :
    chainEquiv R E h y (generatorEquiv E h x) = y x :=
  congrArg y ((generatorEquiv E h).symm_apply_apply x)

variable (D : Canon.LinkDiagram) (h : D.IsPlanar)

/-- Labelling the new circle is the same in both forms. -/
theorem generatorEquiv_addLoop (x : EnhancedState (ofUnoriented D.toUnorientedDiagram h))
    (b : Bool) :
    generatorEquiv D.addCircle.toUnorientedDiagram h.addCircle (x.addLoop b) =
      extendLabel (generatorEquiv D.toUnorientedDiagram h x) (labelEquiv b) := by
  refine generator_ext rfl fun p => ?_
  rcases p with d | i
  · refine (label_generatorEquiv D.addCircle.toUnorientedDiagram h.addCircle _ d).trans ?_
    exact (label_generatorEquiv D.toUnorientedDiagram h x d).symm
  · refine (label_generatorEquiv_inr D.addCircle.toUnorientedDiagram h.addCircle _ i).trans ?_
    induction i using Fin.lastCases with
    | last =>
      exact (congrArg labelEquiv (EnhancedState.loopLabel_addLoop x b)).trans
        (extendLabel_last _ _).symm
    | cast i =>
      refine (congrArg labelEquiv ?_).trans
        ((label_generatorEquiv_inr D.toUnorientedDiagram h x i).symm.trans
          (extendLabel_castSucc _ _ i).symm)
      exact Fin.lastCases_castSucc (motive := fun _ => Bool) i

/-- The value of the official birth map. -/
theorem birthMap_addLoop (P : PD) (y : EnhancedState P → R) (x : EnhancedState P) (b : Bool) :
    birthMap R P y (x.addLoop b) = frobeniusUnit (labelEquiv b) * y x := by
  have h₁ : birthMap R P y = circleTensor R P (y ⊗ₜ[R] 1) := by
    show circleTensor R P (LinearMap.lTensor _ (Algebra.linearMap R (DualNumber R))
      ((TensorProduct.rid R _).symm y)) = _
    rw [TensorProduct.rid_symm_apply, LinearMap.lTensor_tmul, Algebra.linearMap_apply, map_one]
  rw [h₁]
  show y (x.addLoop b).removeLoop * (if (x.addLoop b).loopLabel = true then TrivSqZeroExt.snd 1
    else TrivSqZeroExt.fst 1) = _
  rw [EnhancedState.removeLoop_addLoop, EnhancedState.loopLabel_addLoop, mul_comm]
  cases b <;> simp [labelEquiv, frobeniusUnit]

/-- **The births agree.**  The chain map of the birth of a circle on the generators of a planar
diagram is the official one, `y ↦ y ⊗ 1`, on the chains of its code. -/
theorem birthChains_comp_chainEquiv :
    birthChains R D ∘ₗ (chainEquiv R D.toUnorientedDiagram h).toLinearMap =
      (chainEquiv R D.addCircle.toUnorientedDiagram h.addCircle).toLinearMap ∘ₗ
        birthMap R (ofUnoriented D.toUnorientedDiagram h) := by
  refine LinearMap.ext fun y => funext fun g => ?_
  obtain ⟨S, rfl⟩ := (generatorEquiv D.addCircle.toUnorientedDiagram h.addCircle).surjective g
  obtain ⟨x, b, rfl⟩ : ∃ x : EnhancedState (ofUnoriented D.toUnorientedDiagram h), ∃ b : Bool,
      S = x.addLoop b :=
    ⟨_, _, (EnhancedState.addLoop_removeLoop (D := ofUnoriented D.toUnorientedDiagram h) S).symm⟩
  refine (congrArg _ (generatorEquiv_addLoop D h x b)).trans ((birthChains_apply _ _ _).trans ?_)
  refine Eq.trans ?_ (chainEquiv_apply D.addCircle.toUnorientedDiagram h.addCircle
    (birthMap R (ofUnoriented D.toUnorientedDiagram h) y) (x.addLoop b)).symm
  refine Eq.trans (congrArg _ ?_) (birthMap_addLoop _ y x b).symm
  exact chainEquiv_apply D.toUnorientedDiagram h y x

/-- The value of the official death map. -/
theorem deathMap_apply (P : PD) (f : EnhancedState P.addLoop → R) (x : EnhancedState P) :
    deathMap R P f x = f (x.addLoop true) := by
  obtain ⟨z, rfl⟩ := (circleTensorEquiv R P).surjective f
  show TensorProduct.rid R _ (LinearMap.lTensor _ (counit R)
    ((circleTensorEquiv R P).symm (circleTensorEquiv R P z))) x = circleTensor R P z _
  rw [LinearEquiv.symm_apply_apply]
  induction z with
  | zero => simp
  | add z w hz hw => rw [map_add, map_add, Pi.add_apply, hz, hw, map_add, Pi.add_apply]
  | tmul y a =>
    rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    show counit R a * y x = y (x.addLoop true).removeLoop *
      (if (x.addLoop true).loopLabel = true then TrivSqZeroExt.snd a else TrivSqZeroExt.fst a)
    rw [EnhancedState.removeLoop_addLoop, EnhancedState.loopLabel_addLoop, mul_comm, if_pos rfl]
    rfl

/-- **The deaths agree.**  The chain map of the death of a circle on the generators of a planar
diagram is the official one, `y ⊗ a ↦ ε(a) y`, on the chains of its code. -/
theorem deathChains_comp_chainEquiv :
    deathChains R D ∘ₗ (chainEquiv R D.addCircle.toUnorientedDiagram h.addCircle).toLinearMap =
      (chainEquiv R D.toUnorientedDiagram h).toLinearMap ∘ₗ
        deathMap R (ofUnoriented D.toUnorientedDiagram h) := by
  refine LinearMap.ext fun f => funext fun g => ?_
  obtain ⟨x, rfl⟩ := (generatorEquiv D.toUnorientedDiagram h).surjective g
  refine (deathChains_apply _ _).trans ?_
  refine Eq.trans ?_ (chainEquiv_apply D.toUnorientedDiagram h
    (deathMap R (ofUnoriented D.toUnorientedDiagram h) f) x).symm
  refine Eq.trans ?_ (deathMap_apply _ f x).symm
  refine (congrArg _ (generatorEquiv_addLoop D h x true).symm).trans ?_
  exact chainEquiv_apply D.addCircle.toUnorientedDiagram h.addCircle f (x.addLoop true)

end Published2.Links.Khovanov
