/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPairing
import Canon.Lemmas.KTheory.Banach.Action
import Canon.Lemmas.KTheory.TwistingClasses

/-!
# Values of the push-forward along an open embedding

The push-forward along an open embedding takes the class of an invariant idempotent section to
that of its extension by zero.  The rank of a class at a frame over the open set does not change,
and the rank at a frame off the open set is zero.

## Main results

* `FurtherNotions.TwistedPairing.pushOpen_of_idempotentOfSection`: classes of idempotent sections.
* `FurtherNotions.TwistedPairing.traceHom_pushOpen`: ranks over the open set.
* `FurtherNotions.TwistedPairing.traceHom_pushOpen_of_notMem`: ranks off the open set.
-/

noncomputable section

open Topology KTheory CompactOperatorBundle

namespace FurtherNotions.TwistedPairing

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G X Y Z H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] [T2Space Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)
  (a : EquivariantMap G Y X) (b : EquivariantMap G Z X) (j : EquivariantMap G Y Z)
  (hab : ∀ y, b.1 (j.1 y) = a.1 y) (hj : IsOpenEmbedding j.1)

/-- A section with a unit adjoined, extended by zero, keeps its scalar part. -/
theorem extendUnit_apply (x : Unitization ℂ (τ.pullback a).sectionAlgebra) :
    τ.extendUnit a b j hab hj x =
      Unitization.inl x.fst + (τ.extendByZero a b j hab hj x.snd : Unitization ℂ _) := by
  simp [extendUnit, Unitization.lift_apply, Unitization.algebraMap_eq_inl]

/-- The section part of an extension by zero of an element `x` of the algebra of sections with a
unit adjoined has the values of that of `x` at the frames over the open set. -/
theorem traceAt_extendUnit (q : τ.PullbackFrames a)
    (x : Unitization ℂ (τ.pullback a).sectionAlgebra) :
    (τ.pullback b).traceAt (τ.frameMap a b j hab q) (τ.extendUnit a b j hab hj x) =
      (τ.pullback a).traceAt q x := by
  rw [traceAt_apply, traceAt_apply, extendUnit_apply]
  simp only [Unitization.snd_add, Unitization.snd_inl, Unitization.snd_inr, zero_add]
  have h : (τ.extendByZero a b j hab hj x.snd).1 (τ.frameMap a b j hab q) = x.snd.1 q :=
    (τ.isOpenEmbedding_frameMap a b j hab hj).injective.extend_apply _ _ _
  rw [h]

/-- The section part of an extension by zero vanishes at the frames off the open set. -/
theorem traceAt_extendUnit_of_notMem (r : τ.PullbackFrames b) (hr : r.1.1 ∉ Set.range j.1)
    (x : Unitization ℂ (τ.pullback a).sectionAlgebra) :
    (τ.pullback b).traceAt r (τ.extendUnit a b j hab hj x) = 0 := by
  rw [traceAt_apply, extendUnit_apply]
  simp only [Unitization.snd_add, Unitization.snd_inl, Unitization.snd_inr, zero_add]
  have h : (τ.extendByZero a b j hab hj x.snd).1 r = 0 :=
    Function.extend_apply' _ _ _ fun ⟨q, hq⟩ =>
      hr ⟨q.1.1, congrArg (fun r : τ.PullbackFrames b => r.1.1) hq⟩
  rw [h]
  simp

/-- **Ranks over the open set**: the rank of a push-forward at a frame over the open set is that
of the class. -/
theorem traceHom_pushOpen (q : τ.PullbackFrames a) (x : equivariantK0 (τ.pullback a).action) :
    equivariantK0.traceHom ((τ.pullback b).traceAt (τ.frameMap a b j hab q))
        ((τ.pullback b).traceAt_mul_comm _) (τ.pushOpen a b j hab hj x) =
      equivariantK0.traceHom ((τ.pullback a).traceAt q) ((τ.pullback a).traceAt_mul_comm q) x := by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (equivariantK0.traceHom ((τ.pullback b).traceAt (τ.frameMap a b j hab q))
      ((τ.pullback b).traceAt_mul_comm _)).comp (τ.pushOpen a b j hab hj))
    (ψ := equivariantK0.traceHom ((τ.pullback a).traceAt q)
      ((τ.pullback a).traceAt_mul_comm q)) fun Q => ?_) x
  simp only [pushOpen, equivariantK0.map, AddMonoidHom.comp_apply, equivariantK0.lift_of,
    equivariantK0.traceHom_of]
  rw [← traceAt_extendUnit τ a b j hab hj]
  exact congrArg _ (AddMonoidHom.map_trace (τ.extendUnit a b j hab hj) Q.matrix).symm

/-- **Ranks off the open set**: the rank of a push-forward at a frame off the open set is zero. -/
theorem traceHom_pushOpen_of_notMem (r : τ.PullbackFrames b) (hr : r.1.1 ∉ Set.range j.1)
    (x : equivariantK0 (τ.pullback a).action) :
    equivariantK0.traceHom ((τ.pullback b).traceAt r) ((τ.pullback b).traceAt_mul_comm _)
      (τ.pushOpen a b j hab hj x) = 0 := by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (equivariantK0.traceHom ((τ.pullback b).traceAt r)
      ((τ.pullback b).traceAt_mul_comm _)).comp (τ.pushOpen a b j hab hj))
    (ψ := 0) fun Q => ?_) x
  simp only [pushOpen, equivariantK0.map, AddMonoidHom.comp_apply, equivariantK0.lift_of,
    equivariantK0.traceHom_of, AddMonoidHom.zero_apply]
  rw [← traceAt_extendUnit_of_notMem τ a b j hab hj r hr (Matrix.trace Q.matrix)]
  exact congrArg _ (AddMonoidHom.map_trace (τ.extendUnit a b j hab hj) Q.matrix).symm

/-- The extension by zero of an invariant section is invariant. -/
theorem translate_extendByZero (g : G) (s : (τ.pullback a).sectionAlgebra) :
    (τ.pullback b).translate g (τ.extendByZero a b j hab hj s) =
      τ.extendByZero a b j hab hj ((τ.pullback a).translate g s) := by
  have h := τ.extendUnit_action a b j hab hj g (s : Unitization ℂ (τ.pullback a).sectionAlgebra)
  have hs : ∀ t : (τ.pullback a).sectionAlgebra, τ.extendUnit a b j hab hj (t : Unitization ℂ _) =
      (τ.extendByZero a b j hab hj t : Unitization ℂ _) := fun t => by
    rw [extendUnit_apply, Unitization.fst_inr, Unitization.snd_inr, Unitization.inl_zero, zero_add]
  rw [action_inr, hs, hs, action_inr] at h
  exact (Unitization.inr_injective h).symm

/-- **Classes of idempotent sections**: the push-forward of the class of an invariant idempotent
section is the class of its extension by zero. -/
theorem pushOpen_of_idempotentOfSection (e : (τ.pullback a).sectionAlgebra) (he : e * e = e)
    (hinv : ∀ g, (τ.pullback a).translate g e = e) :
    τ.pushOpen a b j hab hj (equivariantK0.of ((τ.pullback a).idempotentOfSection e he hinv)) =
      equivariantK0.of ((τ.pullback b).idempotentOfSection (τ.extendByZero a b j hab hj e)
        ((map_mul (τ.extendByZero a b j hab hj) e e).symm.trans (congrArg _ he))
        fun g => (translate_extendByZero τ a b j hab hj g e).trans (congrArg _ (hinv g))) := by
  simp only [pushOpen, equivariantK0.map, equivariantK0.lift_of]
  refine equivariantK0.of_eq_of_equivalent (EquivariantIdempotent.equivalent_of_reindex
    (Equiv.refl _) (Matrix.ext fun i k => ?_) fun g => rfl)
  refine Eq.trans ?_ (extendUnit_apply τ a b j hab hj (e : Unitization ℂ _)).symm
  rw [Unitization.fst_inr, Unitization.snd_inr, Unitization.inl_zero, zero_add]
  rfl

end FurtherNotions.TwistedPairing
