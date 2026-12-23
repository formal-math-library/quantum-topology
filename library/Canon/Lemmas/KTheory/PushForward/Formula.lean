/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass.Pushforward
import Canon.Lemmas.KTheory.CompactThom.TwistedThom

/-!
# The value of the push-forward along a `K`-oriented map

The Thom homomorphism of the representation is an isomorphism, so the push-forward of a class is the
class that it takes to the extension by zero of the Thom image.

## Main results

* `KTheory.KOrientation.pushforward_eq_iff`: the push-forward through the Thom homomorphisms.
-/

noncomputable section

open Topology

namespace KTheory.KOrientation

open CompactOperatorBundle

variable {G X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] {f : EquivariantMap G X Y}
  {a b : ℕ} (O : KOrientation f a b) [ContinuousSMul G Y] [T2Space Y] {H₁ P₁ H₂ P₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  (σ : CompactOperatorBundle G X H₁ P₁) (τ : CompactOperatorBundle G Y H₂ P₂)

/-- The inverse of the Thom isomorphism. -/
theorem thomInverse_eq_iff (w : (τ.pullback (compFst (V := O.Thickening)
      (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y))).twistedK)
    (y : τ.TwistedKDegree b) :
    O.thomInverse τ w = y ↔
      τ.thomHom (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y) O.spinors y = w :=
  (AddEquiv.symm_apply_eq (τ.thomEquiv (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y)
    O.spinors)).trans eq_comm

variable (θ : MoritaEquivalence (σ.pullback (O.normal.toBase a)) (τ.pullback O.tubeToBase))
  (x : σ.TwistedKDegree a)

/-- The push-forward, step by step. -/
theorem pushforward_apply : O.pushforward σ τ θ x =
    O.thomInverse τ (τ.twistedPushOpen O.tubeToBase (compFst (V := O.Thickening)
      (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y)) O.tube (fun _ => rfl)
      O.isOpenEmbedding_tube (θ.equiv (O.normal.thomHom a σ x))) := by
  delta pushforward
  -- unification would compute the groups
  with_reducible_and_instances
    exact (AddMonoidHom.comp_apply _ _ x).trans (congrArg _ ((AddMonoidHom.comp_apply _ _ x).trans
      (congrArg _ ((AddMonoidHom.comp_apply _ _ x).trans
        (congrFun (AddEquiv.coe_toAddMonoidHom θ.equiv) _)))))

/-- **The push-forward** of `x` is the class whose Thom image is the extension by zero of the Thom
image of `x`. -/
theorem pushforward_eq_iff (y : τ.TwistedKDegree b) :
    O.pushforward σ τ θ x = y ↔
      τ.thomHom (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y) O.spinors y =
        τ.twistedPushOpen O.tubeToBase (compFst (V := O.Thickening)
          (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y)) O.tube (fun _ => rfl)
          O.isOpenEmbedding_tube (θ.equiv (O.normal.thomHom a σ x)) := by
  with_reducible_and_instances
    exact (Eq.congr_left (O.pushforward_apply σ τ θ x)).trans (O.thomInverse_eq_iff τ _ y)

end KTheory.KOrientation
