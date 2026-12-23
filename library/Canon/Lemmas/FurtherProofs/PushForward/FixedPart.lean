/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.EquivariantTrace
import Canon.Lemmas.KTheory.UnitalRestriction
import Canon.Lemmas.FurtherProofs.PushForward.LineMap

/-!
# Twisted classes at an element of a commutative group

The twisted `K`-groups of a commutative group are localised at one of its elements `t`: a class is
zero there if a class of representations whose character does not vanish at `t` kills its
restriction to the points that `t` fixes.

## Main definitions

* `KTheory.fixedPart`: the points fixed by an element, with their inclusion.
* `KTheory.CompactOperatorBundle.IsZeroAt`: the classes that are zero at an element.
* `KTheory.CompactOperatorBundle.IsZeroAlong`: the same for classes of another group.
-/

noncomputable section

open Topology

namespace KTheory

variable {K X : Type*} [Group K] [IsMulCommutative K] [MulAction K X]

variable (X) in
/-- The points that an element of a commutative group fixes. -/
def fixedPart (t : K) : SubMulAction K X where
  carrier := {x | t • x = x}
  smul_mem' k x hx := by
    rw [Set.mem_ofPred_eq, smul_smul, mul_comm' t k, mul_smul, hx]

variable [TopologicalSpace X]

/-- Their inclusion. -/
def fixedInclusion (t : K) : EquivariantMap K (fixedPart X t) X :=
  ⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ _ => rfl⟩

variable [TopologicalSpace K] [ContinuousSMul K X]

/-- They are closed. -/
theorem isProperMap_fixedInclusion [T2Space X] (t : K) :
    IsProperMap (fixedInclusion (X := X) t).1 :=
  (isClosed_eq (continuous_const_smul t) continuous_id).isClosedEmbedding_subtypeVal.isProperMap

variable {H P : Type*} [T2Space X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction K P]

/-- The class `z` **is zero at `t`**: a class of representations whose character does not vanish at `t` kills
its restriction to the points that `t` fixes. -/
def CompactOperatorBundle.IsZeroAt (τ : CompactOperatorBundle K X H P) (t : K)
    (z : equivariantK0 τ.action) : Prop :=
  ∃ e : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ)), equivariantK0.character t e ≠ 0 ∧
    repAct e (τ.pullbackK0 (fixedInclusion t) (isProperMap_fixedInclusion t) z) = 0

variable {G Z Q : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace Z] [T2Space Z]
  [MulAction G Z] [ContinuousSMul G Z] [TopologicalSpace Q] [MulAction G Q]

/-- The class `z` for a group `G`, read for a commutative group `K` and multiplied with the class `f` of
representations of `K`, is zero at `t`. -/
def CompactOperatorBundle.IsZeroAlong (τ : CompactOperatorBundle G Z H Q) (φ : K →ₜ* G) (t : K)
    (f : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ))) (z : equivariantK0 τ.action) : Prop :=
  (τ.along φ).IsZeroAt t (repAct f (τ.alongK0 φ z))

end KTheory
