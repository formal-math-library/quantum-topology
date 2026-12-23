/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass.KOrientedBundle
import Canon.Lemmas.KTheory.CompactThom.TwistedThom
import Canon.Lemmas.FurtherProofs.PushForward.ThomGenerator

/-!
# Thom classes generate the `K`-groups of the fibres

For every compact group the Thom class of a module of spinors of a representation `V` is a free
generator of the equivariant `K`-group with compact supports of `V` over the representation ring.
So a Thom class of an equivariant vector bundle restricts on the fibre over each point to a free
generator over the representation ring of the stabiliser.

## Main results

* `KTheory.SpinorModule.isFreeGenerator_thomClass_of_compact`: Thom classes of representations.
* `KTheory.EquivariantVectorBundle.IsThomClass.isFreeGenerator`: Thom classes of vector bundles.
-/

namespace KTheory

open CompactOperatorBundle

/-- **The Thom class of a module of spinors is a free generator** over the representation ring, for
every compact group. -/
theorem SpinorModule.isFreeGenerator_thomClass_of_compact {K V : Type*} [Group K]
    [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [MulAction K V] [ContinuousSMul K V] {q : V → ℝ}
    (S : SpinorModule K V q) : IsFreeGenerator S.thomClass := by
  have := S.isClosedEmbedding_clifford.isEmbedding.t2Space
  refine S.isFreeGenerator_thomClass fun f z => ?_
  obtain ⟨y, hy, hy'⟩ := ((trivialTwisting K _ ℂ).thomHom_bijective f S).existsUnique z
  have h := (trivialTwisting K (WithTrivialAction K PUnit) ℂ).isThomImage_thomHom f S
  refine ⟨y, hy ▸ h y, fun y' h' => hy' y' (Subtype.ext ?_)⟩
  exact (h y').unique h'

/-- **The restriction of a Thom class to a fibre is a free generator** of the `K`-group of the fibre
with compact supports, over the representation ring of the stabiliser of the point. -/
theorem EquivariantVectorBundle.IsThomClass.isFreeGenerator {G X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] {E : EquivariantVectorBundle G X} {u : E.totalK}
    (hu : E.IsThomClass u) (x : X) :
    IsFreeGenerator ((E.isBundleMap_fibreMap x).twistedMap (E.isProperMap_fibreMap x) u).1 := by
  obtain ⟨q, S, hS⟩ := hu x
  exact hS ▸ S.isFreeGenerator_thomClass_of_compact

end KTheory
