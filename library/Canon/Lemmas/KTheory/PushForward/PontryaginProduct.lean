/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PontryaginExists
import Canon.Lemmas.KTheory.PushForward.ProductOver
import Canon.Lemmas.KTheory.PushForward.TwoSteps

/-!
# The Pontryagin product is a push-forward

The Pontryagin product of two classes in the twisted `K`-theory of a compact group is the
push-forward of their exterior product along the multiplication, for the `K`-orientation that the
spinors of the Lie algebra give.

## Main definitions

* `KTheory.ConjugationTwisting.mulOrientation`: the `K`-orientation of the multiplication.
* `KTheory.ConjugationTwisting.mulTwisting`: the identification of the twistings along it.

## Main results

* `KTheory.ConjugationTwisting.isPontryaginProduct_iff_pushforward`: the Pontryagin product is the
  push-forward.
-/

noncomputable section

open Topology
open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

open CompactOperatorBundle FurtherNotions.PontryaginProduct

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {n : Type} [Fintype n] [DecidableEq n] (G : Subgroup (Matrix.unitaryGroup n ℂ))

/-- The matrices are a topological group. -/
theorem isTopologicalAddGroup_matrixConj : IsTopologicalAddGroup (MatrixConj G) :=
  inferInstanceAs (IsTopologicalAddGroup (Matrix n n ℂ))

/-- The matrices are a topological vector space. -/
theorem continuousSMul_matrixConj : ContinuousSMul ℝ (MatrixConj G) :=
  inferInstanceAs (ContinuousSMul ℝ (Matrix n n ℂ))

/-- The matrices are locally compact. -/
theorem locallyCompactSpace_matrixConj : LocallyCompactSpace (MatrixConj G) :=
  inferInstanceAs (LocallyCompactSpace (Matrix n n ℂ))

attribute [local instance] isTopologicalAddGroup_matrixConj continuousSMul_matrixConj
  locallyCompactSpace_matrixConj

/-- The Lie algebra is locally compact. -/
theorem locallyCompactSpace_adjointSpace : LocallyCompactSpace (AdjointSpace G) :=
  have : FiniteDimensional ℝ (MatrixConj G) := inferInstanceAs (FiniteDimensional ℝ (Matrix n n ℂ))
  have h : IsClosed (adjointSubspace G : Set (MatrixConj G)) :=
    (adjointSubspace G).closed_of_finiteDimensional
  h.isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- The space of a compact group is compact. -/
theorem compactSpace_conjugation [CompactSpace G] : CompactSpace (Conjugation G) :=
  inferInstanceAs (CompactSpace G)

attribute [local instance] locallyCompactSpace_adjointSpace compactSpace_conjugation

-- The actions on products of these spaces are found much faster in this order.
attribute [local instance 2000] Prod.mulAction Conjugation.instMulAction
  MatrixConj.instMulActionSubtypeMatrixComplexMemSubmonoidUnitaryGroupSubgroup
  AdjointSpace.instMulActionSubtypeMatrixComplexMemSubmonoidUnitaryGroupSubgroup
  WithTrivialAction.instMulAction DivInvMonoid.toMonoid Group.toDivInvMonoid Subgroup.toGroup

variable {G} {d : ℕ}

/-- The coordinates in `ℝ^(d + d)` and in `ℝ^d × ℝ^d` agree over the multiplication. -/
theorem pairMul_splitSuspended (z : Suspended G (Conjugation G × Conjugation G) (d + d)) :
    (pairMul d).1 ((splitSuspended G (Conjugation G) (Conjugation G) d d).1 z) =
      (Conjugation.mulMap (G := G)).1 z.1 :=
  rfl

variable [CompactSpace G] (S : SpinOrientation G d) {δ : ℝ}
  (hδ : IsOpenEmbedding (mulTube (G := G) (d := d) δ).1)

/-- **The `K`-orientation of the multiplication** of a group, from degree `-2d` to `-d`: its tubular
neighbourhood in the matrices times the Lie algebra, with their spinors. -/
def mulOrientation : KOrientation (Conjugation.mulMap (G := G)) (d + d) d :=
  .ofSteps S.matrices S.matrices S.lie (isHomeomorph_splitSuspended d d) hδ fun z =>
    targetMap_mulTube δ ((splitSuspended G (Conjugation G) (Conjugation G) d d).1 z, 0)

variable {H P : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G (Conjugation G) H P)

/-- The tubular neighbourhood lies over the multiplication, which identifies the pull-back of a
twisting along the multiplication with the twisting. -/
def mulTwisting : MoritaEquivalence ((τ.pullback Conjugation.mulMap).pullback
    ((mulOrientation S hδ).normal.toBase (d + d))) (τ.pullback (mulOrientation S hδ).tubeToBase) :=
  KOrientation.stepTwisting (σ := τ.pullback Conjugation.mulMap) (τ := τ) (c := pairMul d)
    S.matrices S.matrices S.lie (isHomeomorph_splitSuspended d d) hδ
    (isBundleMap_pullback τ Conjugation.mulMap) pairMul_splitSuspended (targetMap_mulTube δ)

variable {τ} {μ : MultiplicationIso τ} {a b y : τ.TwistedKDegree d}

-- The twisted groups over the product spaces agree by unfolding long instance paths.
set_option maxHeartbeats 1000000 in
/-- The push-forward of the exterior product is the Pontryagin product. -/
theorem pushforward_productOver (hδ₀ : 0 < δ) (h : IsPontryaginProduct τ μ S a b y) :
    (mulOrientation S hδ).pushforward (τ.pullback Conjugation.mulMap) τ (mulTwisting S hδ τ)
      (μ.productOver d d a b) = y := by
  obtain ⟨π, j, hj, hjX, ab, abB, yB, z, hπ₁, hπ₂, hf, hab, habB, hyB, hz, hpush⟩ :=
    isTubeProduct_of_isPontryaginProduct h
  have hx := (μ.isProduct_push_productOver (c := pairMul d) pairMul_splitSuspended
    (ν := suspendedSquare μ d) rfl rfl (fun _ _ => rfl) a b).unique hab
  refine (KOrientation.pushforward_eq_iff_of_steps S.matrices S.matrices S.lie
    (isHomeomorph_splitSuspended d d) hδ (isBundleMap_pullback τ Conjugation.mulMap)
    pairMul_splitSuspended (targetMap_mulTube δ) (O := mulOrientation S hδ)
    (M := mulTwisting S hδ τ) rfl HEq.rfl hx habB hyB hz).2 ?_
  exact (pushOpen_eq_of_witness (τ := τ) lieProjection_out lieProjection_smul hπ₁ hπ₂ hδ hj
    (targetMap_mulTube δ) hjX (exists_scale_mulTube hδ₀) hf habB.augmentation_eq_zero).trans hpush

/-- **The Pontryagin product is the push-forward** of the exterior product along the multiplication,
for every tubular neighbourhood. -/
theorem isPontryaginProduct_iff_pushforward (hμ : μ.IsAssociative)
    (hd : d = Module.finrank ℝ (AdjointSpace G)) (hδ₀ : 0 < δ) :
    IsPontryaginProduct τ μ S a b y ↔
      (mulOrientation S hδ).pushforward (τ.pullback Conjugation.mulMap) τ (mulTwisting S hδ τ)
        (μ.productOver d d a b) = y := by
  refine ⟨pushforward_productOver S hδ hδ₀, fun h => ?_⟩
  obtain ⟨y', hy', -⟩ := existsUnique_isPontryaginProduct hμ hd S a b
  exact (pushforward_productOver S hδ hδ₀ hy').symm.trans h ▸ hy'

end KTheory.ConjugationTwisting
