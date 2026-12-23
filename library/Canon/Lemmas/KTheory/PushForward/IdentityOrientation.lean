/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.OpenEmbedding

/-!
# The `K`-orientation of an open embedding

An open embedding `i : X → Y` is `K`-oriented, with any representation with spinors as normal
bundle.  A map of twistings over `i` identifies them on the tubular neighbourhood.

## Main definitions

* `KTheory.KOrientation.openOrientation`: the orientation.
* `KTheory.KOrientation.openMorita`: the identification.
-/

noncomputable section

open Topology

namespace KTheory.KOrientation

open CompactOperatorBundle

variable {G V X Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [MulAction G V] [ContinuousSMul G V] {q : V → ℝ} (S : SpinorModule G V q)
  {i : EquivariantMap G X Y} (hi : IsOpenEmbedding i.1) (a : ℕ) {H P Q : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
  {σ : CompactOperatorBundle G X H P} {τ : CompactOperatorBundle G Y H Q} {F : P → Q}
  (hF : IsBundleMap σ τ i.1 F)

/-- The orientation of an open embedding with the product with a representation as normal bundle. -/
abbrev openOrientation : KOrientation i a a :=
  ofEmbedding S S (timesMap (timesMap i (WithTrivialAction G (EuclideanSpace ℝ (Fin a)))) V)
    ((hi.prodMap .id).prodMap .id) fun _ _ => rfl

/-- The identification of two twistings on the tubular neighbourhood that a map of twistings over
the open embedding gives. -/
abbrev openMorita : MoritaEquivalence (σ.pullback ((openOrientation S hi a).normal.toBase a))
    (τ.pullback (openOrientation S hi a).tubeToBase) :=
  .ofIsBundleMap (isBundleMap_tubeFrames _ (KOrientedBundle.productCoordinate S)
    (timesMap (timesMap i (WithTrivialAction G (EuclideanSpace ℝ (Fin a)))) V) (fun _ => rfl) σ τ
    (isBundleMap_pullbackFrames hF (compFst EquivariantMap.fst) (compFst EquivariantMap.fst)
      (timesMap (timesMap i (WithTrivialAction G (EuclideanSpace ℝ (Fin a)))) V) fun _ => rfl))

end KTheory.KOrientation
