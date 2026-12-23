/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.GroupRestriction
import Canon.Lemmas.KTheory.FHT.PairingTransport
import Canon.Lemmas.FurtherProofs.PushForward.LineMap

/-!
# Push-forward along frames of a point

An equivariant open embedding `J` of a space `W` in the base of a twisting is given with frames over
it that are moved by the group as those of a twisting of a point.  The class of the trivial representation
at the point times a class of functions on `W` is extended by zero to a twisted class.

## Main definitions

* `KTheory.CompactOperatorBundle.PointFrames`: the frames.
* `KTheory.CompactOperatorBundle.PointFrames.IsPush`: the push-forward of classes of functions.
* `KTheory.repPull`: the restriction of classes of representations to another group.
-/

noncomputable section

open Topology

namespace KTheory

variable {G K : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]

/-- The restriction of representations along a homomorphism. -/
def repPull (ψ : K →ₜ* G) : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)) →+
    equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ)) :=
  equivariantK0.restrict ψ

namespace CompactOperatorBundle

variable {G W W' Z H P : Type} [Group G] [TopologicalSpace G] [TopologicalSpace W] [MulAction G W]
  [ContinuousSMul G W] [TopologicalSpace W'] [MulAction G W'] [ContinuousSMul G W']
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G Z H P)

/-- **Frames over the map `J` that come from a twisting of a point**, with the class of the trivial
representation there. -/
structure PointFrames (J : EquivariantMap G W Z) where
  /-- The frames of the twisting of the point. -/
  Frames : Type
  /-- Their topology. -/
  [topologicalSpace : TopologicalSpace Frames]
  /-- Their action. -/
  [mulAction : MulAction G Frames]
  /-- The twisting of the point. -/
  twisting : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) H Frames
  /-- The class of the trivial representation. -/
  unit : equivariantK0 twisting.action
  /-- It is this class. -/
  isSplitRepresentationClass :
    twisting.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) unit
  /-- The map of the frames. -/
  frame : Frames × W → P
  /-- It is a map of twistings. -/
  isBundleMap : IsBundleMap (twisting.prodSpace W) τ (fun q => J.1 q.2) frame

namespace PointFrames

variable {τ} {J : EquivariantMap G W Z} (D : τ.PointFrames J)

instance : TopologicalSpace D.Frames :=
  D.topologicalSpace

instance : MulAction G D.Frames :=
  D.mulAction

/-- The frames over a map to `W`. -/
def comp (k : EquivariantMap G W' W) : τ.PointFrames (J.compMap k) where
  Frames := D.Frames
  twisting := D.twisting
  unit := D.unit
  isSplitRepresentationClass := D.isSplitRepresentationClass
  frame q := D.frame (q.1, k.1 q.2)
  isBundleMap :=
    { continuous_map := D.isBundleMap.continuous_map.comp
        (continuous_fst.prodMk (k.1.continuous.comp continuous_snd))
      proj_map := fun q => D.isBundleMap.proj_map (q.1, k.1 q.2)
      map_act := fun q u => D.isBundleMap.map_act (q.1, k.1 q.2) u
      map_smul := fun g q => (congrArg (fun w => D.frame (g • q.1, w)) (k.2 g q.2)).trans
        (D.isBundleMap.map_smul g (q.1, k.1 q.2)) }

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space W] [T2Space Z]

/-- The class `z` is the **push-forward of the class `u`** of functions on `W`: the extension by zero of its
product with the class of the trivial representation at the point. -/
def IsPush (hJ : IsOpenEmbedding J.1) (u : ScalarK G W) (z : equivariantK0 τ.action) : Prop :=
  ∃ w, (D.twisting.prodPairing W).IsProduct D.unit u w ∧
    D.isBundleMap.push (hJ.comp (Homeomorph.uniqueProd _ W).isOpenEmbedding) w = z

end PointFrames

end CompactOperatorBundle

end KTheory
