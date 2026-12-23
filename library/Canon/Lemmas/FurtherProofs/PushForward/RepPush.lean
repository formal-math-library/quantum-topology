/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.BaseChart
import Canon.Lemmas.FurtherProofs.PushForward.Localise.Basic
import Canon.Lemmas.FurtherProofs.PushForward.PointFramesPull
import Canon.Lemmas.FurtherProofs.PushForward.RepAction
import Canon.Lemmas.FurtherProofs.PushForward.RepMultiples
import Canon.Lemmas.FurtherProofs.PushForward.StablePush

/-!
# Multiples and restrictions of push-forwards from a point

The push-forward of classes of functions along frames that come from a twisting of a point is linear
over the representation ring, and it can be read for another group.

## Main results

* `KTheory.CompactOperatorBundle.PointFrames.IsPush.repAct`,
  `KTheory.CompactOperatorBundle.IsStablePush.repAct`: multiples of push-forwards.
* `KTheory.CompactOperatorBundle.PointFrames.exists_along`: push-forwards for another group.
-/

noncomputable section

open Topology

namespace KTheory.CompactOperatorBundle

variable {G W Z H P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W] [TopologicalSpace Z] [T2Space Z]
  [MulAction G Z] [ContinuousSMul G Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G Z H P} {J : EquivariantMap G W Z} {hJ : IsOpenEmbedding J.1}
  {u : ScalarK G W} {z : equivariantK0 τ.action}

/-- **The push-forward is linear** over the representation ring. -/
theorem PointFrames.IsPush.repAct {D : τ.PointFrames J} (h : D.IsPush hJ u z)
    (r : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) :
    D.IsPush hJ (KTheory.repAct r u) (KTheory.repAct r z) := by
  obtain ⟨w, hw, rfl⟩ := h
  have h := hw.repAct_repAct (repOne G) r
  rw [repAct_repOne, repAct_repOne] at h
  exact ⟨KTheory.repAct r w, h, map_repAct _ _ r w⟩

/-- Push-forwards in multiples are linear over the representation ring. -/
theorem IsStablePush.repAct (h : τ.IsStablePush hJ u z)
    (r : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) :
    τ.IsStablePush hJ (KTheory.repAct r u) (KTheory.repAct r z) := by
  obtain ⟨Q₀, i₁, i₂, σ₀, c₀, Q, i₃, i₄, τ', ν, D, z', hc₀, hz, hD⟩ := h
  exact ⟨Q₀, i₁, i₂, σ₀, c₀, Q, i₃, i₄, τ', ν, D, KTheory.repAct r z', hc₀, hz.repAct r,
    hD.repAct r⟩

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]

/-- **Frames of a point are read for another group**, with the push-forwards along them. -/
theorem PointFrames.exists_along (D : τ.PointFrames J) (hJ : IsOpenEmbedding J.1) (φ : K →ₜ* G)
    (hJ' : IsOpenEmbedding (ConjugationTwisting.alongMap φ J).1) :
    ∃ D' : (τ.along φ).PointFrames (ConjugationTwisting.alongMap φ J), ∀ {u z}, D.IsPush hJ u z →
      D'.IsPush hJ' (scalarPull (W := Along φ W) (v := Along.out) (map_continuous φ)
        isProperMap_id (fun _ _ => rfl) u) (τ.alongK0 φ z) := by
  let κ : CompactOperatorBundle K (WithTrivialAction K PUnit.{1}) H (Along φ D.Frames) :=
    D.twisting.along φ
  have hκ : IsBundleMapAlong φ.toMonoidHom κ D.twisting
      (id : PUnit → PUnit) (fun p : Along φ D.Frames => p.out) :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hid : IsProperMap (id : PUnit.{1} → PUnit) := isProperMap_id
  have hv : IsProperMap (Along.out : Along φ W → W) := isProperMap_id
  have hE : IsBundleMap (κ.prodSpace (Along φ W)) (τ.along φ)
      (fun q => (ConjugationTwisting.alongMap φ J).1 q.2)
      fun q : Along φ D.Frames × Along φ W => Along.mk φ (D.frame (q.1.out, q.2.out)) :=
    { continuous_map := D.isBundleMap.continuous_map
      proj_map := fun q => D.isBundleMap.proj_map (q.1.out, q.2.out)
      map_act := fun q u => D.isBundleMap.map_act (q.1.out, q.2.out) u
      map_smul := fun k q => D.isBundleMap.map_smul (φ k) (q.1.out, q.2.out) }
  refine ⟨⟨_, κ, _, D.isSplitRepresentationClass.pullClass hκ hid (map_continuous φ), _, hE⟩,
    fun {u z} hz => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hz
  refine ⟨_, isProduct_pullClass (map_continuous φ) hκ hid hv (fun _ _ => rfl) hw, ?_⟩
  refine Eq.trans (IsBundleMapAlong.pullClass_push (τ.isBundleMapAlong_along φ) isProperMap_id
    (map_continuous φ) (hκ.prodSpace hv.continuous fun _ _ => rfl) (hid.prodMap hv) D.isBundleMap
    (hJ.comp (Homeomorph.uniqueProd _ W).isOpenEmbedding) hE
    (hJ'.comp (Homeomorph.uniqueProd _ (Along φ W)).isOpenEmbedding) (fun _ => rfl) ?_ w).symm
      (τ.pullClass_along φ _)
  exact fun y hy => hy

end KTheory.CompactOperatorBundle
