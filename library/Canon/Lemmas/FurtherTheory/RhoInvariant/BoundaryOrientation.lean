/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Rho.Bounding.Cycle
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.Manifold.OrientationAlong
import Canon.Lemmas.TopManifold.GlueCobordism

/-!
# The orientation of a bounding three-manifold

A relative fundamental cycle of a compact four-manifold orients the three-manifold that it bounds.

## Main results

* `FurtherTheory.Rho.exists_boundary_eq_isFundamentalCycle`: the boundary is a fundamental cycle.
-/

open AlgebraicTopology Set Topology TopManifold TopManifold.IsRhoInvariant FarTopology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.Rho

/-- **The orientation of the boundary.**  If an orientable connected three-manifold bounds a
compact connected four-manifold, one of its orientations has a fundamental cycle that is the
boundary of a given relative fundamental cycle, up to a boundary in the boundary. -/
theorem exists_boundary_eq_isFundamentalCycle {M : Type} [TopologicalSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) {W : Type} [TopologicalSpace W] [CompactSpace W]
    [ConnectedSpace W] (hW : IsTopologicalManifold 4 W) {i : C(M, W)} (hi : IsEmbedding i)
    (hrange : range i = boundary 4 W) {z : singularChain W 4} (hz : IsRelativeFundamentalCycle z) :
    ∃ (o' : Manifold.Orientation (𝓡 3) M) (zM : singularChain M 3) (b : singularChain W 4),
      Manifold.IsFundamentalCycle o' zM ∧ b ∈ singularChainsIn W (boundary 4 W) 4 ∧
      singularChainBoundary W 4 z =
        singularChainPush 3 i zM + singularChainBoundary W 4 b := by
  have := hW.t2Space
  have := hW.1
  have := compactSpace_of_range_eq_boundary (n := 3) hW hi hrange
  have : T2Space M := hi.t2Space
  obtain ⟨zM, hzM⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace o
    (finrank_euclideanSpace_fin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3)
  obtain ⟨u, b, hu, hb, hd⟩ := Rho.exists_isUnit_boundary_eq hW hi hrange hzM hz
  rcases Int.isUnit_iff.1 hu with rfl | rfl
  · exact ⟨o, zM, b, hzM, hb, by rw [hd, one_zsmul]⟩
  · refine ⟨-o, -zM, b, ⟨hzM.1, ?_, fun p hp => ?_⟩, hb, by rw [hd, neg_one_zsmul, map_neg]⟩
    · rw [map_neg]
      exact Submodule.neg_mem _ hzM.2.1
    · exact Manifold.IsLocalCycleAt.neg_of_toFun_eq_neg (o := o) rfl (hzM.2.2 p hp)

end FurtherTheory.Rho
