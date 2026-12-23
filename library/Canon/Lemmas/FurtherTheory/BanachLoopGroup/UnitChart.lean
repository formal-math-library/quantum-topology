/-
Charts of the loop group at the unit.
-/
import Canon.Lemmas.FurtherTheory.BanachLoopGroup.Pointwise
import Canon.Lemmas.Geometry.Manifold.LoopGroup.IntrinsicDerivative

/-!
# Charts of the loop group at the unit

A chart of a compact Lie group at the unit gives one of its loop group: near the unit the loops are
`q ∘ ξ`, for the inverse `q` of the chart and functions `ξ` near `0` with values in the model space.

## Main results

* `FurtherTheory.LoopGroup.isOpen_setOf_forall_mem`: the loops in an open set are an open set.
* `FurtherTheory.LoopGroup.exists_unitChart`: the chart.
-/

open SobolevCircle LieGroup Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LoopGroup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]

/-- The functions of class `H^s` with values in an open set are an open set. -/
theorem isOpen_setOf_forall_vals_mem {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {W : Set V} (hW : IsOpen W) :
    IsOpen {ξ : Vec V s | ∀ x : AddCircle (1 : ℝ), Vec.vals hs.out ξ x ∈ W} := by
  refine (congrArg IsOpen (Set.ext fun ξ => ?_)).mp ((ContinuousMap.isOpen_setOfPred_mapsTo
    isCompact_univ hW).preimage (Vec.vals (V := V) (T := (1 : ℝ)) hs.out).continuous)
  simp [MapsTo]

/-- The loops in an open subset of the group are an open set. -/
theorem isOpen_setOf_forall_mem {N : Set G} (hN : IsOpen N) :
    IsOpen {γ : SobolevLoop E G s | ∀ x, γ x ∈ N} := by
  obtain ⟨c⟩ := nonempty_ambientCoordinates 𝓘(ℝ, E) G
  obtain ⟨W, hW, rfl⟩ := c.isClosedEmbedding_e.isEmbedding.isInducing.isOpen_iff.1 hN
  refine (congrArg IsOpen (Set.ext fun γ => ?_)).mp ((isOpen_setOf_forall_vals_mem hW).preimage
    (SobolevLoop.contMDiff_comp (s := s) c.contMDiff_e).continuous)
  simp

/-- **A chart at the unit**: near the unit the loops are the images of functions near `0`. -/
theorem exists_unitChart :
    ∃ (p : G → E) (hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ p) (q : E → G)
      (D : LoopAlgebra E s → SobolevLoop E G s),
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q ∧
      ContMDiff 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, LoopAlgebra E s) ∞ D ∧
      (∀ ξ x, D ξ x = q (Vec.vals hs.out ξ x)) ∧ D 0 = 1 ∧
      (∀ᶠ γ in 𝓝 (1 : SobolevLoop E G s), D (γ.comp p hp) = γ) ∧
      ∀ᶠ ξ in 𝓝 (0 : LoopAlgebra E s), (D ξ).comp p hp = ξ := by
  obtain ⟨p, q, N, B, hp, hq, hN, h1N, hB, h0B, hp1, hNB, hBN⟩ := exists_globalChart 𝓘(ℝ, E) G
  obtain ⟨D, hDs, hD⟩ := exists_pointwise (s := s) hq
  refine ⟨p, hp, q, D, hq, hDs, hD, SobolevLoop.ext fun x => ?_, ?_, ?_⟩
  · rw [hD, map_zero, ContinuousMap.zero_apply, ← hp1, (hNB 1 h1N).2, SobolevLoop.one_apply]
  · filter_upwards [(isOpen_setOf_forall_mem (s := s) hN).mem_nhds fun x => h1N] with γ hγ
    exact SobolevLoop.ext fun x => by rw [hD, SobolevLoop.vals_comp, (hNB _ (hγ x)).2]
  · filter_upwards [(isOpen_setOf_forall_vals_mem (s := s) hB).mem_nhds fun x => by
      rw [map_zero]; exact h0B] with ξ hξ
    exact Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => by
      rw [SobolevLoop.vals_comp, hD, (hBN _ (hξ x)).2]

end FurtherTheory.LoopGroup
