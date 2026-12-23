/-
Uniform bounds for the derivatives of tame perturbations along precompact sets of paths.
-/
import Canon.Lemmas.Analysis.EllipticFredholm.DenseEstimate
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Slicewise

/-!
# Uniform bounds for tame perturbations

On a set of paths of pairs which is precompact in the `L²_k` norm on `[0, 1] × Y`, the derivatives
of a tame perturbation are bounded and uniformly continuous.

## Main results

* `FurtherProofs.MonopoleKnot.exists_bounds_onPaths`: the bounds.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory MonopoleFloer Filter
open EllipticFredholm (toCompletion norm_toCompletion denseRange_toCompletion)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
  [CompactSpace Y] {k : ℕ}

/-- **On precompact sets of paths** the derivatives of a tame perturbation are bounded and uniformly
continuous. -/
theorem exists_bounds_onPaths (hq : IsTame he u q) (hk : 2 ≤ k) (m : ℕ) {S : Set (smoothPaths Y)}
    (hS : TotallyBounded (toCompletion (pathSeminorm he k) '' S)) :
    (∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ S, ∀ h : Fin m → smoothPaths Y,
      pathNormNat e k (hq.isSmoothMap.onPaths h z).1 ≤ K * ∏ i, pathNormNat e k (h i).1) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ z ∈ S, ∀ w ∈ S, pathNormNat e k (z - w).1 < δ →
      ∀ h : Fin m → smoothPaths Y, pathNormNat e k (hq.isSmoothMap.onPaths h z -
        hq.isSmoothMap.onPaths h w).1 ≤ ε * ∏ i, pathNormNat e k (h i).1 := by
  have hn : ∀ z, ‖toCompletion (pathSeminorm he k) z‖ = pathNormNat e k z.1 :=
    norm_toCompletion (pathSeminorm he k)
  obtain ⟨G, hG, hd⟩ := exists_contDiff_slicewise hq hk (denseRange_toCompletion _) hn
    (κ := toCompletion (pathSeminorm he k)) (C := 1) fun z => (hn z).trans_le (one_mul _).ge
  have hc : Continuous (iteratedFDeriv ℝ m G) := hG.continuous_iteratedFDeriv (mod_cast le_top)
  have hK := hS.closure.isCompact_of_isClosed isClosed_closure
  have hm := fun z (hz : z ∈ S) =>
    subset_closure (mem_image_of_mem (toCompletion (pathSeminorm he k)) hz)
  constructor
  · obtain ⟨K, hK'⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max K 0, le_max_right _ _, fun z hz h => ?_⟩
    simp only [← hn, ← hd]
    exact (iteratedFDeriv ℝ m G _).le_of_opNorm_le ((hK' _ (hm z hz)).trans (le_max_left _ _)) _
  · intro ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
      (hK.uniformContinuousOn_of_continuous hc.continuousOn) ε hε
    refine ⟨δ, hδ, fun z hz w hw hzw g => ?_⟩
    have h1 := h _ (hm z hz) _ (hm w hw) (by rwa [dist_eq_norm, ← map_sub, hn])
    simp only [← hn, map_sub, ← hd]
    rw [dist_eq_norm] at h1
    exact (iteratedFDeriv ℝ m G _ - iteratedFDeriv ℝ m G _).le_of_opNorm_le h1.le _

end FurtherProofs.MonopoleKnot
