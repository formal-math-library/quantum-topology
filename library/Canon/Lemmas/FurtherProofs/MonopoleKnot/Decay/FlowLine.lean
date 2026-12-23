/-
The rate of convergence of flow lines of monopoles.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Rest

/-!
# Exponential convergence of flow lines

Near a pair where the functional is Morse the velocity of a flow line decays exponentially.  So the
flow line tends to its limit at this rate, in all Sobolev norms of the pieces of length one of the
cylinder.

## Main result

* `FurtherProofs.MonopoleKnot.IsFlowLine.exists_pathNormNat_sub_le`: the rate of convergence.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [PreconnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {x y : MonopoleFloer.Field Y} {z : ℝ → MonopoleFloer.Field Y}
include hu hu0 hq

/-- **Flow lines between pairs where the functional is Morse converge exponentially**, with all
derivatives. -/
theorem IsFlowLine.exists_pathNormNat_sub_le (hx : IsMorseAt he u q x) (hy : IsMorseAt he u q y)
    (hz : IsFlowLine he u q x y z) :
    ∃ δ > 0, ∀ k, ∃ K : ℝ, ∀ t ≥ (0 : ℝ),
      pathNormNat e k (fun s => z (t + s) - y) ≤ K * Real.exp (-δ * t) ∧
      pathNormNat e k (fun s => z (s - t - 1) - x) ≤ K * Real.exp (-δ * t) := by
  obtain ⟨δ, hδ, h1⟩ := hy.exists_pathNormNat_sub_le_of_tendsToField hu hu0 hq (σ := 1)
    (T := 0) (one_mul 1) hz.smooth (by simpa only [one_mul] using
      ⟨hz.smooth, fun t _ => hz.flow t⟩) hz.tendsto_atTop
  have hr : IsSmoothFamily fun t => z (-t) := isSmoothFamily_comp hz.smooth contDiff_neg
  obtain ⟨δ', hδ', h2⟩ := hx.exists_pathNormNat_sub_le_of_tendsToField hu hu0 hq (σ := -1)
    (T := 0) (by norm_num) hr (by simpa only [neg_one_mul, neg_neg] using
      ⟨hz.smooth, fun t _ => hz.flow t⟩)
    ⟨fun l ε hε => tendsto_neg_atTop_atBot.eventually (hz.tendsto_atBot.1 l ε hε),
      fun l ε hε => tendsto_neg_atTop_atBot.eventually (hz.tendsto_atBot.2 l ε hε)⟩
  refine ⟨min δ δ', lt_min hδ hδ', fun k => ?_⟩
  obtain ⟨C, hC⟩ := h1 k 0
  obtain ⟨C', hC'⟩ := h2 k 0
  refine ⟨|C| + |C'|, fun t ht => ⟨(hC t ht).trans ?_, ?_⟩⟩
  · have h3 : -δ * t ≤ -min δ δ' * t := by nlinarith [min_le_left δ δ']
    gcongr
    exact (le_abs_self C).trans (le_add_of_nonneg_right (abs_nonneg C'))
  · have h3 : -δ' * t ≤ -min δ δ' * t := by nlinarith [min_le_right δ δ']
    have h4 : IsSmoothFamily fun s => z (-(t + s)) :=
      isSmoothFamily_comp hr (contDiff_const.add contDiff_id)
    have h5 := pathNormNat_reverse he k (z := fun s => z (-(t + s)) - x)
      ⟨h4.1.sub (isSmoothFamily_const hx.smooth).1, h4.2.sub (isSmoothFamily_const hx.smooth).2⟩
    have h6 (s : ℝ) : -(t + (1 - s)) = s - t - 1 := by ring
    simp only [h6] at h5
    rw [h5]
    refine (hC' t ht).trans ?_
    gcongr
    exact (le_abs_self C').trans (le_add_of_nonneg_left (abs_nonneg C))

end FurtherProofs.MonopoleKnot
