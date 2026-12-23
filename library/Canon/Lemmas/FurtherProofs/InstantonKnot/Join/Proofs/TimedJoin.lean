/-
The join of a cylinder is this cylinder far out.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Timed
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.TimeZero

/-!
# The time of a join

## Main result

* `FurtherProofs.InstantonKnot.Join.IsCylinderJoin.isTimed`: far out the join is the cylinder.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.Join

variable {S Y Y' Z : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  [TopologicalSpace Z] [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) Z]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Z]
  {oS : Manifold.Orientation (𝓡 2) S} {o : Manifold.Orientation (𝓡 3) Y}
  {o' : Manifold.Orientation (𝓡 3) Y'} {oZ : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) Z}
  {u : (S ⊕ S) × ℝ → Y} {v : (S ⊕ S) × ℝ → Y'} {Ψ : Y ≃ Y'}
  {i : OpenPartialHomeomorph (ℝ × Y) Z} {r : OpenPartialHomeomorph (S × ℂ) Z} {t : Z → ℝ}

/-- Far out the join is the cylinder. -/
theorem IsCylinderJoin.isTimed (h : IsCylinderJoin o oZ u i r t) (hΨ : IsCrossing oS o o' u v Ψ)
    {b : ℝ} (hb : 1 ≤ b) : IsTimed o oZ i t b where
  mem_source p hp := by
    rw [h.source_left]
    exact fun hs => ((mem_slits_collarTube_iff.1 hs).1.trans_lt (hb.trans_lt hp)).false
  mem_target z hz := by
    by_contra hz'
    obtain ⟨⟨s, w⟩, hw, rfl⟩ := h.compl_target.subset hz'
    have hw : ‖w‖ = 1 := hw
    have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (hw.trans_ne one_ne_zero)
    rw [h.time_right hΨ.isReglued.isOpenEmbedding_source.injective s hw0] at hz
    exact ((((fold_mem_slit_iff hw0).2 hw).2).trans_lt (hb.trans_lt hz)).false
  contMDiffOn := h.contMDiffOn_left
  contMDiffOn_symm := h.contMDiffOn_symm_left
  preservesAt := h.preservesAt_left
  continuous_time := h.continuous_time
  time_apply := h.time_left
  isCompact_time := h.isCompact_time
  exists_mem_connectedComponent := h.exists_mem_connectedComponent

end FurtherProofs.InstantonKnot.Join
