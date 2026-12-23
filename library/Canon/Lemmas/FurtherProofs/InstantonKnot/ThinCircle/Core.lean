/-
The part of a flat tube near the axis.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubeVolume

/-!
# The part of a flat tube near the axis

`FurtherProofs.InstantonKnot.FlatTube.core` is compact, and a point with given coordinates is in
it if and only if its distance from the axis is at most the radius.
-/

open scoped Manifold ContDiff
open Set Metric

namespace FurtherProofs.InstantonKnot.FlatTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {ℓ c σ ρ r : ℝ} (U : FlatTube T ℓ c σ ρ)

theorem core_mono : Monotone U.core := fun _ _ h => image_mono fun _ hv => le_trans hv h

theorem map_mem_core_iff (hσ : σ < 0) (hr : r < ρ) {v : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ tubeDomain σ ρ) : U.map v ∈ U.core r ↔ ‖v.2‖ ≤ r := by
  refine ⟨?_, fun h => mem_image_of_mem _ h⟩
  rintro ⟨w, hw, h⟩
  have h1 := (U.map_eq_iff ⟨hσ.trans_le (norm_nonneg _), hw.trans_lt hr⟩ hv).1 h
  rw [← h1.1]
  exact hw

theorem isCompact_core (hℓ : 0 < ℓ) (hσ : σ < 0) (hr : r < ρ) : IsCompact (U.core r) := by
  have hS (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∈ closedBall 0 r) : σ < ‖y‖ ∧ ‖y‖ < ρ :=
    ⟨hσ.trans_le (norm_nonneg _), (mem_closedBall_zero_iff.1 hy).trans_lt hr⟩
  have h : U.core r = U.map '' (Icc 0 ℓ ×ˢ closedBall 0 r) := by
    have h1 : U.core r = U.map '' {v | v.2 ∈ closedBall 0 r} := by simp [core]
    rw [h1]
    exact subset_antisymm
      ((U.image_slices hℓ hS).subset.trans (image_mono (prod_mono_left Ico_subset_Icc_self)))
      (image_mono fun v hv => hv.2)
  rw [h]
  exact (isCompact_Icc.prod (isCompact_closedBall 0 r)).image_of_continuousOn
    (U.contMDiffOn_map.continuousOn.mono fun v hv => hS _ hv.2)

end FurtherProofs.InstantonKnot.FlatTube
