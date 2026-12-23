/-
Links of the dented thickened surface and links of the region without the handle.
-/
import Canon.Lemmas.FurtherNotions.TransverseEnds.DentPush
import Canon.Lemmas.FurtherNotions.TransverseEnds.Inclusion
import Canon.Lemmas.Skein.Relative.CocorePush.Equiv
import Canon.Lemmas.Skein.Relative.OffCocores

/-!
# Links of the dented thickened surface

Let `D` be a smooth embedding of the plane in a surface `F`.  The dented thickened surface
`Skein.Dent.dented D` is the region `Skein.Dent.outer D` with a 2-handle attached.  For framed
points on the side of the dent the two regions agree near the framed points, and every link of the
larger one can be moved off the handle.

## Main results

* `FurtherNotions.TransverseEnds.isEnlargement_dented`: the two regions agree near the framed points.
* `FurtherNotions.TransverseEnds.exists_isRelLink_outer`: links are moved off the handle.
-/

open Set Skein Skein.Dent
open scoped Manifold ContDiff

namespace FurtherNotions.TransverseEnds

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] [T2Space F]
  [IsManifold J ∞ F] {D : EuclideanSpace ℝ (Fin 2) → F} {k : ℕ} {ξ : Fin k → ℝ → F × unitInterval}

/-- **The dented surface agrees with the outer region near the framed points.** -/
theorem isEnlargement_dented (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    (hξ : IsFramedPoints (J.prod (𝓡∂ 1)) (outer D) ξ)
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      (ξ i t).1 ∈ D '' Metric.sphere 0 1 ∧ ((ξ i t).2 : ℝ) < 5 / 8) :
    IsEnlargement (J.prod (𝓡∂ 1)) (outer D) (dented D) ξ where
  subset := subset_union_left
  isFramedPoints := by
    have hDo := isOpenEmbedding_of_isSmoothEmbedding_plane hJ hD
    exact isFramedPoints_dent hDo.continuous hDo.injective hξ hc
  exists_isOpen := by
    refine ⟨{x | (x.2 : ℝ) < 3 / 4},
      isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const,
      fun i t ht => (hc i t ht).2.trans (by norm_num), ?_⟩
    ext x
    refine and_congr_left fun hx => ?_
    rw [← mem_dented_diff_iff (D := D) (C := ∅) (by simp) hx, sdiff_empty]

/-- **Links of the dented surface are moved off the handle.**  Every link of directed bands in the
dented thickened surface is joined by isotopies to a link in the region without the handle. -/
theorem exists_isRelLink_outer (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    (hξ : IsFramedPoints (J.prod (𝓡∂ 1)) (outer D) ξ)
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      (ξ i t).1 ∈ D '' Metric.sphere 0 1 ∧ ((ξ i t).2 : ℝ) < 5 / 8) {Z : Set (F × unitInterval)}
    (hZ : Directed.IsRelLink (J.prod (𝓡∂ 1)) (dented D) ξ Z) :
    ∃ X, Directed.IsRelLink (J.prod (𝓡∂ 1)) (outer D) ξ X ∧
      Relation.ReflTransGen (Directed.RelBandIsotopic (J.prod (𝓡∂ 1)) (dented D) ξ) Z X := by
  have hDo := isOpenEmbedding_of_isSmoothEmbedding_plane hJ hD
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Metric.mem_ball_self one_pos
  have hw : ‖(0 : EuclideanSpace ℝ (Fin 2))‖ < 1 := mem_ball_zero_iff.1 h0
  have hξh : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ((ξ i t).2 : ℝ) ≤ 5 / 8 := fun i t ht => (hc i t ht).2.le
  obtain ⟨K, hiso, hK⟩ := exists_relBandIsotopic_dent_disjoint_cocore hJ hD h0
    (fun i t ht => (hc i t ht).2.trans (by norm_num)) hZ
  obtain ⟨τ, hτ, hd⟩ := exists_disjoint_tube hDo.continuous hK.isCompact_of_isRelLink
    hK.subset_of_isRelLink
  have hpush := CocorePush.relBandIsotopic_image_pushMap_of_mapsTo hJ hD hw hτ hξh
    (isFramedPoints_dent_diff_cocore hDo.continuous hDo.injective 0 hξ hc).2.2.2
    (fun τ' hτ' x hx => CocorePush.pushMap_mem_diff_cocore hDo.injective hw hτ' hx) hK
  refine ⟨CocorePush.pushMap D 0 τ '' K, hK.regionPush
    (CocorePush.isRegionPush_pushMap_of_disjoint_tube hJ hD hw hτ hξh sdiff_subset hd) hξ.2.2.2,
    (Relation.ReflTransGen.single hiso).tail (hpush.of_subset sdiff_subset
      (isFramedPoints_dent hDo.continuous hDo.injective hξ hc))⟩

end FurtherNotions.TransverseEnds
