import Canon.Lemmas.Manifold.HalfSpaceCurve
import Canon.Lemmas.Manifold.SupportedConj
import Canon.Lemmas.Skein.Relative.CollaredEnds
import Canon.Published2.HalfCollar.Smooth
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Smooth collars

The proofs ask of a collar `c : [0, ∞) × N → M` of a part of the boundary of a smooth manifold that
it is smooth, injective, open and immersed and meets the boundary at height zero,
`Skein.IsCollarMap`. In finite dimension these are the official smooth collars of manifolds `N`
without boundary.

## Main statements

* `Published2.Links.SmoothCollar.finrank_le_of_isOpenMap`: open smooth maps do not raise the
  dimension.
* `Published2.Links.SmoothCollar.isCollarMap_iff`: the comparison.
-/

open Set Function Filter Module Skein Manifold
open scoped Manifold ContDiff Topology

namespace Published2.Links.SmoothCollar

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {H G : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]

/-- An open continuously differentiable map does not raise the dimension. -/
theorem finrank_le_of_isOpenMap [IsManifold I 1 M] [IsManifold J 1 N] {c : N → M}
    (hc : ContMDiff J I 1 c) (ho : IsOpenMap c) (p : N) : finrank ℝ E ≤ finrank ℝ F := by
  by_contra! hlt
  obtain ⟨r, hr, hrs⟩ : ∃ r > 0, Metric.ball (extChartAt J p p) r ∩ range J ⊆
      (extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' (c ⁻¹' (extChartAt I (c p)).source) := by
    refine Metric.mem_nhdsWithin_iff.1 (inter_mem (extChartAt_target_mem_nhdsWithin p)
      (mem_nhdsWithin_of_mem_nhds ((continuousAt_extChartAt_symm p).preimage_mem_nhds ?_)))
    rw [extChartAt_to_inv]
    exact hc.continuous.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (c p))
  set K := Metric.ball (extChartAt J p p) r ∩ range J
  set f := extChartAt I (c p) ∘ c ∘ (extChartAt J p).symm
  have hf : ContDiffOn ℝ 1 f K := by
    refine contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (x := c p)).comp
      (hc.comp_contMDiffOn ((contMDiffOn_extChartAt_symm p).mono fun z hz => (hrs hz).1))
      fun z hz => ?_)
    rw [← extChartAt_source I]
    exact (hrs hz).2
  have hd := hf.dense_compl_image_of_dimH_lt_finrank ((convex_ball _ _).inter J.convex_range)
    subset_rfl (((dimH_mono (subset_univ _)).trans_eq (Real.dimH_univ_eq_finrank F)).trans_lt
      (Nat.cast_lt.2 hlt))
  have hn : f '' K ∈ 𝓝[range I] (extChartAt I (c p) (c p)) := by
    rw [← map_extChartAt_nhds, mem_map]
    refine mem_of_superset (ho.image_mem_nhds (inter_mem (extChartAt_source_mem_nhds (I := J) p)
      ((continuousAt_extChartAt (I := J) p).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)))) ?_
    rintro _ ⟨x, ⟨hx, hxr⟩, rfl⟩
    exact ⟨extChartAt J p x,
      ⟨hxr, extChartAt_target_subset_range p ((extChartAt J p).map_source hx)⟩,
      congrArg (extChartAt I (c p) ∘ c) ((extChartAt J p).left_inv hx)⟩
  obtain ⟨O, hO, hyO, hOf⟩ := mem_nhdsWithin.1 hn
  obtain ⟨z, ⟨hzO, hz⟩, hz'⟩ := hd.inter_open_nonempty _ (hO.inter isOpen_interior)
    (mem_closure_iff.1 (I.range_subset_closure_interior (extChartAt_target_subset_range (c p)
      (mem_extChartAt_target (c p)))) O hO hyO)
  exact hz' (hOf ⟨hzO, interior_subset hz⟩)

/-- **Smooth collars.** For manifolds of finite dimension, the collars of the proofs are the
official smooth collars `[0, ∞) × N → M` of the manifolds `N` without boundary. -/
theorem isCollarMap_iff [IsManifold I ∞ M] [IsManifold J ∞ N] {c : EuclideanHalfSpace 1 × N → M} :
    IsCollarMap I J c ↔ HalfCollar.IsSmoothCollar J I c ∧ BoundarylessManifold J N := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  have h0 (t : EuclideanHalfSpace 1) (y : N) :
      (t, y) ∈ ((𝓡∂ 1).prod J).boundary (EuclideanHalfSpace 1 × N) ↔
        halfLineCoord t = 0 ∨ y ∈ J.boundary N := by
    rw [ModelWithCorners.boundary_prod, halfLineCoord, ← mem_boundary_euclideanHalfSpace_iff]
    exact ⟨.rec (fun h => .inr h.2) fun h => .inl h.1,
      .rec (fun h => .inr ⟨h, trivial⟩) fun h => .inl ⟨trivial, h⟩⟩
  constructor
  · intro h
    have hd : ∀ q, Bijective (mfderiv ((𝓡∂ 1).prod J) I c q) := fun q => by
      let L : EuclideanSpace ℝ (Fin 1) × F →L[ℝ] E := mfderiv ((𝓡∂ 1).prod J) I c q
      have hL : Injective L := h.injective_mfderiv q
      exact ⟨hL, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
        ((LinearMap.finrank_le_finrank_of_injective hL).antisymm
          (finrank_le_of_isOpenMap (h.contMDiff.of_le (by simp)) h.isOpenMap q))).1 hL⟩
    have hl := Manifold.isLocalDiffeomorph_of_isOpenEmbedding h.contMDiff
      (.of_continuous_injective_isOpenMap h.contMDiff.continuous h.injective h.isOpenMap) hd
    refine ⟨⟨hl, h.injective⟩, ModelWithCorners.Boundaryless.of_boundary_eq_empty
      (eq_empty_of_forall_notMem fun y hy => ?_)⟩
    have h1 : (halfLineMk 1, y) ∈ c ⁻¹' I.boundary M := by
      rw [hl.preimage_boundary (by simp)]
      exact (h0 _ _).2 (.inr hy)
    have h2 := (h.mem_boundary_iff _).1 h1
    simp at h2
  · rintro ⟨h, hN⟩
    have hc := h.isLocalDiffeomorph.contMDiff
    refine ⟨hc, h.injective, h.isLocalDiffeomorph.isOpenMap, fun q => ?_, fun q => ?_⟩
    · exact ((h.isLocalDiffeomorph q).mfderivToContinuousLinearEquiv (by simp)).injective
    · rw [← mem_preimage, h.isLocalDiffeomorph.preimage_boundary (by simp)]
      refine (h0 _ _).trans (or_iff_left ?_)
      simp [ModelWithCorners.Boundaryless.boundary_eq_empty]

end Published2.Links.SmoothCollar
