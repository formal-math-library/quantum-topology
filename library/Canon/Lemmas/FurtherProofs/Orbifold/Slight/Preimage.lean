/-
Curves in the manifold under a bifold are small in the orbifold.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Bifold
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Connected

/-!
# Small sets over a bifold

## Main result

* `FurtherProofs.Orbifold.Official.isSlight_preimage`: with the singular set, a closed set of
  codimension two in the manifold is one in the orbifold.
-/

open Set Module Filter
open scoped Manifold ContDiff Topology
open InstantonWeb

namespace FurtherProofs.Orbifold.Official

open OrbifoldSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [LindelofSpace M] [T2Space M] {K w : Set M}

/-- A regular point over a slight set: near it the points over the set are the image of a set of
codimension two. -/
private theorem exists_image_of_mem_regular (A : BifoldAtlas 3 (𝓡 3) M K) (hw : IsSlight (𝓡 3) w)
    {z : Over A} (hz : z ∈ (regular : Set (Over A))) :
    ∃ W ∈ 𝓝 z, ∃ (O D : Set (Coord 3)) (g : Coord 3 → Over A), IsOpen O ∧ D ⊆ O ∧
      ContMDiffOn 𝓘(ℝ, Coord 3) (𝓡 3) 1 g O ∧ W ∩ {y | (proj y : Bifold A) ∈ w} ⊆ g '' D ∧
        dimH D + 2 ≤ finrank ℝ (Coord 3) := by
  have h1 : ∀ᶠ x in 𝓝 z.coord, x ∈ A.domain z.index ∧ Over.mk z.index x ∈ regular :=
    inter_mem ((A.isOpen_domain _).mem_nhds z.coord_mem)
      (mem_map.1 ((congrArg (regular ∈ ·) z.nhds_eq).mp (isOpen_regular.mem_nhds hz)))
  obtain ⟨Φ, hxΦ, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞)
    (I := 𝓘(ℝ, Coord 3)) (J := 𝓡 3) (by simp) (f := A.chart z.index) (x := z.coord)
    BoundarylessManifold.isInteriorPoint (h1.mono fun x hx =>
      A.contMDiffAt_chart _ _ hx.1 (by
        have h2 := mem_regular_iff.1 hx.2
        rwa [Over.index_mk, Over.coord_mk hx.1] at h2))
    (A.bijective_mfderiv _ _ z.coord_mem (mem_regular_iff.1 hz))
  set i := z.index
  set p := A.chart i z.coord
  let O : Set (Coord 3) := (extChartAt (𝓡 3) p).target ∩
    (extChartAt (𝓡 3) p).symm ⁻¹' (Φ.target ∩ Φ.symm ⁻¹' A.domain i)
  have hO : IsOpen O := (continuousOn_extChartAt_symm p).isOpen_inter_preimage
    (isOpen_extChartAt_target p) (Φ.symm.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage
      Φ.open_target (A.isOpen_domain i))
  let V : Set (Coord 3) := Φ.source ∩ A.chart i ⁻¹' (extChartAt (𝓡 3) p).source
  refine ⟨{u : Over A | u.index = i ∧ u.coord ∈ V}, ?_, O,
    O ∩ extChartAt (𝓡 3) p '' ((extChartAt (𝓡 3) p).source ∩ w),
    fun y => Over.mk i (Φ.symm ((extChartAt (𝓡 3) p).symm y)), hO, inter_subset_left, ?_, ?_,
    (add_le_add_left (dimH_mono inter_subset_right) 2).trans (hw.dimH_add_two_le p)⟩
  · rw [z.nhds_eq]
    refine mem_map.2 ?_
    filter_upwards [(A.isOpen_domain i).mem_nhds z.coord_mem, Φ.open_source.mem_nhds hxΦ,
      ((A.continuousOn_chart i).continuousAt ((A.isOpen_domain i).mem_nhds z.coord_mem)
        ).preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓡 3) p)] with x hx hxΦ hxp
    refine ⟨Over.index_mk i x, ?_⟩
    rw [Over.coord_mk hx]
    exact ⟨hxΦ, hxp⟩
  · have h2 : ContMDiffOn 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 3) ∞ (Φ.symm ∘ (extChartAt (𝓡 3) p).symm) O :=
      Φ.symm.contMDiffOn_toFun.comp ((contMDiffOn_extChartAt_symm p).mono inter_subset_left)
        fun y hy => hy.2.1
    exact ((Over.contMDiffOn_mk i).comp h2 fun y hy => hy.2.2).of_le (by simp)
  · rintro u ⟨⟨hui, huΦ, hup⟩, huw⟩
    have h2 : A.chart i u.coord = (proj u : Bifold A) := by rw [← chart_coord, hui]
    have h3 : (extChartAt (𝓡 3) p).symm (extChartAt (𝓡 3) p (A.chart i u.coord)) =
      A.chart i u.coord := (extChartAt (𝓡 3) p).left_inv hup
    have h4 : Φ.symm (A.chart i u.coord) = u.coord := by
      rw [hΦ huΦ]
      exact Φ.left_inv' huΦ
    have h5 : u.coord ∈ A.domain i := hui ▸ u.coord_mem
    refine ⟨extChartAt (𝓡 3) p (A.chart i u.coord), ⟨⟨(extChartAt (𝓡 3) p).map_source hup, ?_⟩,
      ⟨_, ⟨hup, ?_⟩, rfl⟩⟩, ?_⟩
    · rw [mem_preimage, h3]
      exact ⟨hΦ huΦ ▸ Φ.map_source' huΦ, by rwa [mem_preimage, h4]⟩
    · rw [h2]
      exact huw
    · refine (congrArg (Over.mk i) ((congrArg Φ.symm h3).trans h4)).trans ?_
      rw [← hui, Over.mk_coord]

/-- **The singular set and a closed set of codimension two** in the manifold. -/
theorem isSlight_preimage (A : BifoldAtlas 3 (𝓡 3) M K) (hw : IsSlight (𝓡 3) w) :
    IsSlight (𝓡 3) {y : Over A | (proj y : Bifold A) ∈ K ∪ w} := by
  have hr := isSlight_compl_regular A
  have h0 : {y : Over A | (proj y : Bifold A) ∈ K ∪ w} =
      regularᶜ ∪ {y : Over A | (proj y : Bifold A) ∈ w} := by
    ext y
    refine or_congr_left ?_
    rw [mem_compl_iff, mem_regular_iff, ← chart_coord]
    exact A.chart_mem_iff _ _ y.coord_mem
  refine ⟨?_, fun y => ?_⟩
  · rw [h0]
    exact hr.isClosed.union ((show IsClosed (X := Bifold A) w from
      hw.isClosed).preimage (continuous_proj : Continuous (proj : Over A → Bifold A)))
  · have h1 : extChartAt (𝓡 3) y '' ((extChartAt (𝓡 3) y).source ∩
        {y : Over A | (proj y : Bifold A) ∈ K ∪ w}) ⊆
          extChartAt (𝓡 3) y '' ((extChartAt (𝓡 3) y).source ∩ regularᶜ) ∪
            extChartAt (𝓡 3) y '' ((extChartAt (𝓡 3) y).source ∩
              {y : Over A | y ∈ regular ∧ (proj y : Bifold A) ∈ w}) := by
      rw [← image_union, ← inter_union_distrib_left, h0]
      refine image_mono (inter_subset_inter_right _ ?_)
      rintro y (hy | hy)
      · exact .inl hy
      · exact (em (y ∈ (regular : Set (Over A)))).elim (fun h => .inr ⟨h, hy⟩) .inl
    refine (add_le_add_left (dimH_mono h1) 2).trans ?_
    rw [dimH_union, ← max_add_add_right]
    refine max_le (hr.dimH_add_two_le y) (dimH_image_add_two_le (by simp) (fun z hz => ?_) y)
    obtain ⟨W, hW, O, D, g, hO, hD, hg, hWD, hd⟩ := exists_image_of_mem_regular A hw hz.1
    exact ⟨W, hW, O, D, g, hO, hD, hg, fun u hu => hWD ⟨hu.1, hu.2.2⟩, hd⟩

end FurtherProofs.Orbifold.Official
