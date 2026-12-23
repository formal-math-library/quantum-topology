/-
The class of a simple closed curve of an annular neighbourhood in the skein algebra.
-/
import Canon.Lemmas.FurtherNotions.Bracelet.Ring
import Canon.Lemmas.Jordan.NestedIsotopy
import Canon.Lemmas.MarkedSurface.DiskTangle.Crosscut
import Canon.Lemmas.MarkedSurface.StateSum.Ring
import Canon.Lemmas.Surface.RelativeGeneralPosition

/-!
# Simple closed curves in an annulus

Let `L` be a loop of the marked surface `(S, M)` with an annular neighbourhood, seen as the ring
`1 < ‖z‖ < 3` of the plane.  A Jordan curve `J` of the ring is a curve diagram of the surface.
If the origin lies inside `J`, then `J` is ambient isotopic to `L`; otherwise `J` bounds a disc
without marked points.  So the class of `J` in the skein algebra is the class of `L` or `-2`.

* `FurtherNotions.Bracelet.planarAt_ringMap_image`: the shape of a set in the ring and the shape of
  its image in the surface agree.
* `FurtherNotions.Bracelet.ambientIsotopic_ringMap`: an isotopy of the ring with compact support is
  an isotopy of the surface.
* `FurtherNotions.Bracelet.isCurveDiagram_ringMap_image`: a Jordan curve of the ring is a curve
  diagram.
* `FurtherNotions.Bracelet.mk_ringMap_image_of_zero_mem_inside`: the class of a Jordan curve around
  the origin.
* `FurtherNotions.Bracelet.mk_ringMap_image_of_zero_notMem_inside`: the class of the other ones.
-/

open Set Topology Metric MarkedSurface

namespace FurtherNotions.Bracelet

variable {S : Type*} [TopologicalSpace S] {M L : Set S} {c : Circle × ℝ → S} {J : Set ℂ}

/-! ### From the ring to the surface -/

/-- The map of the ring into the surface is injective on the ring. -/
theorem injOn_ringMap (hc : IsAnnularNeighbourhood M L c) : InjOn (ringMap c) ring := by
  obtain ⟨e, -, het, hes⟩ := exists_ringChart hc
  intro z hz w hw h
  rw [← hes z hz, ← hes w hw] at h
  exact e.symm.injOn (by rwa [← het] at hz) (by rwa [← het] at hw) h

/-- The map of the ring into the surface is continuous on the ring. -/
theorem continuousOn_ringMap (hc : IsAnnularNeighbourhood M L c) :
    ContinuousOn (ringMap c) ring := by
  obtain ⟨e, -, het, hes⟩ := exists_ringChart hc
  have h := e.continuousOn_symm
  rw [het] at h
  exact h.congr fun z hz => (hes z hz).symm

/-- The image of the ring contains no marked point. -/
theorem ringMap_notMem (hc : IsAnnularNeighbourhood M L c) {z : ℂ} (hz : z ∈ ring) :
    ringMap c z ∉ M := fun h => by
  have h1 : ringMap c z ∈ c '' univ ×ˢ Ioo (-1 : ℝ) 1 := by
    rw [← ringMap_image_ring]
    exact mem_image_of_mem _ hz
  exact disjoint_left.1 hc.2.2.1 (image_mono (prod_mono le_rfl Ioo_subset_Icc_self) h1) h

/-- If a subset `K` of the ring has the shape `A` near the point `z`, then its image in the
surface has the shape `A` near the image of `z`. -/
theorem planarAt_ringMap_image (hc : IsAnnularNeighbourhood M L c) {K A : Set ℂ} (hK : K ⊆ ring)
    {z : ℂ} (hz : z ∈ ring) (h : PlanarAt K z A) : PlanarAt (ringMap c '' K) (ringMap c z) A := by
  obtain ⟨e, hsrc, het, hes⟩ := exists_ringChart hc
  obtain ⟨f, hzf, hf0, hfK⟩ := h
  have hleft : ∀ w ∈ ring, e (ringMap c w) = w := fun w hw => by
    rw [← hes w hw]
    exact e.right_inv (het ▸ hw)
  have hmem : ∀ w ∈ ring, ringMap c w ∈ e.source := fun w hw => by
    rw [← hes w hw]
    exact e.map_target (het ▸ hw)
  refine ⟨e.trans f, ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hmem z hz, by rw [mem_preimage, hleft z hz]; exact hzf⟩
  · rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hleft z hz, hf0]
  · ext a
    constructor
    · rintro ⟨_, ⟨⟨w, hw, rfl⟩, hws⟩, rfl⟩
      have hwf : w ∈ f.source := by
        rw [OpenPartialHomeomorph.trans_source] at hws
        have h1 := hws.2
        rwa [mem_preimage, hleft w (hK hw)] at h1
      rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hleft w (hK hw)]
      have h2 : f w ∈ A ∩ f.target := hfK ▸ mem_image_of_mem f ⟨hw, hwf⟩
      refine ⟨h2.1, ?_⟩
      rw [OpenPartialHomeomorph.trans_target]
      exact ⟨h2.2, by rw [mem_preimage, f.left_inv hwf, het]; exact hK hw⟩
    · rintro ⟨haA, hat⟩
      rw [OpenPartialHomeomorph.trans_target] at hat
      obtain ⟨w, ⟨hw, hwf⟩, rfl⟩ : a ∈ f '' (K ∩ f.source) := hfK ▸ ⟨haA, hat.1⟩
      refine ⟨ringMap c w, ⟨mem_image_of_mem _ hw, ?_⟩, ?_⟩
      · rw [OpenPartialHomeomorph.trans_source]
        exact ⟨hmem w (hK hw), by rw [mem_preimage, hleft w (hK hw)]; exact hwf⟩
      · rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hleft w (hK hw)]

/-- Two subsets of the ring that are exchanged by an isotopy of the plane, which moves only the
points of a compact subset of the ring, have ambient isotopic images in the surface. -/
theorem ambientIsotopic_ringMap [T2Space S] (hc : IsAnnularNeighbourhood M L c) {K K' : Set ℂ}
    (hK : K ⊆ ring) (h : Jordan.IsotopicIn ring K K') :
    AmbientIsotopic M (ringMap c '' K) (ringMap c '' K') := by
  obtain ⟨e, hsrc, het, hes⟩ := exists_ringChart hc
  obtain ⟨G, hG, hG0, hG1, C, hC, hCr, hfix⟩ := h
  have hleft : ∀ w ∈ ring, e (ringMap c w) = w := fun w hw => by
    rw [← hes w hw]
    exact e.right_inv (het ▸ hw)
  have hmem : ∀ w ∈ ring, ringMap c w ∈ e.source := fun w hw => by
    rw [← hes w hw]
    exact e.map_target (het ▸ hw)
  have hK' : K' ⊆ ring := by
    rw [← hG1]
    rintro _ ⟨w, hw, rfl⟩
    by_contra hcon
    have h1 : G 1 (G 1 w) = G 1 w := hfix 1 _ fun h => hcon (hCr h)
    rw [(G 1).injective h1] at hcon
    exact hcon (hK hw)
  have himg : ∀ X ⊆ ring, e '' (ringMap c '' X ∩ e.source) = X := fun X hX => by
    ext w
    constructor
    · rintro ⟨_, ⟨⟨w, hw, rfl⟩, -⟩, rfl⟩
      rwa [hleft w (hX hw)]
    · exact fun hw => ⟨_, ⟨mem_image_of_mem _ hw, hmem w (hX hw)⟩, hleft w (hX hw)⟩
  have hout : ∀ X ⊆ ring, ringMap c '' X \ e.source = ∅ := fun X hX => by
    rw [sdiff_eq_empty]
    rintro _ ⟨w, hw, rfl⟩
    exact hmem w (hX hw)
  refine ambientIsotopic_of_chart e hC (het ▸ hCr) (fun t => G t) (fun t => (G t).symm) hG
    (fun t => (G t).symm.continuous) (fun t z => (G t).symm_apply_apply z)
    (fun t z => (G t).apply_symm_apply z) hfix (fun z => by rw [hG0]; rfl) ?_ ?_ ?_
  · rintro x ⟨hxs, hxM⟩ hxC
    have h1 : ringMap c (e x) = x := by
      rw [← hes _ (hCr hxC), e.left_inv hxs]
    exact ringMap_notMem hc (hCr hxC) (by rwa [h1])
  · rw [hout K' hK', hout K hK]
  · rw [himg K' hK', himg K hK, hG1]

/-! ### Jordan curves of the ring -/

/-- A Jordan curve of the ring is a curve diagram of the surface. -/
theorem isCurveDiagram_ringMap_image (hc : IsAnnularNeighbourhood M L c)
    (hJ : Jordan.IsJordanCurve J) (hJr : J ⊆ ring) : IsCurveDiagram M (ringMap c '' J) := by
  obtain ⟨γ, hγ, hinj, rfl⟩ := hJ
  refine Surface.isCurveDiagram_of_planarAt
    ((isCompact_range hγ).image_of_continuousOn ((continuousOn_ringMap hc).mono hJr)) ?_ ?_
  · rintro _ ⟨_, ⟨ζ, rfl⟩, rfl⟩
    exact planarAt_ringMap_image hc hJr (hJr (mem_range_self ζ))
      (Surface.planarAt_range_circle Port.hasPlaneCharts_plane hγ hinj ζ)
  · have h : ringMap c '' range γ ∩ M = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro _ ⟨⟨w, hw, rfl⟩, hM⟩
      exact ringMap_notMem hc (hJr hw) hM
    rw [h]
    exact finite_empty

/-- A Jordan curve of the ring lies in a smaller disc. -/
theorem exists_subset_ball (hJ : Jordan.IsJordanCurve J) (hJr : J ⊆ ring) :
    ∃ b, 2 < b ∧ b < 3 ∧ J ⊆ ball 0 b := by
  obtain ⟨b, -, hb, hJb⟩ := Jordan.exists_lt_subset_ball hJ.isCompact (by norm_num : (0 : ℝ) < 3)
    fun z hz => mem_ball_zero_iff.2 (hJr hz).2
  exact ⟨max b (5 / 2), lt_max_of_lt_right (by norm_num), max_lt hb (by norm_num),
    hJb.trans (ball_subset_ball (le_max_left _ _))⟩

/-- The closed unit disc does not meet a subset of the ring. -/
theorem disjoint_closedBall_one {K : Set ℂ} (hK : K ⊆ ring) : Disjoint (closedBall (0 : ℂ) 1) K :=
  disjoint_left.2 fun _ hz hzK => (hK hzK).1.not_ge (mem_closedBall_zero_iff.1 hz)

/-- A Jordan curve of the ring with the origin inside is ambient isotopic to the loop. -/
theorem ambientIsotopic_of_zero_mem_inside [T2Space S] (hc : IsAnnularNeighbourhood M L c)
    (hJ : Jordan.IsJordanCurve J) (hJr : J ⊆ ring) (h0 : (0 : ℂ) ∈ Jordan.inside J) :
    AmbientIsotopic M L (ringMap c '' J) := by
  obtain ⟨b, hb2, hb3, hJb⟩ := exists_subset_ball hJ hJr
  have hb0 : 0 < b := by linarith
  have hsph : sphere (0 : ℂ) b ⊆ ring := fun z hz => by
    have h1 : ‖z‖ = b := mem_sphere_zero_iff_norm.1 hz
    exact ⟨by rw [h1]; linarith, by rw [h1]; exact hb3⟩
  -- the region between a Jordan curve around the origin and the round circle lies in the ring
  have key : ∀ K : Set ℂ, Jordan.IsJordanCurve K → K ⊆ ring → K ⊆ ball 0 b →
      (0 : ℂ) ∈ Jordan.inside K → Jordan.IsotopicIn ring (sphere 0 b) K := by
    intro K hK hKr hKb hK0
    refine Jordan.isotopicIn_of_subset_inside_of_zero_mem hK (Jordan.isJordanCurve_sphere hb0)
      (by rwa [Jordan.inside_sphere hb0]) hK0 isOpen_ring ?_
    rw [Jordan.cell, Jordan.inside_sphere hb0, ball_union_sphere]
    rintro z ⟨hz, hzK⟩
    refine ⟨not_le.1 fun h1 => hzK ?_, (mem_closedBall_zero_iff.1 hz).trans_lt hb3⟩
    exact Jordan.subset_inside_of_isPreconnected (convex_closedBall (0 : ℂ) 1).isPreconnected
      (disjoint_closedBall_one hKr) (mem_closedBall_self zero_le_one) hK0
      (mem_closedBall_zero_iff.2 h1)
  have hsph2 : sphere (0 : ℂ) 2 ⊆ ring := fun z hz => by
    have h1 : ‖z‖ = 2 := mem_sphere_zero_iff_norm.1 hz
    exact ⟨by rw [h1]; norm_num, by rw [h1]; norm_num⟩
  have h2 := ambientIsotopic_ringMap hc hsph (key (sphere 0 2) (Jordan.isJordanCurve_sphere two_pos)
    hsph2 (sphere_subset_ball hb2) (by rw [Jordan.inside_sphere two_pos]; simp))
  have h3 := ambientIsotopic_ringMap hc hsph (key J hJ hJr hJb h0)
  rw [ringMap_image_sphere, hc.2.2.2] at h2
  exact exists_isotopy_trans (exists_isotopy_symm h2) h3

/-- **The class of a Jordan curve around the origin.** A Jordan curve of the ring with the origin
inside has the class of the loop. -/
theorem mk_ringMap_image_of_zero_mem_inside [T2Space S] (hc : IsAnnularNeighbourhood M L c)
    (hJ : Jordan.IsJordanCurve J) (hJr : J ⊆ ring) (h0 : (0 : ℂ) ∈ Jordan.inside J) :
    SkeinAlgebra.mk M (ringMap c '' J) = SkeinAlgebra.mk M L := by
  have h1 : IsCurveDiagram M L := by
    have h2 := isCurveDiagram_core_annulus hc.1 hc.2.1 hc.2.2.1
    rwa [hc.2.2.2] at h2
  exact (SkeinAlgebra.mk_eq_of_ambientIsotopic h1 (isCurveDiagram_ringMap_image hc hJ hJr)
    (ambientIsotopic_of_zero_mem_inside hc hJ hJr h0)).symm

/-- A Jordan curve of the ring with the origin not inside bounds a closed domain in the ring. -/
theorem cell_subset_ring (hJ : Jordan.IsJordanCurve J) (hJr : J ⊆ ring)
    (h0 : (0 : ℂ) ∉ Jordan.inside J) : Jordan.cell J ⊆ ring := by
  rintro z (hz | hz)
  · have h1 : (0 : ℂ) ∈ Jordan.outside J := (Jordan.mem_inside_or_mem_outside fun h =>
      ne_zero_of_mem_ring (hJr h) rfl).resolve_left h0
    refine ⟨not_le.1 fun h => ?_, not_le.1 fun h => ?_⟩
    · exact (Jordan.disjoint_inside_outside J).le_bot ⟨hz, Jordan.subset_outside_of_isPreconnected
        (convex_closedBall (0 : ℂ) 1).isPreconnected (disjoint_closedBall_one hJr)
        (mem_closedBall_self zero_le_one) h1 (mem_closedBall_zero_iff.2 h)⟩
    · refine (Jordan.disjoint_inside_outside J).le_bot ⟨hz, Jordan.compl_ball_subset_outside
        hJ.isCompact (b := 3) (fun w hw => mem_ball_zero_iff.2 (hJr hw).2) ?_⟩
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
      exact h
  · exact hJr hz

/-- **The class of the other Jordan curves.** A Jordan curve of the ring with the origin not
inside has the class `-2`. -/
theorem mk_ringMap_image_of_zero_notMem_inside [T2Space S] (hc : IsAnnularNeighbourhood M L c)
    (hJ : Jordan.IsJordanCurve J) (hJr : J ⊆ ring) (h0 : (0 : ℂ) ∉ Jordan.inside J) :
    SkeinAlgebra.mk M (ringMap c '' J) = -2 := by
  have hsub := cell_subset_ring hJ hJr h0
  have hdisk : IsDisk (ringMap c '' Jordan.cell J) (ringMap c '' J) :=
    (isDisk_cell hJ).image_of_injOn ((continuousOn_ringMap hc).mono hsub)
      ((injOn_ringMap hc).mono hsub)
  have hrem : IsLoopRemoval M (ringMap c '' J) ∅ ∅ := by
    refine ⟨_, _, hdisk, (empty_union _).symm, inter_empty _, ?_, empty_inter _⟩
    rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨w, hw, rfl⟩, hM⟩
    exact ringMap_notMem hc (hsub hw) hM
  rw [SkeinAlgebra.mk_eq_neg_two_mul_of_isLoopRemoval (isCurveDiagram_ringMap_image hc hJ hJr)
    (isCurveDiagram_empty M) hrem, SkeinAlgebra.mk_empty, mul_one]

end FurtherNotions.Bracelet
