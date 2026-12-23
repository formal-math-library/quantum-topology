/-
Two charts of one piece differ by a homeomorphism of discs with holes.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.ChartCriterion
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.DrawnCut
import Canon.Lemmas.Topology.ClosedLift

/-!
# Changes of charts

The charts of a piece may glue boundary circles of the disc with holes.  Still, two charts of one
piece differ by a homeomorphism of the closed discs with holes, as these are locally connected from
inside at the boundary points.

## Main results

* `FurtherTheorems.MaximalMarkings.exists_chartChange`: the homeomorphism.
-/

open scoped Manifold ContDiff Topology
open Metric Set Topology Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

/-- Near a point of a circle its inside and its outside are connected. -/
theorem exists_isPreconnected_ball {c z : ℂ} {s : ℝ} (hs : 0 < s) (hz : z ∈ sphere c s) {N : Set ℂ}
    (hN : N ∈ 𝓝 z) : ∃ B ∈ 𝓝 z, B ⊆ N ∧ IsPreconnected (B ∩ ball c s) ∧
      IsPreconnected (B \ closedBall c s) := by
  have hzc : z - c ≠ 0 := fun e => by
    rw [mem_sphere_iff_norm, e, norm_zero] at hz
    exact hs.ne hz
  let e : ℂ → ℂ := fun u => c + Complex.exp u
  have he : e (Complex.log (z - c)) = z := by simp [e, Complex.exp_log hzc]
  have hec : Continuous e := continuous_const.add Complex.continuous_exp
  have hdist : ∀ u, dist (e u) c = Real.exp u.re := fun u => by
    simp [e, dist_eq_norm, Complex.norm_exp]
  obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhds_iff.1 (hec.continuousAt.preimage_mem_nhds (he.symm ▸ hN))
  refine ⟨e '' ball (Complex.log (z - c)) δ, ?_, image_subset_iff.2 hδN, ?_, ?_⟩
  · have ho : IsOpenMap e := (isOpenMap_add_left c).comp Complex.isOpenMap_exp
    exact (ho _ isOpen_ball).mem_nhds ⟨_, mem_ball_self hδ, he⟩
  · have : e '' ball (Complex.log (z - c)) δ ∩ ball c s =
        e '' (ball (Complex.log (z - c)) δ ∩ {u | u.re < Real.log s}) := by
      rw [← image_inter_preimage]
      congr 2
      ext u
      rw [mem_preimage, mem_ball, hdist, mem_ofPred_eq, Real.lt_log_iff_exp_lt hs]
    rw [this]
    exact ((convex_ball _ _).inter (convex_halfSpace_re_lt _)).isPreconnected.image e
      hec.continuousOn
  · have : e '' ball (Complex.log (z - c)) δ \ closedBall c s =
        e '' (ball (Complex.log (z - c)) δ ∩ {u | Real.log s < u.re}) := by
      rw [sdiff_eq, ← image_inter_preimage]
      congr 2
      ext u
      rw [mem_preimage, mem_compl_iff, mem_closedBall, hdist, mem_ofPred_eq, not_le,
        Real.log_lt_iff_lt_exp hs]
    rw [this]
    exact ((convex_ball _ _).inter (convex_halfSpace_re_gt _)).isPreconnected.image e
      hec.continuousOn

variable {R R' : ℝ} {a a' : Finset ℂ}

/-- **Discs with holes are locally connected from inside** at all their points. -/
theorem IsRowDisc.exists_isPreconnected_inter (h : IsRowDisc R a) {z : ℂ} (hz : z ∈ holedDisc R a)
    {N : Set ℂ} (hN : N ∈ 𝓝 z) :
    ∃ B ∈ 𝓝 z, B ⊆ N ∧ IsPreconnected (B ∩ openHoledDisc R a) := by
  have hcl : ∀ b : Finset ℂ, IsClosed (⋃ w ∈ b, closedBall w (1 / 2 : ℝ)) := fun b =>
    isClosed_biUnion_finset fun _ _ => isClosed_closedBall
  rcases mem_openHoledDisc_or_mem_circle hz with hzo | ⟨K, rfl | ⟨w, hw, rfl⟩, hzK⟩
  · obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhds_iff.1
      (Filter.inter_mem hN ((BordismPresentation.isOpen_openHoledDisc R a).mem_nhds hzo))
    refine ⟨ball z δ, ball_mem_nhds z hδ, hδN.trans inter_subset_left, ?_⟩
    rw [inter_eq_self_of_subset_left (hδN.trans inter_subset_right)]
    exact (convex_ball z δ).isPreconnected
  · have hout : z ∉ ⋃ w ∈ a, closedBall w (1 / 2) := fun h' => by
      obtain ⟨w, hw, h'⟩ := mem_iUnion₂.1 h'
      have := norm_le_norm_add_norm_sub' z w
      rw [mem_closedBall, dist_eq_norm] at h'
      linarith [(h.mem w hw).2, mem_sphere_zero_iff_norm.1 hzK]
    obtain ⟨B, hB, hBN, hBc, -⟩ := exists_isPreconnected_ball (by linarith [h.half_lt]) hzK
      (Filter.inter_mem hN ((hcl a).isOpen_compl.mem_nhds hout))
    refine ⟨B, hB, hBN.trans inter_subset_left, ?_⟩
    convert hBc using 1
    exact Set.ext fun u => ⟨fun hu => ⟨hu.1, hu.2.1⟩, fun hu => ⟨hu.1, hu.2, (hBN hu.1).2⟩⟩
  · have hzR : z ∈ ball (0 : ℂ) R := by
      have := norm_le_norm_add_norm_sub' z w
      rw [← dist_eq_norm, mem_sphere.1 hzK] at this
      exact mem_ball_zero_iff.2 (by linarith [(h.mem w hw).2])
    have hout : z ∉ ⋃ v ∈ a.erase w, closedBall v (1 / 2) := fun h' => by
      obtain ⟨v, hv, h'⟩ := mem_iUnion₂.1 h'
      have := dist_triangle_left v w z
      rw [mem_sphere.1 hzK] at this
      linarith [h.pairwise (Finset.mem_of_mem_erase hv) hw (Finset.ne_of_mem_erase hv),
        mem_closedBall.1 h']
    obtain ⟨B, hB, hBN, -, hBc⟩ := exists_isPreconnected_ball (by norm_num) hzK (Filter.inter_mem hN
      (Filter.inter_mem (isOpen_ball.mem_nhds hzR) ((hcl (a.erase w)).isOpen_compl.mem_nhds hout)))
    refine ⟨B, hB, hBN.trans inter_subset_left, ?_⟩
    convert hBc using 1
    refine Set.ext fun u => ⟨fun hu => ⟨hu.1, fun h' => hu.2.2 (mem_iUnion₂.2 ⟨w, hw, h'⟩)⟩,
      fun hu => ⟨hu.1, (hBN hu.1).2.1, fun h' => ?_⟩⟩
    obtain ⟨v, hv, h'⟩ := mem_iUnion₂.1 h'
    rcases eq_or_ne v w with rfl | hvw
    · exact hu.2 h'
    · exact (hBN hu.1).2.2 (mem_iUnion₂.2 ⟨v, Finset.mem_erase.2 ⟨hvw, hv⟩, h'⟩)

/-- The open disc with holes is dense in the closed one. -/
theorem IsRowDisc.dense_openHoledDisc (h : IsRowDisc R a) :
    Dense (Subtype.val ⁻¹' openHoledDisc R a : Set (holedDisc R a)) := fun z => by
  rw [closure_subtype, Subtype.image_preimage_coe, inter_eq_self_of_subset_right
    (BordismPresentation.openHoledDisc_subset R a)]
  rcases mem_openHoledDisc_or_mem_circle z.2 with hz | ⟨A, hA, hz⟩
  · exact subset_closure hz
  · exact (circle_spec (by linarith [h.half_lt]) (fun w hw => (h.mem w hw).2) h.pairwise hA hz).2.2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {C : Set (Set S)} {V : Set S} {φ ψ : ℂ → S}

/-- A chart of a piece lifts through another one. -/
theorem exists_chartLift (h' : IsRowDisc R' a') (hφ : IsPieceChart X C V R a φ)
    (hψ : IsPieceChart X C V R' a' ψ) (he : ψ '' openHoledDisc R' a' = φ '' openHoledDisc R a) :
    ∃ G : holedDisc R' a' → holedDisc R a, Continuous G ∧ ∀ z, φ (G z) = ψ z := by
  have := X.t2Space
  have : CompactSpace (holedDisc R a) :=
    isCompact_iff_compactSpace.1 (BordismPresentation.isCompact_holedDisc R a)
  have hc : Continuous ((holedDisc R a).domRestrict φ) := hφ.1.domRestrict
  have himg : (holedDisc R a).domRestrict φ '' (Subtype.val ⁻¹' openHoledDisc R a) =
      φ '' openHoledDisc R a := by
    rw [image_domRestrict, inter_eq_self_of_subset_left
      (BordismPresentation.openHoledDisc_subset R a)]
  refine hc.isClosedMap.exists_continuous_lift (X₀ := Subtype.val ⁻¹' openHoledDisc R a)
    (fun x => ?_) (fun z hz w hw e => Subtype.ext (hφ.2.1 hz hw e))
    (Subset.antisymm (fun z hz => mem_open_of_apply_mem hφ z.2 (himg ▸ hz))
      (subset_preimage_image _ _)) hψ.1.domRestrict (Z₀ := Subtype.val ⁻¹' openHoledDisc R' a')
    h'.dense_openHoledDisc (fun z N hN => ?_) fun z hz => himg ▸ he ▸ mem_image_of_mem ψ hz
  · refine Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
    have hfin : (insert (openHoledDisc R a) (circles R a)).Finite :=
      (((a.finite_toSet).image _).insert _).insert _
    refine (hfin.biUnion (t := fun A => A ∩ φ ⁻¹' {x}) fun A hA => ?_).subset ?_
    · refine Set.Subsingleton.finite fun z hz w hw => ?_
      rcases hA with rfl | hA
      · exact hφ.2.1 hz.1 hw.1 (hz.2.trans hw.2.symm)
      · exact (hφ.2.2.2.2.1 A hA).1 hz.1 hw.1 (hz.2.trans hw.2.symm)
    · rintro _ ⟨z, hz, rfl⟩
      rcases mem_openHoledDisc_or_mem_circle z.2 with h | ⟨A, hA, h⟩
      · exact mem_biUnion (mem_insert _ _) ⟨h, hz⟩
      · exact mem_biUnion (mem_insert_of_mem _ hA) ⟨h, hz⟩
  · obtain ⟨N', hN', hNN⟩ := mem_nhds_subtype _ _ _ |>.1 hN
    obtain ⟨B, hB, hBN, hBc⟩ := h'.exists_isPreconnected_inter z.2 hN'
    refine ⟨Subtype.val ⁻¹' B, preimage_coe_mem_nhds_subtype.2 (mem_nhdsWithin_of_mem_nhds hB),
      (preimage_mono hBN).trans hNN, ?_⟩
    rw [← preimage_inter, ← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_self_of_subset_right (inter_subset_right.trans
        (BordismPresentation.openHoledDisc_subset R' a'))]
    exact hBc

/-- **The change of charts.**  Two charts of one piece differ by a homeomorphism of the closed discs
with holes. -/
theorem exists_chartChange (h : IsRowDisc R a) (h' : IsRowDisc R' a')
    (hφ : IsPieceChart X C V R a φ) (hψ : IsPieceChart X C V R' a' ψ)
    (he : φ '' openHoledDisc R a = ψ '' openHoledDisc R' a') :
    ∃ ρ : ℂ → ℂ, ContinuousOn ρ (holedDisc R' a') ∧ BijOn ρ (holedDisc R' a') (holedDisc R a) ∧
      BijOn ρ (openHoledDisc R' a') (openHoledDisc R a) ∧ EqOn (φ ∘ ρ) ψ (holedDisc R' a') := by
  obtain ⟨G, hGc, hG⟩ := exists_chartLift h' hφ hψ he.symm
  obtain ⟨G', hGc', hG'⟩ := exists_chartLift h hψ hφ he
  have hGo : ∀ z : holedDisc R' a', (z : ℂ) ∈ openHoledDisc R' a' → (G z : ℂ) ∈ openHoledDisc R a :=
    fun z hz => mem_open_of_apply_mem hφ (G z).2 (hG z ▸ he ▸ mem_image_of_mem ψ hz)
  have hGo' : ∀ z : holedDisc R a, (z : ℂ) ∈ openHoledDisc R a → (G' z : ℂ) ∈ openHoledDisc R' a' :=
    fun z hz => mem_open_of_apply_mem hψ (G' z).2 (hG' z ▸ he ▸ mem_image_of_mem φ hz)
  have h₁ : ∀ z, G' (G z) = z := congrFun <| Continuous.ext_on h'.dense_openHoledDisc
    (hGc'.comp hGc) continuous_id fun z hz => Subtype.ext <|
      hψ.2.1 (hGo' _ (hGo z hz)) hz ((hG' _).trans (hG z))
  have h₂ : ∀ z, G (G' z) = z := congrFun <| Continuous.ext_on h.dense_openHoledDisc
    (hGc.comp hGc') continuous_id fun z hz => Subtype.ext <|
      hφ.2.1 (hGo _ (hGo' z hz)) hz ((hG _).trans (hG' z))
  let ρ : ℂ → ℂ := Function.extend Subtype.val (fun z => (G z : ℂ)) 0
  have hρ : ∀ z : holedDisc R' a', ρ z = G z := Subtype.val_injective.extend_apply _ _
  have hinj : InjOn ρ (holedDisc R' a') := fun z hz w hw e => by
    rw [hρ ⟨z, hz⟩, hρ ⟨w, hw⟩] at e
    have := congrArg G' (Subtype.ext e)
    rw [h₁, h₁] at this
    exact congrArg Subtype.val this
  refine ⟨ρ, ?_, ⟨fun z hz => hρ ⟨z, hz⟩ ▸ (G _).2, hinj, fun w hw => ?_⟩,
    ⟨fun z hz => ?_, hinj.mono (BordismPresentation.openHoledDisc_subset R' a'), fun w hw => ?_⟩,
    fun z hz => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp hGc).congr fun z => (hρ z).symm
  · exact ⟨G' ⟨w, hw⟩, (G' _).2, by rw [hρ, h₂]⟩
  · rw [hρ ⟨z, BordismPresentation.openHoledDisc_subset R' a' hz⟩]
    exact hGo _ hz
  · have hw' := BordismPresentation.openHoledDisc_subset R a hw
    exact ⟨G' ⟨w, hw'⟩, hGo' _ hw, by rw [hρ, h₂]⟩
  · rw [Function.comp_apply, hρ ⟨z, hz⟩, hG]

end FurtherTheorems.MaximalMarkings
