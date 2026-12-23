import Canon.Lemmas.FloerAnalysis.BP.FingerDisc
import Canon.Lemmas.FloerAnalysis.BP.FingerPlaneArcs
import Canon.Lemmas.Jordan.CirclePartition
import Canon.Lemmas.Jordan.CurveTheorem
import Canon.Lemmas.Links2.Proofs.FloerAnalysis.NewPair
import Canon.Lemmas.Port.Topology.StarShapedBody

/-!
# The pair of circles in a finger disc

The proofs add to a pointed Heegaard diagram the two round circles of a finger disc, of which the
upper one may cross lower circles of the diagram.  The result is the official diagram enlarged by a
new pair of circles.  The new pair is free, in the official sense, exactly when its upper circle
crosses no lower circle of the diagram.

## Main results

* `Published2.Links.FreeStabilisation.diagram_fingerDisc`: the diagram of a finger disc.
* `Published2.Links.FreeStabilisation.isFree_fingerDisc_iff`: when the new pair is free.
-/

open FloerAnalysis FloerAnalysis.BP Metric Set Published2.FreeStabilisation

namespace Published2.Links.FreeStabilisation

variable {D : PointedDiagram} {R : Set D.Surface} {φ : ℂ → D.Surface} {O : Set ℂ}

/-- **The diagram of a finger disc** is the official diagram enlarged by the new pair of circles. -/
theorem diagram_fingerDisc (h : IsFingerDisc D R φ O) :
    (pairDataEquiv D h.pairData).1.diagram = h.stabilised :=
  rfl

/-- If the boundary of a closed disc without basepoints crosses no lower circle, no lower circle
meets the disc. -/
theorem disjoint_image_closedBall (hφ : IsDisc φ O) {c : ℂ} (hc : closedBall c 1 ⊆ O)
    (hw : Disjoint (φ '' closedBall c 1) (range D.w))
    (hL : Disjoint (φ '' sphere c 1) (⋃ i, range (D.lower i))) :
    Disjoint (φ '' closedBall c 1) (⋃ i, range (D.lower i)) := by
  have hcont : ContinuousOn φ (closedBall c 1) := hφ.contMDiffOn.continuousOn.mono hc
  have hinj : InjOn φ (closedBall c 1) := hφ.injOn.mono hc
  have hF : Topology.IsClosedEmbedding ((closedBall c 1).domRestrict φ) :=
    have := isCompact_iff_compactSpace.1 (isCompact_closedBall c 1)
    hcont.domRestrict.isClosedEmbedding hinj.injective
  have hr : range ((closedBall c 1).domRestrict φ) = φ '' closedBall c 1 := range_domRestrict ..
  have hlow (i) : Continuous (D.lower i) := (D.lower_isSmoothEmbedding i).contMDiff.continuous
  -- a lower circle that meets the closed disc lies in it
  have hsub (i) (h : (range (D.lower i) ∩ φ '' closedBall c 1).Nonempty) :
      range (D.lower i) ⊆ φ '' closedBall c 1 := by
    have hb {x} (hx : x ∈ range (D.lower i)) (hx' : x ∈ φ '' closedBall c 1) :
        x ∈ φ '' ball c 1 := by
      obtain ⟨z, hz, rfl⟩ := hx'
      rw [← ball_union_sphere] at hz
      exact hz.elim (mem_image_of_mem φ) fun hz =>
        (disjoint_left.1 hL (mem_image_of_mem φ hz) (mem_iUnion.2 ⟨i, hx⟩)).elim
    have hK : IsClosed (φ '' closedBall c 1) := hr ▸ hF.isClosed_range
    refine ((isPreconnected_range (hlow i)).subset_left_of_subset_union
      (hφ.isOpen_image isOpen_ball (ball_subset_closedBall.trans hc)) hK.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) (fun x hx => ?_)
      (h.imp fun x hx => ⟨hx.1, hb hx.1 hx.2⟩)).trans (image_mono ball_subset_closedBall)
    exact (em (x ∈ φ '' closedBall c 1)).imp (hb hx) id
  -- it is the image of a Jordan curve
  have hJ (i) (h : range (D.lower i) ⊆ φ '' closedBall c 1) :
      Jordan.IsJordanCurve (closedBall c 1 ∩ φ ⁻¹' range (D.lower i)) := by
    let e := hF.isEmbedding.toHomeomorph
    have hi (s) : D.lower i s ∈ range ((closedBall c 1).domRestrict φ) := hr ▸ h ⟨s, rfl⟩
    have he (s) : φ (e.symm ⟨D.lower i s, hi s⟩) = D.lower i s :=
      congrArg Subtype.val (e.apply_symm_apply ⟨D.lower i s, hi s⟩)
    refine ⟨fun s => e.symm ⟨D.lower i s, hi s⟩,
      continuous_subtype_val.comp (e.symm.continuous.comp ((hlow i).subtype_mk _)),
      fun s t hst => (D.lower_isSmoothEmbedding i).isEmbedding.injective ?_, ?_⟩
    · rw [← he s, ← he t]
      exact congrArg φ hst
    · ext z
      refine ⟨?_, fun ⟨hz, s, hs⟩ => ⟨s, hinj (Subtype.prop _) hz ((he s).trans hs)⟩⟩
      rintro ⟨s, rfl⟩
      exact ⟨Subtype.prop _, s, (he s).symm⟩
  rw [disjoint_iUnion_right]
  by_contra! h
  obtain ⟨i, hi⟩ := h
  replace hi := hsub i ((not_disjoint_iff_nonempty_inter.1 hi).mono (inter_comm _ _).le)
  set J := closedBall c 1 ∩ φ ⁻¹' range (D.lower i)
  have hJK : Jordan.inside J ⊆ closedBall c 1 := Jordan.inside_subset_closedBall inter_subset_left
  -- a point inside the curve and off the lower circles
  obtain ⟨z, hz, hz'⟩ := not_subset.1 <| Jordan.not_inside_subset_sUnion
    (𝒥 := {J | ∃ j, range (D.lower j) ⊆ φ '' closedBall c 1 ∧
      closedBall c 1 ∩ φ ⁻¹' range (D.lower j) = J})
    (by rintro _ ⟨j, hj, rfl⟩; exact hJ j hj)
    (by
      rintro _ ⟨j, -, rfl⟩ _ ⟨k, -, rfl⟩ hne
      have hjk : j ≠ k := fun e => hne (e ▸ rfl)
      exact ((D.lower_disjoint hjk).preimage φ).mono inter_subset_right inter_subset_right)
    ⟨i, hi, rfl⟩
  have hzL : φ z ∉ ⋃ j, range (D.lower j) := fun hL => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hL
    exact hz' ⟨_, ⟨j, hsub j ⟨_, hj, mem_image_of_mem φ (hJK hz)⟩, rfl⟩, hJK hz, hj⟩
  obtain ⟨m, hm, -⟩ := D.lower_component (φ z) hzL
  -- its component stays inside
  have hcell : IsClosed (φ '' Jordan.cell J) :=
    ((hJ i hi).isCompact_cell.image_of_continuousOn
      (hcont.mono (union_subset hJK inter_subset_left))).isClosed
  have hC : connectedComponentIn (⋃ j, range (D.lower j))ᶜ (φ z) ⊆ φ '' Jordan.inside J := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (hφ.isOpen_image (Jordan.isOpen_inside (hJ i hi).isCompact.isClosed) (hJK.trans hc))
      hcell.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono subset_union_left)) (fun x hx => ?_)
      ⟨_, mem_connectedComponentIn hzL, mem_image_of_mem φ hz⟩
    refine (em (x ∈ φ '' Jordan.cell J)).imp ?_ id
    rintro ⟨y, hy | hy, rfl⟩
    · exact mem_image_of_mem φ hy
    · exact (connectedComponentIn_subset _ _ hx (mem_iUnion.2 ⟨i, hy.2⟩)).elim
  exact disjoint_left.1 hw (image_mono hJK (hC hm)) ⟨m, rfl⟩

/-- The union of the two round discs about `± 1 / 2` is carried to the unit disc by a homeomorphism
of the plane. -/
theorem exists_homeomorph_discs : ∃ Φ : ℂ ≃ₜ ℂ,
    Φ '' (closedBall (-(1 / 2)) 1 ∪ closedBall (1 / 2) 1) = closedBall 0 1 := by
  have h0 {c : ℂ} (hc : ‖c‖ = 1 / 2) : (0 : ℂ) ∈ interior (closedBall c 1) := by
    rw [interior_closedBall _ one_ne_zero, mem_ball', dist_zero_right, hc]
    norm_num
  have hs {c x : ℂ} (hc : ‖c‖ = 1 / 2) (hx : x ∈ closedBall c 1) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
      0 + s • (x - 0) ∈ interior (closedBall c 1) := by
    convert (convex_closedBall c 1).add_smul_sub_mem_interior hx (h0 hc)
      (t := 1 - s) ⟨sub_pos.2 hs.2, sub_le_self _ hs.1⟩ using 1
    module
  exact Port.exists_homeomorph_closedBall_of_starShaped (c := 0)
    ((isCompact_closedBall _ _).union (isCompact_closedBall _ _))
    (interior_mono subset_union_left (h0 (by simp)))
    fun x hx s hs' => hx.elim (fun hx => interior_mono subset_union_left (hs (by simp) hx hs'))
      fun hx => interior_mono subset_union_right (hs (by simp) hx hs')

/-- **The new pair of a finger disc is free** exactly when its upper circle crosses no lower circle
of the diagram. -/
theorem isFree_fingerDisc_iff (h : IsFingerDisc D R φ O) :
    (pairDataEquiv D h.pairData).1.IsFree ↔
      Disjoint (range (discCircle φ (1 / 2))) (⋃ i, range (D.lower i)) := by
  have hinj : InjOn φ (closedBall 0 2) := h.isDisc.injOn.mono h.subset
  have hcont : ContinuousOn φ (closedBall 0 2) :=
    h.isDisc.contMDiffOn.continuousOn.mono h.subset
  have hl := ball_half_subset (c := -(1 / 2)) (by simp)
  have hr := ball_half_subset (c := 1 / 2) (by simp)
  refine ⟨fun ⟨_, _, _, hsub, hdis⟩ => hdis.mono
    ((subset_union_right.trans (subset_insert ..)).trans hsub)
    (subset_union_left.trans subset_union_left), fun hd => ⟨?_, ?_⟩⟩
  · change (range (discCircle φ (-(1 / 2))) ∩ range (discCircle φ (1 / 2))).ncard = 2
    rw [range_discCircle, range_discCircle, ← hinj.image_inter hl.2.1 hr.2.1,
      (hinj.mono (inter_subset_left.trans hl.2.1)).ncard_image, sphere_inter_sphere.1,
      ncard_pair sphere_inter_sphere.2]
  · obtain ⟨Φ, hΦ⟩ := exists_homeomorph_discs
    set K : Set ℂ := closedBall (-(1 / 2)) 1 ∪ closedBall (1 / 2) 1
    have hK : K ⊆ closedBall 0 2 := union_subset hl.2.2 hr.2.2
    have hm (z : closedBall (0 : ℂ) 1) : Φ.symm z ∈ K := by
      obtain ⟨y, hy, hyz⟩ := hΦ.ge z.2
      rwa [← hyz, Φ.symm_apply_apply]
    have hrange : range (fun z : closedBall (0 : ℂ) 1 => φ (Φ.symm z)) = φ '' K := by
      refine (range_subset_iff.2 fun z => mem_image_of_mem φ (hm z)).antisymm ?_
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨⟨Φ y, hΦ.le (mem_image_of_mem Φ hy)⟩, congrArg φ (Φ.symm_apply_apply y)⟩
    refine ⟨fun z => φ (Φ.symm z), ?_, ?_, ?_⟩
    · have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 1)
      exact (Continuous.isClosedEmbedding
        (hcont.comp_continuous (Φ.symm.continuous.comp continuous_subtype_val) fun z => hK (hm z))
        fun y z hyz => Subtype.ext
          (Φ.symm.injective (hinj (hK (hm y)) (hK (hm z)) hyz))).isEmbedding
    · rw [hrange]
      change insert (φ 0) (range (discCircle φ (-(1 / 2))) ∪ range (discCircle φ (1 / 2))) ⊆ φ '' K
      rw [range_discCircle, range_discCircle, ← image_union]
      exact insert_subset (mem_image_of_mem φ (Or.inl (by simp; norm_num)))
        (image_mono (union_subset_union sphere_subset_closedBall sphere_subset_closedBall))
    · rw [hrange, union_assoc, disjoint_union_right]
      have ha := h.avoids.mono_right subset_union_left
      refine ⟨?_, ha.mono_left (image_mono hK)⟩
      rw [image_union, disjoint_union_left]
      refine ⟨h.avoids_lower.mono_left (image_mono IsFingerDisc.left_subset),
        disjoint_image_closedBall h.isDisc (hr.2.2.trans h.subset)
          (ha.mono (image_mono hr.2.2) subset_union_right) ?_⟩
      rwa [← range_discCircle]

end Published2.Links.FreeStabilisation
