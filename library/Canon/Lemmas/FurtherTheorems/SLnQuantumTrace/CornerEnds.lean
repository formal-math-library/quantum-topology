/-
The two ends of a corner arc on one boundary edge.
-/
import Canon.Lemmas.FurtherTheorems.SLnQuantumTrace.CornerArc
import Canon.Lemmas.QuantumTrace.Lead.HalfDiscExchange
import Canon.Lemmas.Skein.BoundaryEdgeOrder
import Canon.Lemmas.Skein.CornerOrder
import Canon.Lemmas.Surface.IdealRealization.Hausdorff

/-!
# The ends of a corner arc on one boundary edge

When both boundary rays at a boundary puncture lie on one boundary edge, the edge leaves the
puncture and comes back to it.  So the end of a corner arc on the leaving ray comes before the end
on the arriving ray.

## Main statements

* `FurtherTheorems.SLnQuantumTrace.not_apply_bpt_eq`: the order of the two ends.
* `FurtherTheorems.SLnQuantumTrace.exists_isOrientedHalfDisc`: a chart at the boundary with both ends.
-/

open scoped Manifold ContDiff Topology
open Set Surface Skein Skein.HalfPlaneBoundary

noncomputable section

namespace FurtherTheorems.SLnQuantumTrace

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {ψ : EuclideanHalfSpace 2 → S}

/-- The boundary points of the half-plane in the two notations. -/
theorem halfPlanePt_zero (s : ℝ) : halfPlanePt 0 s = bpt s := by
  rw [eq_bpt (x := halfPlanePt 0 s) (by rw [halfPlanePt_val_zero, max_self]), halfPlanePt_val_one]

/-- A boundary point of the half-plane other than the origin is not the origin. -/
theorem bpt_ne_zero {s : ℝ} (hs : s ≠ 0) : bpt s ≠ 0 :=
  halfPlanePt_zero s ▸ halfPlanePt_zero_ne_zero hs

/-- A chart at a boundary puncture tells the boundary points near the puncture apart. -/
theorem eq_of_apply_bpt_eq (hψ : IsOrientedCorner o ψ) {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hs3 : |s| ≤ 3) (ht3 : |t| ≤ 3) (h : ψ (bpt s) = ψ (bpt t)) : s = t := by
  have := hψ.2.2.1.injective (a₁ := ⟨bpt s, bpt_mem_standardHalfDisc hs3, bpt_ne_zero hs⟩)
    (a₂ := ⟨bpt t, bpt_mem_standardHalfDisc ht3, bpt_ne_zero ht⟩) h
  simpa [bpt_val_one] using
    congrArg (fun x : EuclideanHalfSpace 2 => x.1 1) (congrArg Subtype.val this)

/-- **The order of the ends of a corner arc.**  A chart at the boundary does not show the ends of
the standard curve of a chart at a boundary puncture in the order of that chart: on one boundary
edge, the end on the ray which leaves the puncture comes before the other one. -/
theorem not_apply_bpt_eq [T2Space S] {χ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedCorner o ψ)
    (hχ : IsOrientedHalfDisc o χ) (h0 : ψ (bpt (-1)) = χ (bpt (-1))) : ψ (bpt 1) ≠ χ (bpt 1) := by
  intro h1
  set B := (𝓡∂ 2).boundary S
  set β : ℝ → S := fun s => ψ (bpt s)
  set K : Set S := (fun s => χ (bpt s)) '' Icc (-1) 1
  have hβB : ∀ s : ℝ, s ≠ 0 → β s ∈ B := fun s hs =>
    (hψ.2.2.2.1 _ (bpt_ne_zero hs)).2 (bpt_val_zero s)
  have hβ : ContinuousOn β (Ioi 0) := hψ.1.continuousOn.comp
    BoundaryDirection.continuous_bpt.continuousOn fun s hs => bpt_ne_zero (ne_of_gt hs)
  have hK : IsCompact K :=
    isCompact_Icc.image (hχ.1.continuous.comp BoundaryDirection.continuous_bpt)
  have h3 : ∀ s ∈ Ioo (0 : ℝ) 1, |s| ≤ 3 := fun s hs => by
    rw [abs_of_pos hs.1]
    linarith [hs.2]
  -- near the puncture the ray leaves every compact set
  have hesc : ∀ K' : Set S, IsCompact K' → ∃ s ∈ Ioo (0 : ℝ) 1, β s ∉ K' := fun K' hK' => by
    obtain ⟨δ, hδ, h⟩ := hψ.exists_pos_forall_notMem hK'
    refine ⟨min (δ / 2) (1 / 2), ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩,
      h _ (bpt_ne_zero (by positivity)) (by rwa [bpt_val_zero]) ?_⟩
    rw [bpt_val_one, abs_of_pos (by positivity)]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hnc : ¬IsCompact (connectedComponentIn B (β 1)) := fun h => by
    obtain ⟨s, hs, hsK⟩ := hesc _ h
    refine hsK ((isPreconnected_Ioi.image _ hβ).subset_connectedComponentIn
      ⟨1, mem_Ioi.2 one_pos, rfl⟩ ?_ ⟨s, hs.1, rfl⟩)
    rintro _ ⟨t, ht, rfl⟩
    exact hβB t (ne_of_gt ht)
  -- the ray enters the segment of the boundary between the two ends
  have hne : (Ioo (0 : ℝ) 1 ∩ (Ioo (0 : ℝ) 1 ∩ β ⁻¹' K)).Nonempty := by
    have h := BoundaryDirection.image_union_mem_nhdsWithin_boundary hχ hχ (a' := -1) (a := 1)
      (d := 1) (d' := 3) (by norm_num) (by norm_num) rfl
    rw [← h1, mem_nhdsWithin_iff_eventually] at h
    have h' := ((hβ.continuousAt (Ioi_mem_nhds one_pos)).eventually h).filter_mono
      (nhdsWithin_le_nhds (s := Iio 1))
    obtain ⟨s, hs, hs'⟩ := (h'.and (Ioo_mem_nhdsLT one_pos)).exists
    refine ⟨s, hs', hs', (hs (hβB s hs'.1.ne')).resolve_right ?_⟩
    rintro ⟨u, hu, hus⟩
    obtain rfl | hu1 := hu.1.eq_or_lt
    · exact hs'.2.ne' (eq_of_apply_bpt_eq hψ one_ne_zero hs'.1.ne' (by norm_num) (h3 s hs')
        (h1.trans hus))
    refine BoundaryDirection.not_boundaryPrecedes_symm hnc (boundaryPrecedes_of_isOrientedCorner hψ
      (bpt_val_zero 1) (bpt_val_one 1) (bpt_val_zero s) (by rw [bpt_val_one]; exact hs'.1)
      (by rw [bpt_val_one]; exact hs'.2)) ?_
    exact ⟨χ, hχ, bpt u, bpt_mem_standardHalfDisc (by rw [abs_of_pos (by linarith)]; exact hu.2),
      bpt 1, bpt_mem_standardHalfDisc (by norm_num), bpt_val_zero u, bpt_val_zero 1,
      by rwa [bpt_val_one, bpt_val_one], hus, h1.symm⟩
  -- and never leaves it
  have hsub : Ioo (0 : ℝ) 1 ⊆ Ioo (0 : ℝ) 1 ∩ β ⁻¹' K := by
    refine isPreconnected_Ioo.subset_left_of_subset_union (v := Ioo 0 1 ∩ β ⁻¹' Kᶜ) ?_
      ((hβ.mono Ioo_subset_Ioi_self).isOpen_inter_preimage isOpen_Ioo hK.isClosed.isOpen_compl)
      (disjoint_left.2 fun s h h' => h'.2 h.2) (fun s hs => (em (β s ∈ K)).imp (⟨hs, ·⟩) (⟨hs, ·⟩))
      hne
    refine isOpen_iff_mem_nhds.2 fun s ⟨hs, u, hu, hus⟩ => ?_
    replace hus : χ (bpt u) = β s := hus
    have hu1 : u ≠ 1 := fun e => hs.2.ne <| eq_of_apply_bpt_eq hψ hs.1.ne' one_ne_zero (h3 s hs)
      (by norm_num) <| hus.symm.trans (e ▸ h1.symm)
    have hu0 : u ≠ -1 := fun e => (by linarith [hs.1] : s ≠ -1) <| eq_of_apply_bpt_eq hψ hs.1.ne'
      (by norm_num) (h3 s hs) (by norm_num) <| hus.symm.trans (e ▸ h0.symm)
    have h := BoundaryDirection.image_union_mem_nhdsWithin_boundary hχ hχ
      (lt_of_le_of_ne' hu.1 hu0) (lt_of_le_of_ne hu.2 hu1) rfl
    rw [← image_union, Icc_union_Icc_eq_Icc hu.1 hu.2, mem_nhdsWithin_iff_eventually, hus] at h
    filter_upwards [(hβ.continuousAt (Ioi_mem_nhds hs.1)).eventually h, Ioo_mem_nhds hs.1 hs.2]
      with t ht ht'
    exact ⟨ht', ht (hβB t ht'.1.ne')⟩
  obtain ⟨s, hs, hsK⟩ := hesc K hK
  exact hsK (hsub hs).2

variable {F E : Type*} {lam : IdealTriangulation S F E}

/-- **The ends of a corner arc on one boundary edge** lie in one chart at the boundary, the end on
the ray which leaves the puncture before the other one. -/
theorem exists_isOrientedHalfDisc (hlam : lam.IsSmooth (𝓡∂ 2) o) (hψ : IsOrientedCorner o ψ)
    (h : connectedComponentIn ((𝓡∂ 2).boundary S) (ψ (halfPlanePt 0 (-1))) =
      connectedComponentIn ((𝓡∂ 2).boundary S) (ψ (halfPlanePt 0 1))) :
    ∃ χ : EuclideanHalfSpace 2 → S, IsOrientedHalfDisc o χ ∧
      ψ (halfPlanePt 0 1) = χ (halfPlanePt 0 (-1)) ∧
      ψ (halfPlanePt 0 (-1)) = χ (halfPlanePt 0 1) := by
  have := lam.t2Space
  simp only [halfPlanePt_zero] at h ⊢
  have hb : ∀ s : ℝ, s ≠ 0 → ψ (bpt s) ∈ (𝓡∂ 2).boundary S := fun s hs =>
    (hψ.2.2.2.1 _ (bpt_ne_zero hs)).2 (bpt_val_zero s)
  obtain ⟨e, he, h1⟩ := IdealTriangulation.mem_boundary_iff.1 (hb 1 one_ne_zero)
  have h0 : ψ (bpt (-1)) ∈ lam.edgeSet e := by
    rw [← IdealTriangulation.connectedComponentIn_boundary_eq he h1, ← h]
    exact mem_connectedComponentIn (hb _ (by norm_num))
  obtain ⟨f, k, x, rfl, hx, hx1⟩ := h1
  obtain ⟨f', k', y, hfk, hy, hy1⟩ := h0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (he.unique (y₁ := (f', k')) (y₂ := (f, k)) hfk rfl)
  have hx' : lam.IsSidePoint f' k' _ (ψ (bpt 1)) := ⟨x, hx, rfl, hx1⟩
  have hy' : lam.IsSidePoint f' k' _ (ψ (bpt (-1))) := ⟨y, hy, rfl, hy1⟩
  rcases lt_trichotomy ((x : Fin 3 → ℝ) (k' + 1)) ((y : Fin 3 → ℝ) (k' + 1)) with hlt | heq | hlt
  · obtain ⟨χ, hχ, e0, e1⟩ := exists_isOrientedHalfDisc_of_isSidePoint hlam he hy' hx' hlt
    exact absurd (by simpa [halfPlanePt_zero] using e1)
      (not_apply_bpt_eq hψ hχ (by simpa [halfPlanePt_zero] using e0))
  · have := eq_of_apply_bpt_eq hψ one_ne_zero (by norm_num) (by norm_num) (by norm_num)
      (hx'.eq (heq ▸ hy'))
    norm_num at this
  · simpa only [halfPlanePt_zero] using
      exists_isOrientedHalfDisc_of_isSidePoint hlam he hx' hy' hlt

end FurtherTheorems.SLnQuantumTrace
