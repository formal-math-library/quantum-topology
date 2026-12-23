import Canon.Lemmas.Links.Proofs.MarkedSurface.IntegerLamination.Piece
import Canon.Lemmas.Links.Proofs.MarkedSurface.IntegerLamination.TriangulatedArc
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.MarkedSurfaceOfLevel

/-!
# Homotopic arcs between boundary points

Let all marked points of a marked surface be on the boundary. Two simple arcs which are homotopic
with fixed ends, through arcs in the interior, are isotopic: the components of the surface with
boundary have an ideal triangulation when more points are marked.

## Main statements

* `Published.Links.IntegerLamination.isIsotopic_of_boundaryMarked`
-/

open Set Topology
open scoped Manifold ContDiff

namespace Published.Links.IntegerLamination

open Canon.MarkedSurface

variable {M : Canon.MarkedSurface} {D D' : CurveDiagram M} {i : Fin D.numCurves}
  {i' : Fin D'.numCurves} {H : ℝ × ℝ → M.carrier}

/-- Homotopic simple arcs are isotopic when all marked points are on the boundary and all components
of the surface have boundary. -/
theorem isIsotopic_of_boundary_nonempty (hM : M.BoundaryMarked)
    (hb : ∀ x, (connectedComponent x ∩ M.boundary).Nonempty) (hD : IsSingleArc D i)
    (hD' : IsSingleArc D' i') (h : IsInnerHomotopy (D.curve i) (D'.curve i') H) :
    D.IsIsotopic D' := by
  classical
  obtain ⟨V, hVb, -, hV3, -⟩ := M.exists_boundaryMarks hb (finite_empty (α := M.carrier))
  let F := M.withMarked (M.marked ∪ V)
  have hF : F.BoundaryMarked := fun x hx ↦ by
    rcases Finset.mem_union.1 hx with h | h
    exacts [hM h, hVb h]
  have hfree : ∀ x : M.carrier, x ∈ F.freePoints ↔ x ∈ M.freePoints := fun x ↦ by
    refine and_congr_right fun hx ↦ ⟨fun h h' ↦ h (Finset.mem_union_left _ h'), fun _ h' ↦ ?_⟩
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx (hF h')
  obtain ⟨T⟩ : Nonempty (Canon.IdealTriangulation F) := by
    have hcard : ∀ x ∈ M.boundary,
        3 ≤ ((F.marked : Set M.carrier) ∩ connectedComponentIn M.boundary x).ncard := fun x hx ↦
      (hV3 x hx).trans (ncard_le_ncard (inter_subset_inter_left _ fun y hy ↦
        Finset.mem_union_right _ hy) (F.marked.finite_toSet.inter_of_left _))
    have hmem : ∀ x ∈ M.boundary, ∃ p ∈ F.marked, p ∈ connectedComponentIn M.boundary x :=
      fun x hx ↦ by
        obtain ⟨q, hq⟩ := nonempty_of_ncard_ne_zero (show ((F.marked : Set M.carrier) ∩
          connectedComponentIn M.boundary x).ncard ≠ 0 by have := hcard x hx; omega)
        exact ⟨q, hq.1, hq.2⟩
    have hsub : ∀ x y, y ∈ connectedComponent x → y ∈ M.boundary →
        connectedComponentIn M.boundary y ⊆ connectedComponent x := fun x y hy hyb ↦ by
      rw [connectedComponent_eq hy]
      exact isPreconnected_connectedComponentIn.subset_connectedComponent
        (mem_connectedComponentIn hyb)
    refine (Canon.nonempty_idealTriangulation_or_exceptional F hmem fun x ↦ ?_).resolve_right ?_
    · obtain ⟨y, hyc, hyb⟩ := hb x
      obtain ⟨q, hq, hqy⟩ := hmem y hyb
      exact ⟨q, hq, hsub x y hyc hyb hqy⟩
    · rintro ⟨x, hx⟩
      obtain ⟨y, hyc, hyb⟩ := hb x
      have h3 := (hcard y hyb).trans (ncard_le_ncard (inter_subset_inter_right _ (hsub x y hyc hyb))
        (F.marked.finite_toSet.inter_of_left _))
      rcases hx with ⟨-, -, h2⟩ | ⟨-, -, h2⟩ <;> exact absurd (h3.trans h2) (by norm_num)
  have hid : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (id : F.carrier → M.carrier) := contMDiff_id
  have htr : ∀ D : CurveDiagram M, IsTransverseMulticurve F D.isArc D.curve := fun D ↦
    isTransverseMulticurve_of_comp (F := F) (M := M) hid (fun _ ↦ D.isTransverse.periodic)
      D.isTransverse.contMDiffOn (fun i t ht ↦ (hfree _).2 (D.isTransverse.mem_freePoints ht))
      (fun i hi b ↦ ⟨Finset.mem_union_left _ (D.isTransverse.end_mem_marked hi b), Or.inl⟩)
      D.isTransverse
  let E : ∀ D : CurveDiagram M, CurveDiagram F := fun D ↦ ⟨_, _, _, htr D⟩
  have hirr : ∀ {D : CurveDiagram M} {i : Fin D.numCurves}, IsSingleArc D i →
      IsSingleArc (E D) i := fun {D i} h ↦ ⟨h.eq, h.isArc, h.isIrreducible.1,
    fun j ⟨f, hf, hfc, hfm⟩ ↦ h.isIrreducible.2 j ⟨f, hf, hfc, (ncard_le_ncard
      (inter_subset_inter_right _ fun x hx ↦ Finset.mem_union_left _ hx)
      (F.marked.finite_toSet.inter_of_right _)).trans hfm⟩⟩
  refine isIsotopic_of_image_eq (F := F) (M := M) hid (fun n isArc c hc hend ↦ ?_)
    (isIsotopic_of_isArcHomotopic_of_idealTriangulation (D := E D) (D' := E D') hF T (hirr hD)
      (hirr hD') ?_) ?_ (image_id _).symm (image_id _).symm
  · refine isTransverseMulticurve_comp_of_injective (F := F) (M := M) hid Function.injective_id
      (fun x ↦ ?_) (fun x hx ↦ (hfree x).1 hx) (fun _ h ↦ h) hc hend
    rw [mfderiv_id]
    exact Function.injective_id
  · exact ⟨H, h.continuousOn, h.zero, h.one, fun s hs ↦ ⟨h.fixed s hs false, h.fixed s hs true⟩,
      fun s hs t ht ↦ ((hfree _).2 (h.free s hs t ht)).2⟩
  · rintro x ⟨hx, hxF⟩
    obtain ⟨j, t, ht, rfl⟩ := CurveDiagram.mem_image.1 hx
    obtain ⟨hj, b, rfl⟩ := ((E D).isTransverse.mem_marked_iff ht).1 hxF
    exact D.isTransverse.end_mem_marked hj b

/-- **Homotopic simple arcs are isotopic** when all marked points are on the boundary. -/
theorem isIsotopic_of_boundaryMarked (hM : M.BoundaryMarked) (hD : IsSingleArc D i)
    (hD' : IsSingleArc D' i') (h : IsInnerHomotopy (D.curve i) (D'.curve i') H) :
    D.IsIsotopic D' := by
  have : LocallyConnectedSpace M.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) M.carrier
  -- the components with boundary
  let A : Set M.carrier := {x | (connectedComponent x ∩ M.boundary).Nonempty}
  have hA : ∀ {x y}, y ∈ connectedComponent x → (y ∈ A ↔ x ∈ A) := fun {x y} hy ↦ by
    simp only [A, mem_ofPred_eq, connectedComponent_eq hy]
  have hnhds : ∀ x : M.carrier, connectedComponent x ∈ 𝓝 x := fun x ↦
    isOpen_connectedComponent.mem_nhds mem_connectedComponent
  have hAo : ∀ x ∈ A, A ∈ 𝓝 x := fun x hx ↦
    Filter.mem_of_superset (hnhds x) fun y hy ↦ (hA hy).2 hx
  have hAc : IsClosed A := ⟨isOpen_iff_mem_nhds.2 fun x hx ↦
    Filter.mem_of_superset (hnhds x) fun y hy h' ↦ hx ((hA hy).1 h')⟩
  obtain ⟨F, f, hf, hr⟩ := exists_isPiece hAc fun x hx ↦ Or.inl (hAo x hx)
  -- paths from the boundary stay in these components
  have hHA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, H (s, t) ∈ A := fun s hs t ht ↦ by
    have h0 : H (s, 0) ∈ M.boundary := by
      have h' : H (s, 0) = D.curve i 0 := h.fixed s hs false
      exact h' ▸ hM (D.isTransverse.end_mem_marked hD.isArc false)
    have h2 : H (s, t) ∈ connectedComponent (H (s, 0)) :=
      (isPreconnected_Icc.image (fun u ↦ H (s, u)) (h.continuousOn.comp (by fun_prop)
        fun u hu ↦ ⟨hs, hu⟩)).subset_connectedComponent
        ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩ ⟨t, ht, rfl⟩
    exact (hA h2).2 ⟨_, mem_connectedComponent, h0⟩
  have hn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, range f ∈ 𝓝 (H (s, t)) := fun s hs t ht ↦
    hr ▸ hAo _ (hHA s hs t ht)
  have hn0 : ∀ t ∈ Icc (0 : ℝ) 1, range f ∈ 𝓝 (D.curve i t) := fun t ht ↦
    h.zero t ht ▸ hn 0 (left_mem_Icc.2 zero_le_one) t ht
  have hn1 : ∀ t ∈ Icc (0 : ℝ) 1, range f ∈ 𝓝 (D'.curve i' t) := fun t ht ↦
    h.one t ht ▸ hn 1 (right_mem_Icc.2 zero_le_one) t ht
  obtain ⟨E, k, hE, hEc, hEi⟩ := hf.exists_arc hD
    (fun t ht ↦ hn0 t (Ioo_subset_Icc_self ht))
    (fun b ↦ mem_of_mem_nhds (hn0 _ (endParam_mem_paramDomain b)))
    fun _ _ _ b hb ↦ absurd (hn0 _ (endParam_mem_paramDomain b)) hb
  obtain ⟨E', k', hE', hEc', hEi'⟩ := hf.exists_arc hD'
    (fun t ht ↦ hn1 t (Ioo_subset_Icc_self ht))
    (fun b ↦ mem_of_mem_nhds (hn1 _ (endParam_mem_paramDomain b)))
    fun _ _ _ b hb ↦ absurd (hn1 _ (endParam_mem_paramDomain b)) hb
  obtain ⟨K, hK⟩ := hf.exists_isInnerHomotopy h
    (fun s hs t ht ↦ hn s hs t (Ioo_subset_Icc_self ht)) hEc hEc'
  refine hf.isIsotopic (isIsotopic_of_boundary_nonempty (fun x hx ↦ ?_) (fun x ↦ ?_) hE hE' hK)
    hEi hEi'
  · exact (hf.isBoundaryPoint_iff x).2 (Or.inl (hM ((hf.mem_marked_iff x).1 hx)))
  · have hx : f x ∈ A := hr ▸ mem_range_self x
    obtain ⟨y, hy, hyb⟩ := id hx
    have hsub : connectedComponent (f x) ⊆ range f := fun z hz ↦ hr ▸ (hA hz).2 hx
    obtain ⟨z, rfl⟩ := hsub hy
    have hpre : IsPreconnected (f ⁻¹' connectedComponent (f x)) :=
      hf.isEmbedding.isInducing.isPreconnected_image.1 <|
        (congrArg IsPreconnected (image_preimage_eq_of_subset hsub)).mpr
          isPreconnected_connectedComponent
    exact ⟨z, hpre.subset_connectedComponent mem_connectedComponent hy,
      (hf.isBoundaryPoint_iff z).2 (Or.inl hyb)⟩

end Published.Links.IntegerLamination
