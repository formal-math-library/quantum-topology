/-
Finitely many curves cut a compact surface into finitely many pieces.
-/
import Canon.Lemmas.BordismPresentation.Markings.Diagram
import Canon.Lemmas.BordismPresentation.Markings.InteriorCollar
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Basic

/-!
# The number of pieces

Near a boundary point the interior of a surface is connected, and near a point of a curve in the
interior the complement of the curve has two parts.  So by compactness finitely many disjoint curves
leave finitely many pieces.  The surface need not be connected.

## Main result

* `FurtherTheorems.MaximalMarkings.IsCutSystem.finite_pieces`
-/

open scoped Manifold ContDiff Topology
open Metric Set Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- A boundary point has a neighbourhood whose interior points form a connected set, inside any
given neighbourhood. -/
theorem exists_nhds_boundary {x : S} {O : Set S} (hO : O ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x, ∃ s, IsPreconnected s ∧ s ⊆ O ∩ (I.boundary S)ᶜ ∧ (I.boundary S)ᶜ ∩ W ⊆ s := by
  have hO' := extChartAt_preimage_mem_nhdsWithin (I := I) (nhdsWithin_univ x ▸ hO : O ∈ 𝓝[univ] x)
  rw [preimage_univ, univ_inter] at hO'
  have hV : (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' O ∈ 𝓝[range I] extChartAt I x x :=
    Filter.inter_mem (extChartAt_target_mem_nhdsWithin x) hO'
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 hV
  have hint : ∀ y ∈ (extChartAt I x).source,
      y ∉ I.boundary S ↔ extChartAt I x y ∈ interior (range I) := by
    intro y hy
    rw [← ModelWithCorners.compl_interior, notMem_compl_iff]
    have hy' : y ∈ (chartAt H x).source := extChartAt_source I x ▸ hy
    refine (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x) hy').trans
      ⟨fun h => OpenPartialHomeomorph.interior_extend_target_subset_interior_range _ h, fun h => ?_⟩
    exact (chartAt H x).mem_interior_extend_target ((chartAt H x).map_source hy') h
  refine ⟨(extChartAt I x).source ∩ extChartAt I x ⁻¹' ball (extChartAt I x x) ε, ?_,
    (extChartAt I x).symm '' (ball (extChartAt I x x) ε ∩ interior (range I)), ?_, ?_, ?_⟩
  · exact Filter.inter_mem (extChartAt_source_mem_nhds x)
      ((continuousAt_extChartAt x).preimage_mem_nhds (ball_mem_nhds _ hε))
  · refine (((convex_ball _ ε).inter I.convex_range.interior).isPreconnected).image _ ?_
    exact (continuousOn_extChartAt_symm x).mono fun z hz => (hb ⟨hz.1, interior_subset hz.2⟩).1
  · rintro _ ⟨z, hz, rfl⟩
    have h := hb ⟨hz.1, interior_subset hz.2⟩
    refine ⟨h.2, (hint _ ((extChartAt I x).map_target h.1)).2 ?_⟩
    rw [(extChartAt I x).right_inv h.1]
    exact hz.2
  · rintro y ⟨hy, hys, hyb⟩
    exact ⟨extChartAt I x y, ⟨hyb, (hint y hys).1 hy⟩, (extChartAt I x).left_inv hys⟩

/-- **Finitely many pieces.** -/
theorem IsCutSystem.finite_pieces (X : ESurface I S) {C : Set (Set S)} {P : Set S}
    (hC : IsCutSystem I C P) : {U | IsCutComponent I C U}.Finite := by
  have := X.compactSpace
  have := X.t2Space
  have hcl : ∀ C' ⊆ C, IsClosed (⋃₀ C') := fun C' hC' => by
    rw [sUnion_eq_biUnion]
    refine (hC.finite.subset hC').isClosed_biUnion fun c hc => ?_
    obtain ⟨γ, hγ, rfl⟩ := hC.isSimpleClosedCurve c (hC' hc)
    exact (isCompact_range hγ.continuous).isClosed
  refine (finite_componentsIn (A := region I C) fun x => ?_).subset ?_
  · by_cases hx : x ∈ region I C
    · have := locallyConnectedSpace I S
      exact ⟨_, connectedComponentIn_mem_nhds ((hC.isOpen_region Subset.rfl).mem_nhds hx),
        {connectedComponentIn (region I C) x}, finite_singleton _,
        by rintro s rfl; exact ⟨isPreconnected_connectedComponentIn,
          connectedComponentIn_subset _ _⟩,
        fun y hy => ⟨_, rfl, hy.2⟩⟩
    by_cases hxb : x ∈ I.boundary S
    · have hO : (⋃₀ C)ᶜ ∈ 𝓝 x := (hcl _ Subset.rfl).isOpen_compl.mem_nhds fun h => by
        obtain ⟨c, hc, hxc⟩ := h
        exact disjoint_left.1 (hC.disjoint_boundary c hc) hxc hxb
      obtain ⟨W, hW, s, hs, hsO, hWs⟩ := exists_nhds_boundary (I := I) hO
      refine ⟨W, hW, {s}, finite_singleton _, ?_, fun y hy => ⟨s, rfl, hWs ⟨?_, hy.2⟩⟩⟩
      · rintro _ rfl
        refine ⟨hs, fun y hy => ?_⟩
        simpa [region] using And.intro (hsO hy).2 (hsO hy).1
      · exact (mem_region.1 hy.1).1
    · obtain ⟨c, hc, hxc⟩ : ∃ c ∈ C, x ∈ c := by
        by_contra h
        exact hx (mem_region.2 ⟨hxb, fun c hc hxc => h ⟨c, hc, hxc⟩⟩)
      obtain ⟨γ, hγ, rfl⟩ := hC.isSimpleClosedCurve c hc
      have hW : IsOpen (region I (C \ {range γ})) := hC.isOpen_region sdiff_subset
      have hγW : range γ ⊆ region I (C \ {range γ}) := fun y hy => mem_region.2
        ⟨disjoint_left.1 (hC.disjoint_boundary _ hc) hy, fun c' hc' hyc' =>
          disjoint_left.1 (hC.pairwise_disjoint hc'.1 hc hc'.2) hyc' hy⟩
      obtain ⟨κ, hκc, hκi, hκo, hκW, hκ0⟩ := exists_interior_collar X hγ hW hγW
        (disjoint_left.2 fun y hy => (mem_region.1 hy).1)
      have hmem : ∀ z : Circle, ∀ t ∈ Ioo (-1 : ℝ) 1, t ≠ 0 → κ (z, t) ∈ region I C := by
        intro z t ht ht0
        have hy := hκW ⟨(z, t), ⟨mem_univ _, Ioo_subset_Icc_self ht⟩, rfl⟩
        refine mem_region.2 ⟨(mem_region.1 hy).1, fun c' hc' hyc' => ?_⟩
        by_cases hcc : c' = range γ
        · obtain ⟨w, hw⟩ := hcc ▸ hyc'
          have := hκi ⟨mem_univ _, by simp⟩ ⟨mem_univ _, Ioo_subset_Icc_self ht⟩
            ((hκ0 w).trans hw)
          exact ht0 (congrArg Prod.snd this).symm
        · exact (mem_region.1 hy).2 c' ⟨hc', hcc⟩ hyc'
      have hconn : ∀ J : Set ℝ, J.OrdConnected → J ⊆ Icc (-1) 1 →
          IsPreconnected (κ '' (univ ×ˢ J)) := fun J hJ hJ1 =>
        (isPreconnected_univ.prod hJ.isPreconnected).image _
          (hκc.mono (prod_mono_right hJ1))
      refine ⟨κ '' (univ ×ˢ Ioo (-1) 1), ?_,
        {κ '' (univ ×ˢ Ioo (-1) 0), κ '' (univ ×ˢ Ioo 0 1)}, toFinite _, ?_, ?_⟩
      · obtain ⟨w, rfl⟩ := hxc
        exact hκo.mem_nhds ⟨(w, 0), by simp, hκ0 w⟩
      · rintro _ (rfl | rfl)
        · refine ⟨hconn _ ordConnected_Ioo fun t ht => ⟨ht.1.le, by linarith [ht.2]⟩, ?_⟩
          rintro _ ⟨⟨z, t⟩, ht, rfl⟩
          exact hmem z t ⟨ht.2.1, by linarith [ht.2.2]⟩ ht.2.2.ne
        · refine ⟨hconn _ ordConnected_Ioo fun t ht => ⟨by linarith [ht.1], ht.2.le⟩, ?_⟩
          rintro _ ⟨⟨z, t⟩, ht, rfl⟩
          exact hmem z t ⟨by linarith [ht.2.1], ht.2.2⟩ ht.2.1.ne'
      · rintro _ ⟨hy, ⟨⟨z, t⟩, ht, rfl⟩⟩
        rcases lt_trichotomy t 0 with h | rfl | h
        · exact ⟨_, .inl rfl, (z, t), ⟨mem_univ _, ht.2.1, h⟩, rfl⟩
        · exact absurd ⟨z, (hκ0 z).symm⟩ ((mem_region.1 hy).2 _ hc)
        · exact ⟨_, .inr rfl, (z, t), ⟨mem_univ _, h, ht.2.2⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩

end FurtherTheorems.MaximalMarkings
