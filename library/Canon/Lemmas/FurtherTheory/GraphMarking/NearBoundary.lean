/-
The graph of a marking is closed up to the boundary, which it meets in marked points.
-/
import Canon.Lemmas.FurtherTheory.GraphMarking.Legs
import Canon.Lemmas.Manifold.BoundaryLocallyConnected
import Canon.Lemmas.Manifold.InteriorNearBoundary
import Canon.Surface.GraphMarking

/-!
# The graph of a marking near the boundary

The cuts and the edges of a marking lie in a closed set which meets the boundary only in marked
points.  Near a point of the boundary the interior is connected and off the cuts, so only the
finitely many edges of one piece come near.

## Main results

* `FurtherTheory.Marking.isCompact_edge`: the edges are compact.
* `FurtherTheory.Marking.exists_isClosed`: the closed set.
-/

open scoped Manifold ContDiff Topology
open Metric Set Surface Surface.Planar

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S}

/-- The marked points of a surface form a closed set. -/
theorem Surface.ESurface.isClosed_markedPoints (X : ESurface I S) : IsClosed X.markedPoints := by
  have := X.t2Space
  have hb : IsClosed (I.boundary S) := by
    rw [← I.compl_interior]
    exact (I.isOpen_interior (n := ∞) (by simp)).isClosed_compl
  refine isClosed_of_closure_subset fun x hx => ?_
  have hxb : x ∈ I.boundary S := hb.closure_subset_iff.2 X.markedPoints_subset hx
  have hx' : x ∈ connectedComponentIn (I.boundary S) x := mem_connectedComponentIn hxb
  obtain ⟨p, ⟨hp, -⟩, hpu⟩ := X.existsUnique_markedPoint x hxb
  have := IsManifold.of_le (I := I) (M := S) (m := 1) (n := ∞) (by simp)
  obtain ⟨W, hW, hWs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (Manifold.connectedComponentIn_boundary_mem_nhdsWithin (I := I) hx')
  have h1 : x ∈ closure {p} := by
    rw [mem_closure_iff_nhds] at hx ⊢
    intro t ht
    obtain ⟨y, ⟨hyt, hyW⟩, hy⟩ := hx _ (Filter.inter_mem ht hW)
    exact ⟨y, hyt, hpu y ⟨hy, hWs ⟨hyW, X.markedPoints_subset hy⟩⟩⟩
  rw [closure_singleton] at h1
  exact h1 ▸ hp

namespace FurtherTheory.Marking

variable (M : Marking X)

/-- The cuts of a marking cover a closed set. -/
theorem isClosed_sUnion_curves : IsClosed (⋃₀ M.curves) := by
  have := X.t2Space
  rw [sUnion_eq_biUnion]
  refine M.finite_curves.isClosed_biUnion fun c hc => ?_
  obtain ⟨γ, hγ, rfl⟩ := M.isSimpleClosedCurve c hc
  exact (isCompact_range hγ.continuous).isClosed

/-- A piece contains finitely many edges.  They are compact and meet the boundary of the surface
only in marked points. -/
theorem finite_seamsIn {x : S} (hx : x ∈ (I.boundary S ∪ ⋃₀ M.curves)ᶜ) :
    (seamsIn M.edges (connectedComponentIn (I.boundary S ∪ ⋃₀ M.curves)ᶜ x)).Finite ∧
      ∀ A ∈ seamsIn M.edges (connectedComponentIn (I.boundary S ∪ ⋃₀ M.curves)ᶜ x),
        IsCompact A ∧ A ∩ I.boundary S ⊆ X.markedPoints := by
  rcases M.exists_chart x hx with ⟨R, a, _, _, φ, ⟨ha, -, v, hv, hv', rfl, rfl⟩, hφ, hxφ, hs, -⟩ | h
  · obtain ⟨y, -, hy⟩ := hφ.2.2.1
    rw [← connectedComponentIn_eq (hy ▸ hxφ), ← hy, hs]
    refine ⟨(((toFinite _).insert _).image _).image _, ?_⟩
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨IsCompact.image_of_continuousOn ?_
      (hφ.1.mono (segment_subset_holedDisc ha hv hv' hp)), ?_⟩
    · rw [segment_eq_image ℝ v p]
      exact isCompact_Icc.image (by fun_prop)
    rintro _ ⟨⟨z, hz, rfl⟩, hb⟩
    by_cases h : z = p
    · refine (hφ.2.2.2.2.2 (h ▸ hp)).resolve_left fun h => ?_
      obtain ⟨c, hc, hzc⟩ := M.points_subset h
      exact disjoint_left.1 (M.disjoint_boundary c hc) hzc hb
    · exact absurd (Or.inl hb) (connectedComponentIn_subset _ _
        (hy ▸ mem_image_of_mem φ (segment_sdiff_subset ha hv hv' hp ⟨hz, h⟩)))
  · rw [h.2]
    exact ⟨finite_empty, fun A hA => hA.elim⟩

/-- The edges of a marking are compact and meet the boundary of the surface only in marked
points. -/
theorem isCompact_edge {A : Set S} (hA : A ∈ M.edges) :
    IsCompact A ∧ A ∩ I.boundary S ⊆ X.markedPoints := by
  obtain ⟨x, hxA, hx⟩ := M.edge_meets A hA
  exact (M.finite_seamsIn hx).2 A ⟨hA, x, hxA, mem_connectedComponentIn hx⟩

/-- Only finitely many edges of a marking come near a point of the boundary, but for marked
points. -/
theorem exists_finite_edges {x : S} (hx : x ∈ I.boundary S) :
    ∃ W ∈ 𝓝 x, ∃ F ⊆ M.edges, F.Finite ∧ W ∩ ⋃₀ M.edges ⊆ ⋃₀ F ∪ X.markedPoints := by
  obtain ⟨W, hW, s, hs, hsO, hWs⟩ := Manifold.exists_nhds_isPreconnected_interior (I := I)
    (M.isClosed_sUnion_curves.isOpen_compl.mem_nhds fun ⟨c, hc, hxc⟩ =>
      disjoint_left.1 (M.disjoint_boundary c hc) hxc hx)
  have hsN : s ⊆ (I.boundary S ∪ ⋃₀ M.curves)ᶜ := fun y hy h => h.elim (hsO hy).2 (hsO hy).1
  refine ⟨W, hW, {A ∈ M.edges | (A ∩ s).Nonempty}, fun A hA => hA.1, ?_, ?_⟩
  · rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · simp
    · exact (M.finite_seamsIn (hsN hy)).1.subset fun A hA =>
        ⟨hA.1, hA.2.mono (inter_subset_inter_right A (hs.subset_connectedComponentIn hy hsN))⟩
  · rintro z ⟨hz, A, hA, hzA⟩
    by_cases h : z ∈ I.boundary S
    · exact Or.inr ((M.isCompact_edge hA).2 ⟨hzA, h⟩)
    · exact Or.inl ⟨A, ⟨hA, z, hzA, hWs ⟨h, hz⟩⟩, hzA⟩

/-- The cuts and the edges of a marking lie in a closed set which meets the boundary of the surface
only in marked points. -/
theorem exists_isClosed :
    ∃ Z : Set S, IsClosed Z ∧ ⋃₀ M.curves ⊆ Z ∧ ⋃₀ M.edges ⊆ Z ∧
      Z ∩ I.boundary S ⊆ X.markedPoints := by
  have := X.t2Space
  refine ⟨⋃₀ M.curves ∪ closure (⋃₀ M.edges), M.isClosed_sUnion_curves.union isClosed_closure,
    subset_union_left, subset_closure.trans subset_union_right, ?_⟩
  rintro x ⟨⟨c, hc, hxc⟩ | hx, hb⟩
  · exact absurd hb (disjoint_left.1 (M.disjoint_boundary c hc) hxc)
  obtain ⟨W, hW, F, hF, hFf, hWF⟩ := M.exists_finite_edges hb
  have hcl : IsClosed (⋃₀ F ∪ X.markedPoints) := by
    refine IsClosed.union ?_ X.isClosed_markedPoints
    rw [sUnion_eq_biUnion]
    exact hFf.isClosed_biUnion fun A hA => (M.isCompact_edge (hF hA)).1.isClosed
  rcases hcl.closure_subset_iff.2 hWF (mem_closure_iff_nhds.2 fun t ht => by
      obtain ⟨y, hy, hyS⟩ := mem_closure_iff_nhds.1 hx _ (Filter.inter_mem ht hW)
      exact ⟨y, hy.1, hy.2, hyS⟩) with ⟨A, hA, hxA⟩ | h
  · exact (M.isCompact_edge (hF hA)).2 ⟨hxA, hb⟩
  · exact h

end FurtherTheory.Marking

end
