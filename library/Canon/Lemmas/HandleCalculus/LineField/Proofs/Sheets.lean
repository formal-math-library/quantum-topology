/-
The triangles of a region of a triangulated simple polyhedron.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.LocalKinds
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SingularBlocks
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineGraphs
import Mathlib.Topology.Connected.Basic

/-!
# Sheets of a triangulated simple polyhedron

Triangles on an edge in just two of them lie beside each other; a sheet is a class of triangles
under this relation.  Off the singular set the triangles at a point lie on one arc of each link
around it, so a sheet less the singular set is a component of the complement of that set.

## Main results

* `HandleCalculus.LineField.arcLinked_of_notMem_singularSet`: the triangles at a point off the
  singular set.
* `HandleCalculus.LineField.linked_of_arcLinked`: triangles on one arc lie in one sheet.
* `HandleCalculus.LineField.connectedComponentIn_diff_singularSet`: sheets are components.
-/

noncomputable section

open Set Topology Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines Relation

namespace HandleCalculus.LineField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {L : SimplicialComplex ℝ E} (hS : IsSpineComplex L) {t t' u e : Finset E} {v x z : E}

/-- Two triangles on an edge that is in just two triangles. -/
def Beside (t t' : Finset E) : Prop :=
  ∃ e ∈ L.faces, e.card = 2 ∧ (trianglesAt hS.finite e).card = 2 ∧
    t ∈ trianglesAt hS.finite e ∧ t' ∈ trianglesAt hS.finite e

/-- Triangles that can be joined by steps across edges in just two triangles. -/
abbrev Linked (t t' : Finset E) : Prop :=
  ReflTransGen (Beside hS) t t'

/-- Being joined is symmetric. -/
theorem Linked.symm (h : Linked hS t t') : Linked hS t' t :=
  ReflTransGen.mono (fun _ _ ⟨e, he, h2, hd, ha, hb⟩ ↦ ⟨e, he, h2, hd, hb, ha⟩) _ _ h.swap

/-- The triangles joined to a triangle. -/
def sheet (t : Finset E) : Finset (Finset E) := by
  classical exact (topFaces hS.finite 2).filter (Linked hS t)

variable {hS}

/-- Membership in a sheet. -/
theorem mem_sheet : t' ∈ sheet hS t ↔ (t' ∈ L.faces ∧ t'.card = 3) ∧ Linked hS t t' := by
  simp [sheet, mem_topFaces]

/-- A triangle joined to one of a sheet is in it. -/
theorem mem_sheet_of_linked (h : t' ∈ sheet hS t) (h' : Linked hS t' u) (hu : u ∈ L.faces)
    (hu3 : u.card = 3) : u ∈ sheet hS t :=
  mem_sheet.2 ⟨⟨hu, hu3⟩, (mem_sheet.1 h).2.trans h'⟩

/-- The edge from a vertex to another point of a face. -/
theorem pair_mem_faces (ht : t ∈ L.faces) (hv : v ∈ t) (hx : x ∈ t) (hxv : x ≠ v) :
    ({v, x} : Finset E) ∈ L.faces ∧ ({v, x} : Finset E).card = 2 :=
  ⟨L.down_closed ht (Finset.insert_subset hv (Finset.singleton_subset_iff.2 hx))
    (Finset.insert_nonempty _ _), Finset.card_pair hxv.symm⟩

variable (hS)

/-- An edge off the singular edges is in just two triangles. -/
theorem card_trianglesAt_two_of_forall (he : e ∈ L.faces) (hc : e.card = 2)
    (h : ¬ ∃ d ∈ L.faces, d.card = 2 ∧ (trianglesAt hS.finite d).card = 3 ∧ e ⊆ d) :
    (trianglesAt hS.finite e).card = 2 :=
  (IsSpineComplex.card_trianglesAt hS.finite hS he hc).resolve_right
    fun h3 ↦ h ⟨e, he, hc, h3, subset_rfl⟩

/-- Two triangles on a common edge in just two triangles lie on one arc at its ends. -/
theorem arcLinked_of_card_two (ht : t ∈ trianglesAt hS.finite ({v, x} : Finset E))
    (ht' : t' ∈ trianglesAt hS.finite ({v, x} : Finset E)) (hxv : x ≠ v)
    (hd : (trianglesAt hS.finite ({v, x} : Finset E)).card = 2) :
    ArcLinked (linkEdges hS.finite v) (t.erase v) (t'.erase v) := by
  obtain ⟨⟨htf, ht3⟩, hsub⟩ := (mem_trianglesAt hS.finite).1 ht
  obtain ⟨⟨htf', ht3'⟩, hsub'⟩ := (mem_trianglesAt hS.finite).1 ht'
  refine .single ⟨erase_mem_linkEdges _ htf ht3 (hsub (by simp)),
    erase_mem_linkEdges _ htf' ht3' (hsub' (by simp)), x,
    Finset.mem_erase.2 ⟨hxv, hsub (by simp)⟩, Finset.mem_erase.2 ⟨hxv, hsub' (by simp)⟩, ?_⟩
  rwa [card_filter_linkEdges hS.finite hxv]

/-- At a point off the singular set all triangles lie on one arc of each link around it. -/
theorem arcLinked_of_notMem_singularSet (hu : u ∈ L.faces) (hz : z ∈ openFace u)
    (hns : z ∉ singularSet hS.finite) (ht : t ∈ L.faces) (ht3 : t.card = 3) (hut : u ⊆ t)
    (ht' : t' ∈ L.faces) (ht3' : t'.card = 3) (hut' : u ⊆ t') (hv : v ∈ u) :
    ArcLinked (linkEdges hS.finite v) (t.erase v) (t'.erase v) := by
  rw [mem_singularSet_openFace_iff hS.finite hu hz] at hns
  have hle := hS.card_le u hu
  have hpos := Finset.card_pos.2 ⟨v, hv⟩
  obtain h1 | h2 | h3 : u.card = 1 ∨ u.card = 2 ∨ u.card = 3 := by omega
  · obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 h1
    obtain rfl := Finset.mem_singleton.1 hv
    obtain ⟨n, hn⟩ := hS.link v hu
    refine hn.linked_of_count_zero ?_ (erase_mem_linkEdges _ ht ht3 (hut hv))
      (erase_mem_linkEdges _ ht' ht3' (hut' hv))
    by_contra hn0
    have hvo : v ∈ openFace ({v} : Finset E) := by rw [openFace_singleton]; rfl
    exact hns ((mem_singularSet_openFace_iff hS.finite hu hvo).1
      ((mem_singularSet_iff_ne_zero hS.finite hu hn).2 hn0))
  · obtain ⟨x, hx, hxv⟩ := Finset.exists_mem_ne (show 1 < u.card by omega) v
    have hue : ({v, x} : Finset E) = u := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hv (Finset.singleton_subset_iff.2 hx))
      (by rw [Finset.card_pair hxv.symm, h2])
    have hd := card_trianglesAt_two_of_forall hS hu h2 hns
    subst hue
    exact arcLinked_of_card_two hS ((mem_trianglesAt hS.finite).2 ⟨⟨ht, ht3⟩, hut⟩)
      ((mem_trianglesAt hS.finite).2 ⟨⟨ht', ht3'⟩, hut'⟩) hxv hd
  · obtain rfl := Finset.eq_of_subset_of_card_le hut (by omega)
    obtain rfl := Finset.eq_of_subset_of_card_le hut' (by omega)
    exact .refl

/-- Triangles on one arc of a link lie in one sheet. -/
theorem linked_of_arcLinked (hv : v ∈ t) (hv' : v ∈ t')
    (h : ArcLinked (linkEdges hS.finite v) (t.erase v) (t'.erase v)) :
    Linked hS t t' := by
  rw [← Finset.insert_erase hv, ← Finset.insert_erase hv']
  generalize t.erase v = a, t'.erase v = b at h
  induction h with
  | refl => exact .refl
  | @tail p q _ hpq ih =>
    obtain ⟨hp, hq, x, hxp, hxq, hd⟩ := hpq
    obtain ⟨hvp, hpc, hpf⟩ := (mem_linkEdges _).1 hp
    obtain ⟨hvq, hqc, hqf⟩ := (mem_linkEdges _).1 hq
    have hxv : x ≠ v := fun h ↦ hvp (h ▸ hxp)
    obtain ⟨hef, hec⟩ := pair_mem_faces hpf (Finset.mem_insert_self v p)
      (Finset.mem_insert_of_mem hxp) hxv
    refine ih.tail ⟨_, hef, hec, (card_filter_linkEdges _ hxv).symm.trans hd, ?_, ?_⟩
    · exact (mem_trianglesAt _).2 ⟨⟨hpf, by rw [Finset.card_insert_of_notMem hvp, hpc]⟩,
        Finset.insert_subset_insert v (Finset.singleton_subset_iff.2 hxp)⟩
    · exact (mem_trianglesAt _).2 ⟨⟨hqf, by rw [Finset.card_insert_of_notMem hvq, hqc]⟩,
        Finset.insert_subset_insert v (Finset.singleton_subset_iff.2 hxq)⟩

/-- Two triangles at a point off the singular set lie in one sheet. -/
theorem linked_of_mem (ht : t ∈ L.faces) (ht3 : t.card = 3) (ht' : t' ∈ L.faces)
    (ht3' : t'.card = 3) (hzt : z ∈ convexHull ℝ (t : Set E))
    (hzt' : z ∈ convexHull ℝ (t' : Set E)) (hns : z ∉ singularSet hS.finite) :
    Linked hS t t' := by
  obtain ⟨u, hu, hzu⟩ := exists_face_mem_openFace L (L.convexHull_subset_space ht hzt)
  obtain ⟨v, hv⟩ := L.nonempty_of_mem_faces hu
  have hut := face_subset_of_mem hu ht hzu hzt
  have hut' := face_subset_of_mem hu ht' hzu hzt'
  exact linked_of_arcLinked hS (hut hv) (hut' hv)
    (arcLinked_of_notMem_singularSet hS hu hzu hns ht ht3 hut ht' ht3' hut' hv)

/-- An open triangle misses the singular set. -/
theorem notMem_singularSet_of_mem_triangle (ht : t ∈ L.faces) (ht3 : t.card = 3)
    (hz : z ∈ openFace t) : z ∉ singularSet hS.finite := by
  rw [mem_singularSet_openFace_iff hS.finite ht hz]
  rintro ⟨e, -, hc, -, hte⟩
  have := Finset.card_le_card hte
  omega

/-- An open edge in two triangles misses the singular set. -/
theorem notMem_singularSet_of_mem_edge (he : e ∈ L.faces) (hc : e.card = 2)
    (hd : (trianglesAt hS.finite e).card = 2) (hz : z ∈ openFace e) :
    z ∉ singularSet hS.finite := by
  rw [mem_singularSet_openFace_iff hS.finite he hz]
  rintro ⟨d, -, hdc, hd3, hed⟩
  obtain rfl := Finset.eq_of_subset_of_card_le hed (hdc.trans hc.symm).le
  omega

/-- A sheet less the singular set is connected. -/
theorem isPreconnected_sheet (t₀ : Finset E) :
    IsPreconnected (⋃ t ∈ sheet hS t₀, convexHull ℝ (t : Set E) \ singularSet hS.finite) := by
  have hpiece : ∀ t ∈ sheet hS t₀,
      IsPreconnected (convexHull ℝ (t : Set E) \ singularSet hS.finite) := fun t ht ↦ by
    obtain ⟨⟨htf, ht3⟩, -⟩ := mem_sheet.1 ht
    refine (convex_openFace t).isPreconnected.subset_closure (fun y hy ↦
      ⟨openFace_subset_convexHull t hy, notMem_singularSet_of_mem_triangle hS htf ht3 hy⟩)
      fun y hy ↦ ?_
    exact mem_closure_iff.2 fun V hV hyV ↦ by
      obtain ⟨w, hw, hwV⟩ := exists_mem_openFace_inter hy.1 hV hyV
      exact ⟨w, hwV, hw⟩
  refine IsPreconnected.biUnion_of_reflTransGen hpiece fun i hi j hj ↦ ?_
  have hlink : Linked hS i j := (mem_sheet.1 hi).2.symm.trans (mem_sheet.1 hj).2
  clear hj
  induction hlink with
  | refl => exact .refl
  | @tail p q hip hpq ih =>
    obtain ⟨e, he, hc, hd, hp, hq⟩ := hpq
    obtain ⟨hpm, hep⟩ := (mem_trianglesAt _).1 hp
    obtain ⟨hqm, heq⟩ := (mem_trianglesAt _).1 hq
    obtain ⟨y, hy⟩ := openFace_nonempty (L.nonempty_of_mem_faces he)
    have hns := notMem_singularSet_of_mem_edge hS he hc hd hy
    exact ih.tail ⟨⟨y, ⟨convexHull_mono (Finset.coe_subset.2 hep)
      (openFace_subset_convexHull e hy), hns⟩, ⟨convexHull_mono (Finset.coe_subset.2 heq)
      (openFace_subset_convexHull e hy), hns⟩⟩, mem_sheet_of_linked hi hip hpm.1 hpm.2⟩

/-- A sheet less the singular set is the component of each of its points. -/
theorem connectedComponentIn_diff_singularSet (ht : t ∈ L.faces) (ht3 : t.card = 3)
    (hz : z ∈ convexHull ℝ (t : Set E) \ singularSet hS.finite) :
    connectedComponentIn (L.space \ singularSet hS.finite) z =
      ⋃ u ∈ sheet hS t, convexHull ℝ (u : Set E) \ singularSet hS.finite := by
  classical
  set D := L.space \ singularSet hS.finite
  set A := ⋃ u ∈ sheet hS t, convexHull ℝ (u : Set E)
  set B := ⋃ u ∈ topFaces hS.finite 2 \ sheet hS t, convexHull ℝ (u : Set E)
  have htmem : t ∈ sheet hS t := mem_sheet.2 ⟨⟨ht, ht3⟩, .refl⟩
  have hzD : z ∈ D := ⟨L.convexHull_subset_space ht hz.1, hz.2⟩
  refine Subset.antisymm (fun y hy ↦ ?_) ((isPreconnected_sheet hS t).subset_connectedComponentIn
    (mem_biUnion htmem hz) (iUnion₂_subset fun u hu y hy ↦
      ⟨L.convexHull_subset_space (mem_sheet.1 hu).1.1 hy.1, hy.2⟩))
  have hyD := connectedComponentIn_subset _ _ hy
  have hclosed : ∀ S : Finset (Finset E), IsClosed (⋃ u ∈ S, convexHull ℝ (u : Set E)) :=
    fun S ↦ S.finite_toSet.isClosed_biUnion fun u _ ↦
      (u.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hcov : D ⊆ A ∪ B := fun w hw ↦ by
    obtain ⟨s, hs, hws⟩ := mem_space_iff.1 hw.1
    obtain ⟨u, hu, hsu, hu3⟩ := hS.exists_triangle s hs
    have hwu := convexHull_mono (Finset.coe_subset.2 hsu) hws
    by_cases hmem : u ∈ sheet hS t
    exacts [.inl (mem_biUnion hmem hwu),
      .inr (mem_biUnion (Finset.mem_sdiff.2 ⟨(mem_topFaces _).2 ⟨hu, hu3⟩, hmem⟩) hwu)]
  have hAB : D ∩ (A ∩ B) = ∅ := eq_empty_of_forall_notMem fun w ⟨hw, hwA, hwB⟩ ↦ by
    obtain ⟨u, hu, hwu⟩ := mem_iUnion₂.1 hwA
    obtain ⟨u', hu', hwu'⟩ := mem_iUnion₂.1 hwB
    obtain ⟨⟨huf, hu3⟩, -⟩ := mem_sheet.1 hu
    obtain ⟨hum, hun⟩ := Finset.mem_sdiff.1 hu'
    obtain ⟨huf', hu3'⟩ := (mem_topFaces _).1 hum
    exact hun (mem_sheet_of_linked hu (linked_of_mem hS huf hu3 huf' hu3' hwu hwu' hw.2) huf' hu3')
  rcases hcov hyD with hyA | hyB
  · obtain ⟨u, hu, hyu⟩ := mem_iUnion₂.1 hyA
    exact mem_biUnion hu ⟨hyu, hyD.2⟩
  · obtain ⟨w, hw⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn A B
      (hclosed _) (hclosed _) ((connectedComponentIn_subset _ _).trans hcov)
      ⟨z, mem_connectedComponentIn hzD, mem_biUnion htmem hz.1⟩ ⟨y, hy, hyB⟩
    exact absurd ⟨connectedComponentIn_subset _ _ hw.1, hw.2⟩
      (Set.eq_empty_iff_forall_notMem.1 hAB w)

end HandleCalculus.LineField

end
