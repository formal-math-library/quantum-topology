/-
A sheet cut open is a surface with boundary.
-/
import Canon.Lemmas.HandleCalculus.LineField.Proofs.ArcGraph
import Canon.Lemmas.HandleCalculus.LineField.Proofs.SheetSurface
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary

/-!
# The surface of a sheet

The link of a corner is carried onto the arc of its triangles in the link of the vertex, which is
an arc or a circle, so the cut-open sheet is a surface with boundary.  Its map to the polyhedron
is injective near each point, its boundary lies over the singular set and every point over the
singular set is on the boundary.

## Main results

* `HandleCalculus.LineField.isCombinatorialManifoldWithBoundary_sheetSurface`.
* `HandleCalculus.LineField.mem_boundary_sheetSurface_iff`: the boundary lies over the singular
  set.
* `HandleCalculus.LineField.injOn_sheetProj_diff_boundary`: the interior is carried injectively.
-/

noncomputable section

open Set Topology Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines Relation
open Canon.TriangleSurface

namespace HandleCalculus.LineField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E] {L : SimplicialComplex ℝ E} {hS : IsSpineComplex L}
  {t₀ t t' u e : Finset E} {v x : E}

omit [FiniteDimensional ℝ E] in
/-- A face at a corner comes from a triangle with that corner. -/
theorem exists_of_mem_face {s : Finset (SheetSpace hS t₀)} (hs : s ∈ (sheetSurface hS t₀).faces)
    (ht : t ∈ sheet hS t₀) (hv : v ∈ t) (hw : cornerLift hS t₀ t v ∈ s) :
    ∃ t' ∈ sheet hS t₀, ∃ u ⊆ t', v ∈ u ∧
      ArcLinked (linkEdges hS.finite v) (t.erase v) (t'.erase v) ∧
      u.image (cornerLift hS t₀ t') = s := by
  obtain ⟨t', ht', u, hu, -, rfl⟩ := mem_sheetSurface.1 hs
  obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 hw
  have hc := (cornerLift_eq_iff ht hv ht' (hu hx)).1 hxe.symm
  obtain rfl : v = x := (Prod.ext_iff.1 hc).1
  exact ⟨t', ht', u, hu, hx,
    (corner_eq_iff (mem_sheet.1 ht').1.1 (mem_sheet.1 ht').1.2 (hu hx)).1 hc, rfl⟩

/-- The copies of two triangles at one corner meet only in common faces. -/
theorem eq_of_arcLinked (ht : t ∈ sheet hS t₀) (ht' : t' ∈ sheet hS t₀) (hv : v ∈ t)
    (hv' : v ∈ t') (h : ArcLinked (linkEdges hS.finite v) (t.erase v) (t'.erase v))
    {s s' : Finset E} (hs : s ⊆ t) (hs' : s' ⊆ t') {y y' : SheetSpace hS t₀}
    (hy : y ∈ convexHull ℝ (↑(s.image (cornerLift hS t₀ t)) : Set (SheetSpace hS t₀)))
    (hy' : y' ∈ convexHull ℝ (↑(s'.image (cornerLift hS t₀ t')) : Set (SheetSpace hS t₀)))
    (he : sheetProj hS t₀ y = sheetProj hS t₀ y') : y = y' :=
  eq_of_sheetProj_eq ht ht' hs hs' (fun _ hx ↦ lift_eq_of_arcLinked (mem_sheet.1 ht).1.1
    (mem_sheet.1 ht).1.2 (mem_sheet.1 ht').1.1 (mem_sheet.1 ht').1.2 hv hv' h
    (hs (Finset.mem_inter.1 hx).1) (hs' (Finset.mem_inter.1 hx).2)) hy hy' he

/-- The map is injective on the faces at a corner. -/
theorem injOn_sheetProj_star (ht : t ∈ sheet hS t₀) (hv : v ∈ t) :
    InjOn (sheetProj hS t₀) {y | ∃ s ∈ (sheetSurface hS t₀).faces,
      cornerLift hS t₀ t v ∈ s ∧ y ∈ convexHull ℝ (s : Set (SheetSpace hS t₀))} := by
  rintro y ⟨s, hs, hws, hy⟩ y' ⟨s', hs', hws', hy'⟩ he
  obtain ⟨t₁, ht₁, u₁, hu₁, hv₁, harc₁, rfl⟩ := exists_of_mem_face hs ht hv hws
  obtain ⟨t₂, ht₂, u₂, hu₂, hv₂, harc₂, rfl⟩ := exists_of_mem_face hs' ht hv hws'
  exact eq_of_arcLinked ht₁ ht₂ (hu₁ hv₁) (hu₂ hv₂) ((ArcLinked.symm harc₁).trans harc₂) hu₁ hu₂
    hy hy' he

omit [FiniteDimensional ℝ E] in
/-- The triangle on an edge of an arc of a corner is in the sheet, with that corner. -/
theorem insert_mem_sheet (ht : t ∈ sheet hS t₀) (hv : v ∈ t)
    (he : e ∈ linkArc hS v (t.erase v)) :
    insert v e ∈ sheet hS t₀ ∧
      cornerLift hS t₀ (insert v e) v = cornerLift hS t₀ t v := by
  obtain ⟨heΓ, harc⟩ := mem_linkArc.1 he
  obtain ⟨hve, hec, hef⟩ := (mem_linkEdges _).1 heΓ
  have hmem : v ∈ insert v e := Finset.mem_insert_self v e
  have h3 : (insert v e).card = 3 := by rw [Finset.card_insert_of_notMem hve, hec]
  have herase : (insert v e).erase v = e := Finset.erase_insert hve
  have hsheet : insert v e ∈ sheet hS t₀ := mem_sheet_of_linked ht
    (linked_of_arcLinked hS hv hmem (by rwa [herase])) hef h3
  exact ⟨hsheet, (cornerLift_eq_iff hsheet hmem ht hv).2
    ((corner_eq_iff hef h3 hmem).2 (by rwa [herase])).symm⟩

/-- The link of a corner is carried onto the arc. -/
theorem bijOn_sheetProj_link (ht : t ∈ sheet hS t₀) (hv : v ∈ t) :
    BijOn (sheetProj hS t₀) ((sheetSurface hS t₀).link {cornerLift hS t₀ t v}).space
      (⋃ e ∈ linkArc hS v (t.erase v), convexHull ℝ (e : Set E)) := by
  classical
  set w := cornerLift hS t₀ t v
  have hstar : ∀ y ∈ ((sheetSurface hS t₀).link {w}).space, ∃ s ∈ (sheetSurface hS t₀).faces,
      w ∈ s ∧ y ∈ convexHull ℝ (s : Set (SheetSpace hS t₀)) := fun y hy ↦ by
    obtain ⟨r, hr, hyr⟩ := mem_space_iff.1 hy
    exact ⟨_, hr.2.2, by simp, convexHull_mono (Finset.coe_subset.2 Finset.subset_union_right) hyr⟩
  refine ⟨fun y hy ↦ ?_, (injOn_sheetProj_star ht hv).mono hstar, fun z hz ↦ ?_⟩
  · obtain ⟨r, ⟨-, hdisj, hrw⟩, hyr⟩ := mem_space_iff.1 hy
    obtain ⟨t', ht', u, hu, hvu, harc, hue⟩ := exists_of_mem_face hrw ht hv (by simp [w])
    have hw : cornerLift hS t₀ t' v = w := (cornerLift_eq_iff ht' (hu hvu) ht hv).2
      ((corner_eq_iff (mem_sheet.1 ht').1.1 (mem_sheet.1 ht').1.2 (hu hvu)).2 harc).symm
    have hsub : r ⊆ (u.erase v).image (cornerLift hS t₀ t') := fun p hp ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (hue ▸ Finset.mem_union_right _ hp)
      refine Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨?_, ha⟩)
      rintro rfl
      exact Finset.disjoint_singleton_left.1 hdisj (hw ▸ hp)
    have hy' := convexHull_mono (Finset.coe_subset.2 hsub) hyr
    refine mem_biUnion (mem_linkArc.2 ⟨erase_mem_linkEdges _ (mem_sheet.1 ht').1.1
      (mem_sheet.1 ht').1.2 (hu hvu), harc⟩) (convexHull_mono
      (Finset.coe_subset.2 (Finset.erase_subset_erase v hu)) ?_)
    exact (eq_vertexMap_of_mem ht' ((Finset.erase_subset v u).trans hu) hy').1
  · obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hz
    obtain ⟨hsheet, hw⟩ := insert_mem_sheet ht hv he
    obtain ⟨hve, hec, -⟩ := (mem_linkEdges _).1 (mem_linkArc.1 he).1
    have hne : e.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨hmem, hproj⟩ := vertexMap_mem hsheet (Finset.subset_insert v e) hne hze
    refine ⟨_, mem_space_iff.2 ⟨_, ⟨?_, ?_, ?_⟩, hmem⟩, hproj⟩
    · exact mem_sheetSurface.2 ⟨_, hsheet, e, Finset.subset_insert v e, hne, rfl⟩
    · refine Finset.disjoint_singleton_left.2 fun h ↦ ?_
      obtain ⟨a, ha, hae⟩ := Finset.mem_image.1 h
      exact hve (injOn_cornerLift hsheet (Finset.mem_insert_of_mem ha) (Finset.mem_insert_self v e)
        (hae.trans hw.symm) ▸ ha)
    · refine mem_sheetSurface.2 ⟨_, hsheet, insert v e, subset_rfl, Finset.insert_nonempty v e, ?_⟩
      rw [Finset.image_insert, hw, Finset.insert_eq]

/-- A sheet cut open is a surface with boundary. -/
theorem isCombinatorialManifoldWithBoundary_sheetSurface :
    (sheetSurface hS t₀).IsCombinatorialManifoldWithBoundary 2 := by
  classical
  refine ⟨finite_sheetSurface, fun w hw ↦ ?_⟩
  obtain ⟨t, ht, u, hu, -, hue⟩ := mem_sheetSurface.1 (mem_vertices.1 hw)
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (hue.symm ▸ Finset.mem_singleton_self w)
  have hvt := hu hv
  obtain ⟨⟨htf, ht3⟩, -⟩ := mem_sheet.1 ht
  set Γ := linkEdges hS.finite v
  set e₀ := t.erase v
  have he₀ : e₀ ∈ Γ := erase_mem_linkEdges _ htf ht3 hvt
  obtain ⟨n, hn⟩ := hS.link v (L.down_closed htf (Finset.singleton_subset_iff.2 hvt)
    (Finset.singleton_nonempty v))
  have hlink : ((sheetSurface hS t₀).link {cornerLift hS t₀ t v}).faces.Finite :=
    finite_sheetSurface.subset fun _ h ↦ h.1
  refine isCombinatorialSphere_or_ball_of_graph (K := L) (Z := linkArc hS v e₀) hlink
    (f := (sheetProj hS t₀).toContinuousLinearMap.toContinuousAffineMap)
    ⟨isPiecewiseAffineOn_continuousAffineMap _ _, bijOn_sheetProj_link ht hvt⟩ ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨-, hc, hf⟩ := (mem_linkEdges _).1 (mem_linkArc.1 he).1
    exact ⟨L.down_closed hf (Finset.subset_insert v e) (Finset.card_pos.1 (by omega)), hc⟩
  · exact ⟨e₀, mem_linkArc.2 ⟨he₀, .refl⟩⟩
  · intro a
    by_cases hb : a ∈ branchVertices Γ
    · refine le_of_le_of_eq (Finset.card_le_one.2 fun p hp q hq ↦ ?_) rfl |>.trans one_le_two
      obtain ⟨hp, hap⟩ := Finset.mem_filter.1 hp
      obtain ⟨hq, haq⟩ := Finset.mem_filter.1 hq
      have hn0 : n ≠ 0 := fun h0 ↦ by
        have := Finset.card_pos.2 ⟨a, hb⟩
        rw [hn.card_branch, h0] at this
        omega
      exact hn.eq_of_linked_at hn0 hb (mem_linkArc.1 hp).1 hap haq
        ((ArcLinked.symm (mem_linkArc.1 hp).2).trans (mem_linkArc.1 hq).2)
    · rcases ((linkArc hS v e₀).filter (a ∈ ·)).eq_empty_or_nonempty with h | ⟨p, hp⟩
      · simp [h]
      obtain ⟨hp, hap⟩ := Finset.mem_filter.1 hp
      refine (Finset.card_le_card (t := Γ.filter (a ∈ ·)) (Finset.filter_subset_filter _
        fun g hg ↦ (mem_linkArc.1 hg).1)).trans ?_
      exact (degree_eq_two_of_notMem_branch (mem_linkArc.1 hp).1 hap hb).le
  · have key : ∀ e, ArcLinked Γ e₀ e → e ∈ linkArc hS v e₀ →
        ∀ a ∈ e₀, ∀ b ∈ e, ReflTransGen (EdgeLinked (linkArc hS v e₀)) a b := by
      intro e harc
      induction harc with
      | refl => exact fun he a ha b hb ↦ .single ⟨e₀, he, ha, hb⟩
      | @tail p q hp hpq ih =>
        obtain ⟨hpΓ, -, y, hyp, hyq, -⟩ := hpq
        exact fun hq a ha b hb ↦
          (ih (mem_linkArc.2 ⟨hpΓ, hp⟩) a ha y hyp).tail ⟨q, hq, hyq, hb⟩
    intro e he e' he' a ha b hb
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (show 0 < e₀.card by
      rw [((mem_linkEdges _).1 he₀).2.1]; exact two_pos)
    exact (edgeLinked_symm (key e (mem_linkArc.1 he).2 he c hc a ha)).trans
      (key e' (mem_linkArc.1 he').2 he' c hc b hb)

omit [FiniteDimensional ℝ E] in
/-- An edge of the boundary is the copy of a singular edge. -/
theorem exists_singular_edge {s : Finset (SheetSpace hS t₀)}
    (hs : s ∈ ((sheetSurface hS t₀).boundary 2).faces) :
    ∃ t ∈ sheet hS t₀, ∃ e ∈ L.faces, e ⊆ t ∧ e.card = 2 ∧
      (trianglesAt hS.finite e).card = 3 ∧ s ⊆ e.image (cornerLift hS t₀ t) := by
  classical
  obtain ⟨-, r, hr, hsr, hr2, w, -, huniq⟩ := hs
  obtain ⟨t, ht, e, he, hne, rfl⟩ := mem_sheetSurface.1 hr
  obtain ⟨⟨htf, ht3⟩, -⟩ := mem_sheet.1 ht
  have he2 : e.card = 2 := by
    rwa [Finset.card_image_of_injOn ((injOn_cornerLift ht).mono (Finset.coe_subset.2 he))] at hr2
  have hef := L.down_closed htf he hne
  refine ⟨t, ht, e, hef, he, he2,
    (IsSpineComplex.card_trianglesAt hS.finite hS hef he2).resolve_left fun hd ↦ ?_, hsr⟩
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 he2
  have htd : t ∈ trianglesAt hS.finite {a, b} := (mem_trianglesAt _).2 ⟨⟨htf, ht3⟩, he⟩
  obtain ⟨t', ht', hne'⟩ := Finset.exists_mem_ne
    (show 1 < (trianglesAt hS.finite {a, b}).card by omega) t
  obtain ⟨⟨htf', ht3'⟩, he'⟩ := (mem_trianglesAt _).1 ht'
  have hsheet := mem_sheet_of_linked ht (.single ⟨_, hef, he2, hd, htd, ht'⟩) htf' ht3'
  have harc := arcLinked_of_card_two hS htd ht' hab.symm hd
  have himg : ({a, b} : Finset E).image (cornerLift hS t₀ t) =
      ({a, b} : Finset E).image (cornerLift hS t₀ t') :=
    Finset.image_congr fun x hx ↦ lift_eq_of_arcLinked htf ht3 htf' ht3' (he (by simp))
      (he' (by simp)) harc (he hx) (he' hx)
  have hbig : ∀ t₁ ∈ sheet hS t₀, ({a, b} : Finset E) ⊆ t₁ →
      ({a, b} : Finset E).image (cornerLift hS t₀ t) =
        ({a, b} : Finset E).image (cornerLift hS t₀ t₁) → t₁.image (cornerLift hS t₀ t₁) = w :=
    fun t₁ ht₁ hsub himg ↦ huniq _ ⟨mem_sheetSurface.2 ⟨t₁, ht₁, t₁, subset_rfl,
      Finset.card_pos.1 (by rw [(mem_sheet.1 ht₁).1.2]; omega), rfl⟩,
      himg ▸ Finset.image_subset_image hsub,
      by rw [Finset.card_image_of_injOn (injOn_cornerLift ht₁), (mem_sheet.1 ht₁).1.2]⟩
  refine hne' ?_
  rw [← image_sheetProj_image (hS := hS) (t₀ := t₀) hsheet subset_rfl, hbig t' hsheet he' himg,
    ← hbig t ht he rfl, image_sheetProj_image ht subset_rfl]

/-- The boundary consists of the points over the singular set. -/
theorem mem_boundary_sheetSurface_iff {y : SheetSpace hS t₀} (hy : y ∈ (sheetSurface hS t₀).space) :
    y ∈ ((sheetSurface hS t₀).boundary 2).space ↔
      sheetProj hS t₀ y ∈ singularSet hS.finite := by
  classical
  refine ⟨fun hb ↦ ?_, fun hz ↦ ?_⟩
  · obtain ⟨s, hs, hys⟩ := mem_space_iff.1 hb
    obtain ⟨t, ht, e, he, het, he2, hd, hse⟩ := exists_singular_edge hs
    exact mem_biUnion ⟨he, he2, hd⟩
      (eq_vertexMap_of_mem ht het (convexHull_mono (Finset.coe_subset.2 hse) hys)).1
  obtain ⟨s, hs, hys⟩ := mem_space_iff.1 hy
  obtain ⟨t, ht, u₀, hu₀, -, rfl⟩ := mem_sheetSurface.1 hs
  obtain ⟨hz', hyeq⟩ := eq_vertexMap_of_mem ht hu₀ hys
  obtain ⟨⟨htf, ht3⟩, -⟩ := mem_sheet.1 ht
  set z := sheetProj hS t₀ y
  have hzt := convexHull_mono (Finset.coe_subset.2 hu₀) hz'
  obtain ⟨u, hu, hzu⟩ := exists_face_mem_openFace L (L.convexHull_subset_space htf hzt)
  have hut := face_subset_of_mem hu htf hzu hzt
  obtain ⟨d, hd, hd2, hd3, hud⟩ := (mem_singularSet_openFace_iff hS.finite hu hzu).1 hz
  -- a triangle with the same copy of the face that has a singular edge around it
  obtain ⟨t₁, ht₁, d₁, hd₁, hut₁, hdt₁, hd₁3, hd₁2, hagree⟩ :
      ∃ t₁ ∈ sheet hS t₀, ∃ d₁ ∈ L.faces, u ⊆ d₁ ∧ d₁ ⊆ t₁ ∧
        (trianglesAt hS.finite d₁).card = 3 ∧ d₁.card = 2 ∧
          ∀ x ∈ u, cornerLift hS t₀ t₁ x = cornerLift hS t₀ t x := by
    have hu2 := (Finset.card_le_card hud).trans hd2.le
    have hupos := (L.nonempty_of_mem_faces hu).card_pos
    obtain h1 | h2 : u.card = 1 ∨ u.card = 2 := by omega
    swap
    · obtain rfl := Finset.eq_of_subset_of_card_le hud (by omega)
      exact ⟨t, ht, u, hd, subset_rfl, hut, hd3, hd2, fun _ _ ↦ rfl⟩
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h1
    have hvt : v ∈ t := Finset.singleton_subset_iff.1 hut
    obtain ⟨n, hn⟩ := hS.link v hu
    have hzv : z = v := by rwa [openFace_singleton, mem_singleton_iff] at hzu
    have hn0 : n ≠ 0 := (mem_singularSet_iff_ne_zero hS.finite hu hn).1 (hzv ▸ hz)
    have he₀ := erase_mem_linkEdges hS.finite htf ht3 hvt
    obtain ⟨a, b, -, hends⟩ := hn.ends hn0 _ he₀
    obtain ⟨hab, f, harc, haf⟩ := hends.ge (mem_insert a _)
    obtain ⟨hsheet, hw⟩ := insert_mem_sheet ht hvt
      (mem_linkArc.2 ⟨ArcLinked.mem harc he₀, harc⟩)
    obtain ⟨hav, hedge⟩ := pair_mem_faces_of_mem_link hS.finite (Finset.mem_filter.1 hab).1
    refine ⟨_, hsheet, {v, a}, hedge, by simp, Finset.insert_subset_insert v
      (Finset.singleton_subset_iff.2 haf), ?_, Finset.card_pair hav.symm, ?_⟩
    · exact (card_filter_linkEdges _ hav).symm.trans (hn.branch_three a hab)
    · simp only [Finset.mem_singleton, forall_eq]
      exact hw
  -- its copy is a boundary edge through the point
  obtain ⟨⟨htf₁, ht3₁⟩, -⟩ := mem_sheet.1 ht₁
  have hne₁ : d₁.Nonempty := Finset.card_pos.1 (by omega)
  have hzu' := openFace_subset_convexHull u hzu
  have hy₁ : y = vertexMap L (cornerLift hS t₀ t₁) z := by
    rw [hyeq, vertexMap_eq_sum hu hzu', vertexMap_eq_sum hu hzu']
    exact Finset.sum_congr rfl fun x hx ↦ by rw [hagree x hx]
  have hface : d₁.image (cornerLift hS t₀ t₁) ∈ (sheetSurface hS t₀).faces :=
    mem_sheetSurface.2 ⟨t₁, ht₁, d₁, hdt₁, hne₁, rfl⟩
  refine mem_space_iff.2 ⟨_, ⟨hface, _, hface, subset_rfl, ?_, t₁.image (cornerLift hS t₀ t₁),
    ⟨mem_sheetSurface.2 ⟨t₁, ht₁, t₁, subset_rfl, hne₁.mono hdt₁, rfl⟩,
      Finset.image_subset_image hdt₁,
      by rw [Finset.card_image_of_injOn (injOn_cornerLift ht₁), ht3₁]⟩, ?_⟩,
    hy₁ ▸ (vertexMap_mem ht₁ hdt₁ hne₁
      (convexHull_mono (Finset.coe_subset.2 hut₁) hzu')).1⟩
  · rwa [Finset.card_image_of_injOn ((injOn_cornerLift ht₁).mono (Finset.coe_subset.2 hdt₁))]
  rintro w ⟨hw, hdw, hw3⟩
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hd₁2
  have hat : a ∈ t₁ := hdt₁ (by simp)
  obtain ⟨t₂, ht₂, u₂, hu₂, hau₂, harc, rfl⟩ :=
    exists_of_mem_face hw ht₁ hat (hdw (Finset.mem_image_of_mem _ (by simp)))
  obtain ⟨⟨htf₂, ht3₂⟩, -⟩ := mem_sheet.1 ht₂
  obtain rfl : u₂ = t₂ := Finset.eq_of_subset_of_card_le hu₂ (by
    rw [ht3₂]; exact hw3.symm.le.trans Finset.card_image_le)
  have hbt₂ : b ∈ u₂ := by
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 (hdw (Finset.mem_image_of_mem _
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))))
    have := (cornerLift_eq_iff ht₂ hx ht₁ (hdt₁ (by simp))).1 hxe
    rwa [← show x = b from (Prod.ext_iff.1 this).1]
  obtain ⟨n, hn⟩ := hS.link a (L.down_closed htf₁ (Finset.singleton_subset_iff.2 hat)
    (Finset.singleton_nonempty a))
  have hbe : b ∈ t₁.erase a := Finset.mem_erase.2 ⟨hab.symm, hdt₁ (by simp)⟩
  have he₁ := erase_mem_linkEdges hS.finite htf₁ ht3₁ hat
  have hbb : b ∈ branchVertices (linkEdges hS.finite a) := Finset.mem_filter.2
    ⟨Finset.mem_biUnion.2 ⟨_, he₁, hbe⟩, by
      rw [card_filter_linkEdges _ hab.symm, hd₁3]; omega⟩
  have hn0 : n ≠ 0 := fun h0 ↦ by
    have := Finset.card_pos.2 ⟨b, hbb⟩
    rw [hn.card_branch, h0] at this
    omega
  have heq := hn.eq_of_linked_at hn0 hbb he₁ hbe (Finset.mem_erase.2 ⟨hab.symm, hbt₂⟩) harc
  obtain rfl : t₁ = u₂ := by
    rw [← Finset.insert_erase hat, heq, Finset.insert_erase hau₂]
  rfl

/-- The points off the boundary are carried injectively. -/
theorem injOn_sheetProj_diff_boundary :
    InjOn (sheetProj hS t₀)
      ((sheetSurface hS t₀).space \ ((sheetSurface hS t₀).boundary 2).space) := by
  intro y hy y' hy' he
  have hns : sheetProj hS t₀ y ∉ singularSet hS.finite := fun h ↦
    hy.2 ((mem_boundary_sheetSurface_iff hy.1).2 h)
  obtain ⟨s, hs, hys⟩ := mem_space_iff.1 hy.1
  obtain ⟨s', hs', hys'⟩ := mem_space_iff.1 hy'.1
  obtain ⟨t, ht, u, hu, -, rfl⟩ := mem_sheetSurface.1 hs
  obtain ⟨t', ht', u', hu', -, rfl⟩ := mem_sheetSurface.1 hs'
  obtain ⟨⟨htf, ht3⟩, -⟩ := mem_sheet.1 ht
  obtain ⟨⟨htf', ht3'⟩, -⟩ := mem_sheet.1 ht'
  have hzt := convexHull_mono (Finset.coe_subset.2 hu) (eq_vertexMap_of_mem ht hu hys).1
  have hzt' := convexHull_mono (Finset.coe_subset.2 hu') (eq_vertexMap_of_mem ht' hu' hys').1
  rw [← he] at hzt'
  obtain ⟨f, hf, hzf⟩ := exists_face_mem_openFace L (L.convexHull_subset_space htf hzt)
  obtain ⟨v, hv⟩ := L.nonempty_of_mem_faces hf
  have hft := face_subset_of_mem hf htf hzf hzt
  have hft' := face_subset_of_mem hf htf' hzf hzt'
  exact eq_of_arcLinked ht ht' (hft hv) (hft' hv)
    (arcLinked_of_notMem_singularSet hS hf hzf hns htf ht3 hft htf' ht3' hft' hv) hu hu' hys hys' he

end HandleCalculus.LineField

end
