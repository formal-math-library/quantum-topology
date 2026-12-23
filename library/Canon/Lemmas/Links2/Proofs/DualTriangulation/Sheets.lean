/-
The sheets of a triangulated simple polyhedron near its singular points.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.LocalKinds

/-!
# The sheets of a simple polyhedron near a singular point

Two sets lie on one sheet near a point when in every neighbourhood of the point a connected set of
surface points meets both.  This makes no mention of a triangulation.  In a triangulation the open
triangles at a singular point lie on one sheet exactly when they are chained by edges that lie in
two triangles.

## Main definitions and results

* `Published2.Links.DualTriangulation.OnSheet`: lying on one sheet near a point.
* `Published2.Links.DualTriangulation.cell`: an open face, in a space triangulated by a complex.
* `Published2.Links.DualTriangulation.onSheet_of_linked`,
  `Published2.Links.DualTriangulation.linked_of_onSheet`: open triangles on one sheet.
-/

noncomputable section

open Canon Canon.GluingSpines Filter Geometry Metric Set SpineModel SpinePointKinds Topology

namespace Published2.Links.DualTriangulation

section Sheets

variable {X : Type*} [TopologicalSpace X] {x : X} {A B : Set X}

/-- Near the point `x` the sets `A` and `B` lie on one sheet: in every neighbourhood a preconnected
set of surface points meets both. -/
def OnSheet (x : X) (A B : Set X) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ S ⊆ U, (∀ z ∈ S, IsSpinePointOfKind X disc z) ∧ IsPreconnected S ∧
    (S ∩ A).Nonempty ∧ (S ∩ B).Nonempty

/-- Lying on one sheet is symmetric. -/
theorem OnSheet.symm (h : OnSheet x A B) : OnSheet x B A := fun U hU =>
  (h U hU).imp fun _ ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h5, h4⟩

/-- Two sets lie on one sheet near the points of a closed set. -/
theorem isClosed_onSheet (A B : Set X) : IsClosed {x | OnSheet x A B} := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  obtain ⟨U, hU, hn⟩ : ∃ U ∈ 𝓝 x, ¬ ∃ S ⊆ U, (∀ z ∈ S, IsSpinePointOfKind X disc z) ∧
      IsPreconnected S ∧ (S ∩ A).Nonempty ∧ (S ∩ B).Nonempty := by
    simpa [OnSheet, not_forall] using hx
  filter_upwards [eventually_mem_nhds_iff.2 hU] with y hy h using hn (h U hy)

end Sheets

variable {X : Type*} [TopologicalSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : SimplicialComplex ℝ E} {θ : X ≃ₜ L.space} {x : X} {s t t' u : Finset E}

/-- The open face `s` of a complex that triangulates a space. -/
def cell (θ : X ≃ₜ L.space) (s : Finset E) : Set X :=
  {x | (θ x : E) ∈ openFace s}

/-- The triangulation is an embedding. -/
theorem isEmbedding_coe (θ : X ≃ₜ L.space) : IsEmbedding fun x => (θ x : E) :=
  IsEmbedding.subtypeVal.comp θ.isEmbedding

/-- Every point lies in an open face. -/
theorem exists_mem_cell (θ : X ≃ₜ L.space) (x : X) : ∃ s ∈ L.faces, x ∈ cell θ s :=
  exists_face_mem_openFace L (θ x).2

/-- The open face of a point is a face of the faces that contain it. -/
theorem subset_of_mem_cell (hs : s ∈ L.faces) (ht : t ∈ L.faces) (hx : x ∈ cell θ s)
    (hxt : (θ x : E) ∈ convexHull ℝ (t : Set E)) : s ⊆ t :=
  face_subset_of_mem hs ht hx hxt

/-- Preconnected sets of a complex are preconnected in the triangulated space. -/
theorem isPreconnected_preimage (θ : X ≃ₜ L.space) {S : Set E} (hS : IsPreconnected S)
    (hSL : S ⊆ L.space) : IsPreconnected ((fun x => (θ x : E)) ⁻¹' S) := by
  rwa [← (isEmbedding_coe θ).isInducing.isPreconnected_image,
    image_preimage_eq_of_subset fun y hy => ⟨θ.symm ⟨y, hSL hy⟩, by simp⟩]

/-- Open faces are connected in small neighbourhoods of each point. -/
theorem exists_isPreconnected_inter_cell (hs : s ∈ L.faces) (x : X) {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 x, IsOpen V ∧ V ⊆ U ∧ IsPreconnected (V ∩ cell θ s) := by
  have he := isEmbedding_coe θ
  rw [he.isInducing.nhds_eq_comap] at hU
  obtain ⟨W, hW, hWU⟩ := hU
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 hW
  refine ⟨(fun x => (θ x : E)) ⁻¹' ball (θ x) r, he.continuous.continuousAt (ball_mem_nhds _ hr),
    isOpen_ball.preimage he.continuous, (preimage_mono hrW).trans hWU, ?_⟩
  exact isPreconnected_preimage θ
    ((convex_ball (θ x : E) r).inter (convex_openFace s)).isPreconnected
    (inter_subset_right.trans (openFace_subset_space hs))

/-- Lying on one sheet is transitive through an open face of surface points. -/
theorem OnSheet.trans {A C : Set X} (h : OnSheet x A (cell θ s)) (h' : OnSheet x (cell θ s) C)
    (hs : s ∈ L.faces) (hd : ∀ z ∈ cell θ s, IsSpinePointOfKind X disc z) : OnSheet x A C :=
  fun U hU => by
  obtain ⟨V, hV, -, hVU, hVs⟩ := exists_isPreconnected_inter_cell (θ := θ) hs x hU
  obtain ⟨S, hS, hSd, hSc, ⟨a, haS, ha⟩, b, hbS, hb⟩ := h V hV
  obtain ⟨T, hT, hTd, hTc, ⟨b', hbT, hb'⟩, c, hcT, hc⟩ := h' V hV
  refine ⟨S ∪ V ∩ cell θ s ∪ T, ?_, ?_, ?_, ⟨a, .inl (.inl haS), ha⟩, c, .inr hcT, hc⟩
  · exact union_subset (union_subset (hS.trans hVU) (inter_subset_left.trans hVU)) (hT.trans hVU)
  · rintro z ((hz | hz) | hz)
    exacts [hSd z hz, hd z hz.2, hTd z hz]
  · exact .union b' (.inr ⟨hT hbT, hb'⟩) hbT (.union b hbS ⟨hS hbS, hb⟩ hSc hVs) hTc

/-- The points of a face are in the closure of the open face. -/
theorem mem_closure_cell (hs : s ∈ L.faces) (hx : (θ x : E) ∈ convexHull ℝ (s : Set E)) :
    x ∈ closure (cell θ s) := by
  refine mem_closure_iff_nhds.2 fun U hU => ?_
  rw [(isEmbedding_coe θ).isInducing.nhds_eq_comap] at hU
  obtain ⟨W, hW, hWU⟩ := hU
  obtain ⟨V, hVW, hV, hxV⟩ := _root_.mem_nhds_iff.1 hW
  obtain ⟨y, hy, hyV⟩ := exists_mem_openFace_inter hx hV hxV
  exact ⟨θ.symm ⟨y, openFace_subset_space hs hy⟩, hWU (by simpa using hVW hyV), by simpa [cell]⟩

/-- Near a point there are only the open faces at it. -/
theorem eventually_cell (hL : L.faces.Finite) (hs : s ∈ L.faces) (hx : x ∈ cell θ s) :
    ∀ᶠ z in 𝓝 x, ∃ u ∈ L.faces, s ⊆ u ∧ z ∈ cell θ u := by
  obtain ⟨U, hU, hxU, h⟩ := exists_star_nhds hL hs hx
  filter_upwards [(isEmbedding_coe θ).continuous.continuousAt (hU.mem_nhds hxU)] with z hz
  exact h _ ⟨(θ z).2, hz⟩

/-- A face with points on a sheet at `x` contains the face of `x`. -/
theorem subset_of_onSheet (hL : L.faces.Finite) (hs : s ∈ L.faces) (hx : x ∈ cell θ s)
    (ht : t ∈ L.faces) {B : Set X} (ho : OnSheet x (cell θ t) B) : s ⊆ t := by
  obtain ⟨S, hS, -, -, ⟨a, haS, ha⟩, -⟩ := ho _ (eventually_cell hL hs hx)
  obtain ⟨u, hu, hsu, hau⟩ := hS haS
  rwa [← face_eq_of_mem_openFace hu ht hau ha]

variable [DecidableEq E] (hL : L.faces.Finite)

/-- Two triangles at the face `s` that meet in an edge at `s` which is in no third triangle. -/
def SheetStep (hL : L.faces.Finite) (s t t' : Finset E) : Prop :=
  ∃ u ∈ L.faces, s ⊆ u ∧ u.card = 2 ∧ (trianglesAt hL u).card = 2 ∧ t ∈ trianglesAt hL u ∧
    t' ∈ trianglesAt hL u

/-- Chains of steps run both ways. -/
theorem sheetLinked_symm (ht : Relation.ReflTransGen (SheetStep hL s) t t') :
    Relation.ReflTransGen (SheetStep hL s) t' t := by
  induction ht with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨u, hu, hsu, huc, hd, h1, h2⟩ := hstep
    exact ih.head ⟨u, hu, hsu, huc, hd, h2, h1⟩

variable [FiniteDimensional ℝ E] (h : IsSimpleSpine L.space)
include hL h

omit [DecidableEq E] in
/-- The points of open triangles are surface points. -/
theorem disc_of_mem_cell (ht : t ∈ L.faces) (htc : t.card = 3) (hx : x ∈ cell θ t) :
    IsSpinePointOfKind X disc x := by
  have := h.2.2.1
  exact (kind_openEmbedding_iff θ.isOpenEmbedding isConeModel_disc x).1
    (disc_of_mem_triangle hL h ht htc hx)

omit [DecidableEq E] [FiniteDimensional ℝ E] in
/-- Open triangles are open. -/
theorem isOpen_cell (ht : t ∈ L.faces) (htc : t.card = 3) : IsOpen (cell θ t) := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  filter_upwards [eventually_cell hL ht hx] with z ⟨u, hu, htu, hz⟩
  rwa [← Finset.eq_of_subset_of_card_le htu ((card_le_three h hu).trans htc.ge)] at hz

/-- The points of an open edge are surface points when it lies in two triangles, and lie on a
triple line when it lies in three. -/
theorem cell_kinds (hu : u ∈ L.faces) (huc : u.card = 2) (hx : x ∈ cell θ u) :
    (trianglesAt hL u).card = 2 ∧ IsSpinePointOfKind X disc x ∨
      (trianglesAt hL u).card = 3 ∧ IsSpinePointOfKind X tripleLine x := by
  have := h.2.2.1
  exact (edge_kinds hL h hu huc hx).imp
    (And.imp_right (kind_openEmbedding_iff θ.isOpenEmbedding isConeModel_disc x).1)
    (And.imp_right (kind_openEmbedding_iff θ.isOpenEmbedding
      TetrahedralCone.isConeModel_tripleLine x).1)

/-- An open triangle and an open edge of it in two triangles lie on one sheet near the points of the
edge. -/
theorem onSheet_of_subset (ht : t ∈ L.faces) (htc : t.card = 3) (hu : u ∈ L.faces)
    (huc : u.card = 2) (hd : (trianglesAt hL u).card = 2) (hut : u ⊆ t)
    (hx : (θ x : E) ∈ convexHull ℝ (u : Set E)) : OnSheet x (cell θ t) (cell θ u) := fun U hU => by
  obtain ⟨V, hV, hVo, hVU, hc⟩ := exists_isPreconnected_inter_cell (θ := θ) ht x hU
  have hxt := convexHull_mono (Finset.coe_subset.2 hut) hx
  obtain ⟨a, haV, ha⟩ := mem_closure_iff_nhds.1 (mem_closure_cell ht hxt) V hV
  obtain ⟨b, hbV, hb⟩ := mem_closure_iff_nhds.1 (mem_closure_cell hu hx) V hV
  refine ⟨V ∩ (cell θ t ∪ cell θ u), inter_subset_left.trans hVU, ?_, ?_, ⟨a, ⟨haV, .inl ha⟩, ha⟩,
    b, ⟨hbV, .inr hb⟩, hb⟩
  · rintro z ⟨-, hz | hz⟩
    · exact disc_of_mem_cell hL h ht htc hz
    · exact ((cell_kinds hL h hu huc hz).resolve_right fun h' => by omega).2
  · refine hc.subset_closure (inter_subset_inter_right V subset_union_left) ?_
    rintro z ⟨hzV, hz | hz⟩
    · exact subset_closure ⟨hzV, hz⟩
    · exact hVo.inter_closure ⟨hzV, mem_closure_cell ht
        (convexHull_mono (Finset.coe_subset.2 hut) (openFace_subset_convexHull u hz))⟩

/-- **Chained triangles lie on one sheet.** -/
theorem onSheet_of_linked (ht : t ∈ L.faces) (htc : t.card = 3) (hst : s ⊆ t)
    (hx : x ∈ cell θ s) (hl : Relation.ReflTransGen (SheetStep hL s) t t') :
    OnSheet x (cell θ t) (cell θ t') := by
  have hxs := openFace_subset_convexHull s hx
  induction hl with
  | refl =>
    intro U hU
    obtain ⟨a, haU, ha⟩ := mem_closure_iff_nhds.1
      (mem_closure_cell ht (convexHull_mono (Finset.coe_subset.2 hst) hxs)) U hU
    exact ⟨{a}, singleton_subset_iff.2 haU, fun z hz => disc_of_mem_cell hL h ht htc (hz ▸ ha),
      isPreconnected_singleton, ⟨a, rfl, ha⟩, a, rfl, ha⟩
  | tail _ hstep ih =>
    obtain ⟨u, hu, hsu, huc, hd, h1, h2⟩ := hstep
    obtain ⟨⟨h1f, h1c⟩, h1u⟩ := (mem_trianglesAt hL).1 h1
    obtain ⟨⟨h2f, h2c⟩, h2u⟩ := (mem_trianglesAt hL).1 h2
    have hxu := convexHull_mono (Finset.coe_subset.2 hsu) hxs
    exact (ih.trans (onSheet_of_subset hL h h1f h1c hu huc hd h1u hxu) h1f fun z =>
      disc_of_mem_cell hL h h1f h1c).trans
      (onSheet_of_subset hL h h2f h2c hu huc hd h2u hxu).symm hu fun z hz =>
      ((cell_kinds hL h hu huc hz).resolve_right fun h' => by omega).2

/-- **Triangles on one sheet are chained**, near a singular point. -/
theorem linked_of_onSheet (hs : s ∈ L.faces) (hx : x ∈ cell θ s)
    (hd : ¬ IsSpinePointOfKind X disc x) (ht : t ∈ L.faces) (htc : t.card = 3) (ht' : t' ∈ L.faces)
    (ht'c : t'.card = 3) (ho : OnSheet x (cell θ t) (cell θ t')) :
    Relation.ReflTransGen (SheetStep hL s) t t' := by
  obtain ⟨S, hS, hSd, hSc, ⟨a, haS, ha⟩, b, hbS, hb⟩ := ho _ (eventually_cell hL hs hx)
  refine hSc.induction₂ (fun z w => ∀ t ∈ L.faces, t.card = 3 → (θ z : E) ∈ convexHull ℝ t →
      ∀ t' ∈ L.faces, t'.card = 3 → (θ w : E) ∈ convexHull ℝ t' →
      Relation.ReflTransGen (SheetStep hL s) t t') (fun z hz => ?_) (fun z w v _ hw _ h1 h2 => ?_)
    (fun z w _ _ h1 t ht htc hwt t' ht' ht'c hzt' =>
      sheetLinked_symm hL (h1 t' ht' ht'c hzt' t ht htc hwt)) haS hbS t ht htc
    (openFace_subset_convexHull t ha) t' ht' ht'c (openFace_subset_convexHull t' hb)
  · obtain ⟨u, hu, hsu, hzu⟩ := hS hz
    refine nhdsWithin_le_nhds ?_
    filter_upwards [eventually_cell hL hu hzu] with w ⟨v, hv, huv, hwv⟩ t ht htc hzt t' ht' ht'c hwt
    have hut := subset_of_mem_cell hu ht hzu hzt
    have hut' := huv.trans (subset_of_mem_cell hv ht' hwv hwt)
    have hle := card_le_three h hu
    have hpos := (L.nonempty_of_mem_faces hu).card_pos
    obtain h1 | h2 | h3 : u.card = 1 ∨ u.card = 2 ∨ u.card = 3 := by omega
    · -- a vertex would be the singular point itself
      obtain ⟨q, rfl⟩ := Finset.card_eq_one.1 h1
      obtain rfl : s = {q} := (Finset.subset_singleton_iff.1 hsu).resolve_left
        (L.nonempty_of_mem_faces hs).ne_empty
      have h1 : x = z := θ.injective (Subtype.ext (by
        have h1 : (θ x : E) = q := by simpa [cell, openFace_singleton] using hx
        have h2 : (θ z : E) = q := by simpa [cell, openFace_singleton] using hzu
        rw [h1, h2]))
      exact absurd (h1 ▸ hSd z hz) hd
    · refine .single ⟨u, hu, hsu, h2, ?_, (mem_trianglesAt hL).2 ⟨⟨ht, htc⟩, hut⟩,
        (mem_trianglesAt hL).2 ⟨⟨ht', ht'c⟩, hut'⟩⟩
      refine ((cell_kinds hL h hu h2 hzu).resolve_right fun h' => ?_).1
      have : T2Space X := θ.isEmbedding.t2Space
      exact not_disc_of_tripleLine h'.2 (hSd z hz)
    · rw [← Finset.eq_of_subset_of_card_le hut (htc.trans h3.symm).le,
        ← Finset.eq_of_subset_of_card_le hut' (ht'c.trans h3.symm).le]
  · obtain ⟨u, hu, hwu⟩ := exists_mem_cell θ w
    obtain ⟨r, hr, hur, hrc⟩ := exists_triangle_superset hL h hu
    intro t ht htc hzt t' ht' ht'c hvt'
    have hwr := convexHull_mono (Finset.coe_subset.2 hur) (openFace_subset_convexHull u hwu)
    exact (h1 t ht htc hzt r hr hrc hwr).trans (h2 r hr hrc hwr t' ht' ht'c hvt')

end Published2.Links.DualTriangulation
