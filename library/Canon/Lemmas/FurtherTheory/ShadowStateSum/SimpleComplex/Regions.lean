/-
The regions of a triangulated simple polyhedron and the corners of its triangles.
-/
import Canon.Lemmas.FurtherTheory.ShadowStateSum.SimpleComplex.Faces

/-!
# Triangles and regions

Two triangles of a triangulated simple polyhedron lie in one region if and only if one reaches the
other by crossing edges that are not singular.

## Main results

* `FurtherTheory.SimpleComplex.centroid_mem_discPoints`: triangles lie in regions.
* `FurtherTheory.SimpleComplex.regionAt_centroid_eq`: triangles in one corner lie in one region.
* `FurtherTheory.SimpleComplex.reflTransGen_sameCorner`: corners link the triangles of a region.
-/

noncomputable section

open Set Topology Filter Geometry Geometry.SimplicialComplex Relation

namespace FurtherTheory.SimpleComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} {s t : Finset E} {u x y : E} (hT : T.faces.Finite)
  (hX : IsClosedPLSimplePolyhedron T.space)
include hT hX

/-- The barycentre of a triangle is a disc point. -/
theorem centroid_mem_discPoints (ht : t ∈ T.faces) (h3 : t.card = 3) :
    t.centroid ℝ id ∈ discPoints T.space :=
  mem_discPoints_of_card hT hX (support_weights_centroid ht).1
    (by rw [(support_weights_centroid ht).2, h3])

/-- The regions of a triangle and of an edge of it that is not singular. -/
theorem regionAt_centroid_pair (ht : t ∈ T.faces) (h3 : t.card = 3) (hux : u ≠ x)
    (hsub : {u, x} ⊆ t) (hn : ¬T.IsSingularEdge u x) : regionAt T.space (t.centroid ℝ id) =
      regionAt T.space (({u, x} : Finset E).centroid ℝ id) := by
  have he := T.down_closed ht hsub (by simp)
  obtain ⟨hc, hcs⟩ := support_weights_centroid ht
  obtain ⟨hm, hms⟩ := support_weights_centroid he
  refine connectedComponentIn_eq ((convex_segment _ _).isPreconnected.subset_connectedComponentIn
    (left_mem_segment ℝ _ _) ?_ (right_mem_segment ℝ _ _))
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : b = 1 := by linarith
    rw [zero_smul, one_smul, zero_add]
    exact (mem_discPoints_iff_of_support hT hX hm hux hms).2 hn
  · obtain ⟨h, h1, h2⟩ :=
      support_weights_combination ht hc hm hcs.subset (hms.subset.trans hsub) ha hb hab
    rw [hcs] at h1
    exact mem_discPoints_of_card hT hX h (by rw [← h1.antisymm h2, h3])

/-- **Triangles in one corner lie in one region.** -/
theorem regionAt_centroid_eq (h : T.SameCorner u s t) :
    regionAt T.space (s.centroid ℝ id) = regionAt T.space (t.centroid ℝ id) := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨hs, ht, hs3, ht3, z, hst, huz, hn⟩ := h
    rw [ih, regionAt_centroid_pair hT hX hs hs3 huz (hst ▸ Finset.inter_subset_left) hn,
      regionAt_centroid_pair hT hX ht ht3 huz (hst ▸ Finset.inter_subset_right) hn]

/-- Triangles that meet a connected set are linked, if those at each of its points are. -/
theorem linked_of_isPreconnected {S : Set E} (hS : IsPreconnected S) (hST : S ⊆ T.space)
    {r : Finset E → Finset E → Prop} (htr : ∀ a b c, r a b → r b c → r a c)
    (h : ∀ y ∈ S, ∀ a ∈ T.faces, ∀ b ∈ T.faces, a.card = 3 → b.card = 3 →
      (weights T y).support ⊆ a → (weights T y).support ⊆ b → r a b)
    (hs : s ∈ T.faces) (hs3 : s.card = 3) (ht : t ∈ T.faces) (ht3 : t.card = 3)
    (hxS : x ∈ S) (hxs : (weights T x).support ⊆ s) (hyS : y ∈ S)
    (hyt : (weights T y).support ⊆ t) : r s t := by
  by_contra hn
  have hcl : ∀ P : Finset E → Prop,
      IsClosed (⋃ a ∈ {a ∈ T.faces | a.card = 3 ∧ P a}, convexHull ℝ (a : Set E)) := fun P =>
    (hT.subset fun _ ha => ha.1).isClosed_biUnion fun a _ =>
      (a.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hmem : ∀ z ∈ S, ∀ a ∈ T.faces, z ∈ convexHull ℝ (a : Set E) ↔ (weights T z).support ⊆ a :=
    fun z hz a ha => mem_convexHull_iff ha (hST hz)
  obtain ⟨z, hz, hza, hzb⟩ := isPreconnected_closed_iff.1 hS _ _ (hcl (r s)) (hcl fun a => ¬r s a)
    (fun z hz => by
      obtain ⟨a, ha, ha3, hza⟩ := exists_triangle hT hX (weights_spec (hST hz)).2.2.1
      by_cases hr : r s a
      exacts [.inl (mem_biUnion ⟨ha, ha3, hr⟩ ((hmem z hz a ha).2 hza)),
        .inr (mem_biUnion ⟨ha, ha3, hr⟩ ((hmem z hz a ha).2 hza))])
    ⟨x, hxS, mem_biUnion ⟨hs, hs3, h x hxS s hs s hs hs3 hs3 hxs hxs⟩ ((hmem x hxS s hs).2 hxs)⟩
    ⟨y, hyS, mem_biUnion ⟨ht, ht3, hn⟩ ((hmem y hyS t ht).2 hyt)⟩
  obtain ⟨a, ⟨ha, ha3, hsa⟩, hza⟩ := mem_iUnion₂.1 hza
  obtain ⟨b, ⟨hb, hb3, hsb⟩, hzb⟩ := mem_iUnion₂.1 hzb
  exact hsb (htr _ _ _ hsa
    (h z hz a ha b hb ha3 hb3 ((hmem z hz a ha).1 hza) ((hmem z hz b hb).1 hzb)))

/-- Triangles at a disc point that is not a vertex lie in one corner. -/
theorem sameCorner_of_mem_discPoints (hx : x ∈ discPoints T.space) (hu : u ∈ (weights T x).support)
    (h2 : 1 < (weights T x).support.card) (hs : s ∈ T.faces) (ht : t ∈ T.faces) (hs3 : s.card = 3)
    (ht3 : t.card = 3) (hxs : (weights T x).support ⊆ s) (hxt : (weights T x).support ⊆ t) :
    T.SameCorner u s t := by
  rcases eq_or_ne s t with rfl | hst
  · exact .refl
  have hsub := Finset.subset_inter hxs hxt
  have hlt : (s ∩ t).card < 3 := by
    refine lt_of_le_of_ne (hs3 ▸ Finset.card_le_card Finset.inter_subset_left) fun h => hst ?_
    have h1 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := s) (s₂ := t))
      (by omega)
    have h2 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := s) (s₂ := t))
      (by omega)
    exact h1.symm.trans h2
  have he := Finset.eq_of_subset_of_card_le hsub (by omega)
  obtain ⟨z, hz, hzu⟩ := Finset.exists_mem_ne h2 u
  have hS : (weights T x).support = {u, z} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset hu
      (Finset.singleton_subset_iff.2 hz)) ?_).symm
    rw [Finset.card_pair hzu.symm, he]
    omega
  exact .single ⟨hs, ht, hs3, ht3, z, he.symm.trans hS, hzu.symm,
    (mem_discPoints_iff_of_support hT hX hx.1 hzu.symm hS).1 hx⟩

/-- Triangles at a disc point lie in one corner. -/
theorem exists_sameCorner (hx : x ∈ discPoints T.space) (hs : s ∈ T.faces) (ht : t ∈ T.faces)
    (hs3 : s.card = 3) (ht3 : t.card = 3) (hxs : (weights T x).support ⊆ s)
    (hxt : (weights T x).support ⊆ t) : ∃ u, T.SameCorner u s t := by
  obtain ⟨u, hu⟩ := T.nonempty_of_mem_faces (weights_spec hx.1).2.2.1
  refine ⟨u, ?_⟩
  by_cases h2 : 1 < (weights T x).support.card
  · exact sameCorner_of_mem_discPoints hT hX hx hu h2 hs ht hs3 ht3 hxs hxt
  -- a vertex does not cut its neighbourhoods, which consist of disc points
  have key : ∀ z ∈ T.space, u ∈ (weights T z).support → ¬1 < (weights T z).support.card → z = u :=
    fun z hz hu h => eq_of_support_subset hz (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.2 hu) (by simpa using h)).symm.subset
  obtain rfl := key x hx.1 hu h2
  obtain ⟨V, hV, -, -, -, hVd⟩ := exists_nhds_kind_disc hx.2
  obtain ⟨N, hN, hNU, hNx⟩ := exists_punctured hx
    (inter_mem hV (eventually_support_subset hT hx.1))
  have hseg : ∀ a ∈ T.faces, a.card = 3 → x ∈ a → ∃ z ∈ N \ {x}, (weights T z).support ⊆ a := by
    intro a ha ha3 hua
    obtain ⟨hc, hca⟩ := support_weights_centroid ha
    have hxa := (mem_convexHull_iff ha hx.1).1 (subset_convexHull ℝ _ hua)
    have hd : ∀ d ∈ Ioo (0 : ℝ) 1, x + d • (a.centroid ℝ id - x) ∈ T.space ∧
        a ⊆ (weights T (x + d • (a.centroid ℝ id - x))).support ∧
          (weights T (x + d • (a.centroid ℝ id - x))).support ⊆ a := fun d hd => by
      have := support_weights_combination ha hc hx.1 hca.subset hxa hd.1 (by linarith [hd.2])
        (by ring : d + (1 - d) = 1)
      rwa [hca, show d • a.centroid ℝ id + (1 - d) • x = x + d • (a.centroid ℝ id - x) by module]
        at this
    obtain ⟨d, hd', hdN⟩ := exists_segment_mem hN fun d h => (hd d h).1
    refine ⟨_, ⟨hdN, fun h => h2 ?_⟩, (hd d hd').2.2⟩
    have := Finset.card_le_card (hd d hd').2.1
    rw [show x + d • (a.centroid ℝ id - x) = x from h] at this
    omega
  obtain ⟨p, hp, hps⟩ := hseg s hs hs3 (hxs hu)
  obtain ⟨q, hq, hqt⟩ := hseg t ht ht3 (hxt hu)
  refine linked_of_isPreconnected hT hX hNx (fun z hz => (hNU hz.1).1) (fun _ _ _ => .trans)
    (fun z hz a ha b hb ha3 hb3 hza hzb => ?_) hs hs3 ht ht3 hp hps hq hqt
  have hz' := hNU hz.1
  have huz : x ∈ (weights T z).support := hz'.2.2 hu
  refine sameCorner_of_mem_discPoints hT hX ⟨hz'.1, hVd z hz'.2.1⟩ huz ?_ ha hb ha3 hb3 hza hzb
  exact by_contra fun hc => hz.2 (key z hz'.1 huz hc)

/-- **Triangles in one region are linked by corners.** -/
theorem reflTransGen_sameCorner (hs : s ∈ T.faces) (ht : t ∈ T.faces) (hs3 : s.card = 3)
    (ht3 : t.card = 3)
    (h : regionAt T.space (s.centroid ℝ id) = regionAt T.space (t.centroid ℝ id)) :
    ReflTransGen (fun s t => ∃ u, T.SameCorner u s t) s t := by
  have hcs := centroid_mem_discPoints hT hX hs hs3
  have hct := centroid_mem_discPoints hT hX ht ht3
  have hsub : regionAt T.space (s.centroid ℝ id) ⊆ discPoints T.space :=
    connectedComponentIn_subset _ _
  exact linked_of_isPreconnected hT hX isPreconnected_connectedComponentIn
    (fun z hz => (hsub hz).1) (fun _ _ _ => .trans)
    (fun z hz a ha b hb ha3 hb3 hza hzb =>
      .single (exists_sameCorner hT hX (hsub hz) ha hb ha3 hb3 hza hzb)) hs hs3 ht ht3
    (mem_connectedComponentIn hcs) (support_weights_centroid hs).2.subset
    (h.symm.subset (mem_connectedComponentIn hct)) (support_weights_centroid ht).2.subset

end FurtherTheory.SimpleComplex
