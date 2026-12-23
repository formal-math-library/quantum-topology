import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.Flag
import Canon.Lemmas.Links3.Convex.Flag

/-!
# The faces of a hyperbolic polyhedron

The proofs on hyperbolic polyhedra describe a convex polyhedron in the projective model by
covectors, and its vertices, edges and facets by the covectors that are tight there. These are the
official faces of dimension zero, one and two.
-/

open LowDimensionalTopology LowDimensionalTopology.Polyhedron Set
open scoped RealInnerProductSpace

namespace Published3.Links.PolyhedronFaces

variable {A : Set E3} {p : E3}

/-- A vector is orthogonal to the span of the tight covectors when it is orthogonal to each. -/
theorem mem_orthogonal_iff {y : E3} :
    y ∈ (Submodule.span ℝ (active A p))ᗮ ↔ ∀ a ∈ active A p, ⟪a, y⟫ = 0 := by
  refine ⟨fun hy a ha => (Submodule.mem_orthogonal _ _).1 hy a (Submodule.subset_span ha),
    fun hy => (Submodule.mem_orthogonal _ _).2 fun u hu => ?_⟩
  induction hu using Submodule.span_induction with
  | mem u hu => exact hy u hu
  | zero => exact inner_zero_left y
  | add u w _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
  | smul r u _ h1 => rw [real_inner_smul_left, h1, mul_zero]

/-- A point lies on its own face. -/
theorem self_mem_face (hp : p ∈ body A) : p ∈ face A p :=
  ⟨hp, subset_rfl⟩

/-- The directions of a face are those orthogonal to the tight covectors. -/
theorem vectorSpan_face (h : IsPolyhedron A) (hp : p ∈ body A) :
    vectorSpan ℝ (face A p) = (Submodule.span ℝ (active A p))ᗮ := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun y hy => ?_
  · rintro _ ⟨q, hq, q', hq', rfl⟩
    refine mem_orthogonal_iff.2 fun a ha => ?_
    change ⟪a, q - q'⟫ = 0
    rw [inner_sub_right, (hq.2 ha).2, (hq'.2 ha).2, sub_self]
  · rw [mem_orthogonal_iff] at hy
    obtain ⟨δ, hδ, hm⟩ := h.exists_move hp fun a ha => (hy a ha).le
    obtain ⟨h1, h2⟩ := hm (δ / 2) ⟨by linarith, by linarith⟩
    have hq : p + (δ / 2) • y ∈ face A p := ⟨h1, fun a ha => h2.symm ▸ ⟨ha, hy a ha⟩⟩
    have h3 := vsub_mem_vectorSpan ℝ hq (self_mem_face hp)
    rw [vsub_eq_sub, add_sub_cancel_left] at h3
    exact (Submodule.smul_mem_iff _ (by linarith : δ / 2 ≠ 0)).1 h3

/-- The sum of the tight covectors exposes the face of a point. -/
theorem isExposed_face (h : IsPolyhedron A) (hp : p ∈ body A) :
    IsExposed ℝ (body A) (face A p) := fun _ => by
  set s := (h.finite_active hp.1).toFinset
  have hs : ∀ a, a ∈ s ↔ a ∈ active A p := fun a => Finite.mem_toFinset _
  have hl : ∀ q, (∑ a ∈ s, innerSL ℝ a) q = ∑ a ∈ s, ⟪a, q⟫ := fun q => by simp
  have hle : ∀ q ∈ body A, ∑ a ∈ s, ⟪a, q⟫ ≤ ∑ a ∈ s, (1 : ℝ) := fun q hq =>
    Finset.sum_le_sum fun a ha => hq.2 a ((hs a).1 ha).1
  refine ⟨∑ a ∈ s, innerSL ℝ a, Set.ext fun q => and_congr_right fun hq => ?_⟩
  simp only [hl]
  have hp1 : ∑ a ∈ s, ⟪a, p⟫ = ∑ a ∈ s, (1 : ℝ) :=
    Finset.sum_congr rfl fun a ha => ((hs a).1 ha).2
  have hiff : active A p ⊆ active A q ↔ ∑ a ∈ s, ⟪a, q⟫ = ∑ a ∈ s, (1 : ℝ) := by
    rw [Finset.sum_eq_sum_iff_of_le fun a ha => hq.2 a ((hs a).1 ha).1]
    exact ⟨fun hpq a ha => (hpq ((hs a).1 ha)).2, fun he a ha => ⟨ha.1, he a ((hs a).2 ha)⟩⟩
  rw [hiff]
  exact ⟨fun he y hy => (hle y hy).trans he.ge,
    fun hmax => le_antisymm (hle q hq) (hp1 ▸ hmax p hp)⟩

/-- Every exposed subset of the polyhedron is the face of one of its points. -/
theorem exists_eq_face (h : IsPolyhedron A) {F : Set E3} (hF : F.Nonempty)
    (hFA : IsExposed ℝ (body A) F) : ∃ p ∈ F, F = face A p := by
  obtain ⟨p, hp, hmin⟩ := WellFounded.has_min (measure fun p => (active A p).ncard).wf F hF
  have hpA := hFA.subset hp
  refine ⟨p, hp, Set.Subset.antisymm (fun q hq => ⟨hFA.subset hq, ?_⟩) fun q hq => ?_⟩
  · have hsub := active_combo_subset hpA (hFA.subset hq) (A := A) (α := 1 / 2) (β := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    have hm := hFA.convex (convex_body A) hp hq (a := 1 / 2) (b := 1 / 2) (by norm_num)
      (by norm_num) (by norm_num)
    rw [← Set.eq_of_subset_of_ncard_le (hsub.trans inter_subset_left) (not_lt.1 (hmin _ hm))
      (h.finite_active hpA.1)]
    exact hsub.trans inter_subset_right
  · obtain ⟨δ, hδ, hmove⟩ := h.exists_move hpA (y := p - q) fun a ha => by
      rw [inner_sub_right, ha.2, (hq.2 ha).2, sub_self]
    refine hFA.isExtreme.left_mem_of_mem_openSegment hq.1
      (hmove (δ / 2) ⟨by linarith, by linarith⟩).1 hp
      ⟨δ / 2 / (1 + δ / 2), 1 / (1 + δ / 2), by positivity, by positivity, by field_simp; ring, ?_⟩
    have h1 : 1 / (1 + δ / 2) * (1 + δ / 2) = 1 := by field_simp
    linear_combination (norm := module) h1 • p

/-- **The faces of dimension `k`** are the faces of the points at which the tight covectors span a
space of dimension `3 - k`. -/
theorem isFace_iff (h : IsPolyhedron A) {k : ℕ} {F : Set E3} :
    IsFace (body A) k F ↔ ∃ p ∈ body A, F = face A p ∧
      Module.finrank ℝ (Submodule.span ℝ (active A p)) + k = 3 := by
  have hr : ∀ p, Module.rank ℝ (Submodule.span ℝ (active A p))ᗮ = k ↔
      Module.finrank ℝ (Submodule.span ℝ (active A p)) + k = 3 := fun p => by
    have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (active A p))
    rw [finrank_euclideanSpace_fin] at h1
    rw [← Module.finrank_eq_rank, Nat.cast_inj]
    omega
  constructor
  · rintro ⟨hne, hexp, hk⟩
    obtain ⟨p, hp, rfl⟩ := exists_eq_face h hne hexp
    exact ⟨p, hp.1, rfl, (hr p).1 (vectorSpan_face h hp.1 ▸ hk)⟩
  · rintro ⟨p, hp, rfl, hk⟩
    exact ⟨⟨p, self_mem_face hp⟩, isExposed_face h hp, vectorSpan_face h hp ▸ (hr p).2 hk⟩

/-- The tight covectors span the space exactly at the vertices. -/
theorem finrank_eq_three_iff (hp : p ∈ body A) :
    Module.finrank ℝ (Submodule.span ℝ (active A p)) = 3 ↔ IsVertex A p := by
  have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (active A p))
  rw [finrank_euclideanSpace_fin] at h1
  have h2 : Module.finrank ℝ (Submodule.span ℝ (active A p)) = 3 ↔
      Module.finrank ℝ (Submodule.span ℝ (active A p))ᗮ = 0 := by omega
  rw [h2, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
  simp only [mem_orthogonal_iff]
  refine ⟨fun h => ⟨⟨hp, ?_⟩, h⟩, fun h => h.2⟩
  by_contra hne
  obtain ⟨y, hy⟩ := exists_ne (0 : E3)
  exact hy (h y fun a ha => absurd ⟨a, ha⟩ hne)

/-- Tight covectors are not zero. -/
theorem ne_zero_of_mem_active {a : E3} (ha : a ∈ active A p) : a ≠ 0 := by
  rintro rfl
  have := ha.2
  rw [inner_zero_left] at this
  exact zero_ne_one this

/-- The tight covectors span a line exactly at the points inside the facets. -/
theorem finrank_eq_one_iff :
    Module.finrank ℝ (Submodule.span ℝ (active A p)) = 1 ↔ ∃ a, active A p = {a} := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ : (active A p).Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty.1 hne, Submodule.span_empty, finrank_bot] at h
      exact zero_ne_one h
    refine ⟨a, Set.eq_singleton_iff_unique_mem.2 ⟨ha, fun b hb => ?_⟩⟩
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one h
      (x := ⟨a, Submodule.subset_span ha⟩) (by simpa using ne_zero_of_mem_active ha)
      ⟨b, Submodule.subset_span hb⟩
    have hc' : c • a = b := congrArg Subtype.val hc
    have h1 := hb.2
    rw [← hc', real_inner_smul_left, ha.2, mul_one] at h1
    rw [← hc', h1, one_smul]
  · rintro ⟨a, ha⟩
    rw [ha]
    exact finrank_span_singleton (ne_zero_of_mem_active (ha ▸ mem_singleton a))

/-- The tight covectors span a plane exactly at the points inside the edges. -/
theorem finrank_eq_two_iff (hp : p ∈ body A) :
    Module.finrank ℝ (Submodule.span ℝ (active A p)) = 2 ↔ IsEdgePoint A p := by
  have h3 : Module.finrank ℝ (Submodule.span ℝ (active A p)) ≤ 3 := by
    simpa using Submodule.finrank_le (Submodule.span ℝ (active A p))
  have hb : p ∈ boundary A ↔ Module.finrank ℝ (Submodule.span ℝ (active A p)) ≠ 0 := by
    rw [Ne, Submodule.finrank_eq_zero, Submodule.span_eq_bot]
    push Not
    exact ⟨fun ⟨_, a, ha⟩ => ⟨a, ha, ne_zero_of_mem_active ha⟩, fun ⟨a, ha, _⟩ => ⟨hp, a, ha⟩⟩
  have hf : IsFacetPoint A p ↔ ∃ a, active A p = {a} := and_iff_right hp
  rw [IsEdgePoint, hb, hf, ← finrank_eq_three_iff hp, ← finrank_eq_one_iff]
  omega

/-- **Vertices** are the faces of dimension zero. -/
theorem isFace_singleton_iff (h : IsPolyhedron A) {v : E3} :
    IsFace (body A) 0 {v} ↔ IsVertex A v := by
  rw [isFace_iff h]
  constructor
  · rintro ⟨p, hp, hF, hk⟩
    obtain rfl : p = v := by simpa [hF.symm] using self_mem_face hp
    exact (finrank_eq_three_iff hp).1 hk
  · intro hv
    refine ⟨v, hv.1.1, Set.Subset.antisymm (singleton_subset_iff.2 (self_mem_face hv.1.1)) ?_,
      (finrank_eq_three_iff hv.1.1).2 hv⟩
    exact fun q hq => sub_eq_zero.1 (hv.2 (q - v) fun a ha => by
      rw [inner_sub_right, (hq.2 ha).2, ha.2, sub_self])

/-- The faces of dimension one are the segments between two vertices that bound an edge. -/
theorem isFace_one_iff (h : IsPolyhedron A) {F : Set E3} :
    IsFace (body A) 1 F ↔ ∃ v w, IsEdge A v w ∧ F = segment ℝ (klein v) (klein w) := by
  rw [isFace_iff h]
  constructor
  · rintro ⟨e, he, rfl, hk⟩
    have he' := (finrank_eq_two_iff he).1 (by omega)
    obtain ⟨v, w, hv, hw, hvw, hface, -⟩ := h.exists_edge_endpoints he'
    obtain ⟨v, rfl⟩ := exists_klein_eq hv.1.1.1
    obtain ⟨w, rfl⟩ := exists_klein_eq hw.1.1.1
    exact ⟨v, w, ⟨fun e => hvw (congrArg _ e), hv, hw, e, he', hface ▸ left_mem_segment ℝ _ _,
      hface ▸ right_mem_segment ℝ _ _⟩, hface⟩
  · rintro ⟨v, w, hvw, rfl⟩
    obtain ⟨hface, he, -⟩ := h.isEdge_spec hvw
    exact ⟨_, he.1.1, hface.symm, by rw [(finrank_eq_two_iff he.1.1).2 he]⟩

/-- **Edges.** Two vertices bound an edge in the sense of the proofs when the segment between them
is a face of dimension one. -/
theorem isEdge_iff (h : IsPolyhedron A) {v w : _root_.Hyperbolic.UpperHalfSpace} :
    IsEdge A v w ↔ IsFace (body A) 1 (segment ℝ (klein v) (klein w)) := by
  refine ⟨fun hvw => (isFace_one_iff h).2 ⟨v, w, hvw, rfl⟩, fun hF => ?_⟩
  obtain ⟨v', w', he, hs⟩ := (isFace_one_iff h).1 hF
  have hmem : ∀ x, IsVertex A (klein x) → klein x ∈ segment ℝ (klein v') (klein w') →
      x = v ∨ x = w := fun x hx hxs => by
    have h1 := exposedPoints_subset_extremePoints
      (mem_exposedPoints_iff_exposed_singleton.2 ((isFace_singleton_iff h).2 hx).2.1)
    rw [← hs] at hxs
    have h2 := inter_extremePoints_subset_extremePoints_of_subset hF.2.1.subset ⟨hxs, h1⟩
    rw [← convexHull_pair] at h2
    simpa [klein_injective.eq_iff] using extremePoints_convexHull_subset h2
  rcases hmem v' he.2.1 (left_mem_segment ℝ _ _) with rfl | rfl <;>
    rcases hmem w' he.2.2.1 (right_mem_segment ℝ _ _) with rfl | rfl
  · exact absurd rfl he.1
  · exact he
  · obtain ⟨h1, h2, h3, e, he, h4, h5⟩ := he
    exact ⟨h1.symm, h3, h2, e, he, h5, h4⟩
  · exact absurd rfl he.1

/-- The faces of dimension two are the parts of the polyhedron in the planes of the covectors that
have a facet. -/
theorem isFace_two_iff (h : IsPolyhedron A) {F : Set E3} :
    IsFace (body A) 2 F ↔
      ∃ a, (∃ c ∈ body A, active A c = {a}) ∧ F = {p ∈ body A | ⟪a, p⟫ = 1} := by
  rw [isFace_iff h]
  have hface : ∀ {a c : E3}, active A c = {a} → face A c = {p ∈ body A | ⟪a, p⟫ = 1} :=
    fun {a c} hc => by
      have ha : a ∈ A := (hc.symm ▸ mem_singleton a : a ∈ active A c).1
      ext p
      rw [face, hc]
      exact and_congr_right fun _ => singleton_subset_iff.trans (and_iff_right ha)
  constructor
  · rintro ⟨c, hc, rfl, hk⟩
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff (A := A) (p := c)).1 (by omega)
    exact ⟨a, ⟨c, hc, ha⟩, hface ha⟩
  · rintro ⟨a, ⟨c, hc, ha⟩, rfl⟩
    exact ⟨c, hc, (hface ha).symm, by rw [finrank_eq_one_iff.2 ⟨a, ha⟩]⟩

/-- **The vertices of a facet.** The facet of the covector `a` is the face of dimension two in the
plane of `a`, and its vertices in the sense of the proofs are the vertices on this face. -/
theorem mem_facetVertices_iff (h : IsPolyhedron A) {a : E3}
    (ha : ∃ c ∈ body A, active A c = {a}) :
    IsFace (body A) 2 {p ∈ body A | ⟪a, p⟫ = 1} ∧ ∀ x, x ∈ facetVertices A a ↔
      IsFace (body A) 0 {klein x} ∧ klein x ∈ {p ∈ body A | ⟪a, p⟫ = 1} := by
  refine ⟨(isFace_two_iff h).2 ⟨a, ha, rfl⟩, fun x => ?_⟩
  rw [isFace_singleton_iff h]
  obtain ⟨c, -, hc⟩ := ha
  have haA : a ∈ A := (hc.symm ▸ mem_singleton a : a ∈ active A c).1
  exact and_congr_right fun hx => ⟨fun hax => ⟨hx.1.1, hax.2⟩, fun hax => ⟨haA, hax.2⟩⟩

end Published3.Links.PolyhedronFaces
