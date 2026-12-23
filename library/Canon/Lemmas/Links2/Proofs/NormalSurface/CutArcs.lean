import Canon.Lemmas.Jordan.ArcChain
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.DiscArcs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# The arcs of a surface in a triangle

The proofs describe a surface in a triangulated 3-manifold as a part of the zero set of a function
that is affine on the simplices of a subdivision. It meets each triangle in segments, which join
points that are given by the crossed edges of the subdivision. Here the segments that are joined to
a point on the rim of the triangle are shown to form an arc.

## Main results

* `Published2.Links.NormalSurface.inter_closedSimplex_eq`: the surface meets a triangle in its
  segments.
* `Published2.Links.NormalSurface.isArc_of_mem_nodes`: the arc at a point on the rim of a triangle.
-/

open Set Topology Geometry Canon

namespace Published2.Links.NormalSurface

section Segment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Geometry.SimplicialComplex ℝ E}
  {h : E → ℝ}

/-- The zero on a crossed edge. -/
theorem sub_smul_zeroPoint [DecidableEq E] {u w : E} (huw : u ≠ w)
    (hs : ({u, w} : Finset E) ∈ K.faces) (hc : IsCrossed h {u, w}) :
    (h u - h w) • zeroPoint K h {u, w} = h u • w - h w • u := by
  obtain ⟨hx, hx0⟩ := (hc.zeroPoint_mem hs).2
  set x := zeroPoint K h {u, w}
  obtain ⟨-, -, h1, h2⟩ := bary_spec hs hx
  have h3 : vertexMap K h x = 0 := hx0
  rw [vertexMap_eq_sum hs hx, Finset.sum_pair huw, smul_eq_mul, smul_eq_mul] at h3
  rw [Finset.sum_pair huw] at h1 h2
  have e1 : (h u - h w) * bary K u x = -h w := by linear_combination h3 - h w * h1
  have e2 : (h u - h w) * bary K w x = h u := by linear_combination h u * h1 - h3
  rw [← h2, smul_add, smul_smul, smul_smul, e1, e2]
  module

/-- The zeros in a triangle form the segment between those on its two crossed edges. -/
theorem zeroCell_eq_segment [FiniteDimensional ℝ E] [DecidableEq E] {u w z : E} (huw : u ≠ w)
    (huz : u ≠ z) (hwz : w ≠ z) (hs : ({u, w, z} : Finset E) ∈ K.faces) (hw : h u * h w < 0)
    (hz : h u * h z < 0) :
    zeroCell K h {u, w, z} = segment ℝ (zeroPoint K h {u, w}) (zeroPoint K h {u, z}) := by
  have hcross : ∀ {v : E}, h u * h v < 0 → IsCrossed h {u, v} := fun {v} hv => by
    rcases mul_neg_iff.1 hv with hv | hv
    · exact ⟨⟨u, by simp, hv.1⟩, v, by simp, hv.2⟩
    · exact ⟨⟨v, by simp, hv.2⟩, u, by simp, hv.1⟩
  have hsub : ∀ v ∈ ({w, z} : Finset E), ({u, v} : Finset E) ⊆ {u, w, z} := fun v hv =>
    Finset.insert_subset_insert _ (Finset.singleton_subset_iff.2 hv)
  have hface : ∀ v ∈ ({w, z} : Finset E), ({u, v} : Finset E) ∈ K.faces := fun v hv =>
    K.down_closed hs (hsub v hv) (Finset.insert_nonempty _ _)
  have hw' := hface w (by simp)
  have hz' := hface z (by simp)
  have hu : h u ≠ 0 := left_ne_zero_of_mul hw.ne
  refine Subset.antisymm ?_ ((convex_zeroCell hs).segment_subset
    (zeroCell_mono (hsub w (by simp)) ((hcross hw).zeroPoint_mem hw').2)
    (zeroCell_mono (hsub z (by simp)) ((hcross hz).zeroPoint_mem hz').2))
  rintro x ⟨hx, hx0⟩
  obtain ⟨hpos, -, h1, h2⟩ := bary_spec hs hx
  have h3 : vertexMap K h x = 0 := hx0
  rw [vertexMap_eq_sum hs hx] at h3
  rw [Finset.sum_insert (by simp [huw, huz]), Finset.sum_pair hwz] at h1 h2 h3
  simp only [smul_eq_mul] at h3
  have hp : ∀ {v : E}, h u * h v < 0 → 0 ≤ (h u - h v) / h u := fun {v} hv => by
    rw [sub_div, div_self hu, sub_nonneg, div_le_one_iff]
    rcases mul_neg_iff.1 hv with hv | hv
    · exact Or.inl ⟨hv.1, (hv.2.trans hv.1).le⟩
    · exact Or.inr (Or.inr ⟨hv.1, (hv.1.trans hv.2).le⟩)
  refine ⟨bary K w x * ((h u - h w) / h u), bary K z x * ((h u - h z) / h u),
    mul_nonneg (hpos w) (hp hw), mul_nonneg (hpos z) (hp hz), ?_, ?_⟩
  · field_simp
    linear_combination h u * h1 - h3
  · rw [show bary K w x * ((h u - h w) / h u) = bary K w x / h u * (h u - h w) by ring,
      show bary K z x * ((h u - h z) / h u) = bary K z x / h u * (h u - h z) by ring, mul_smul,
      mul_smul, sub_smul_zeroPoint huw hw' (hcross hw), sub_smul_zeroPoint huz hz' (hcross hz)]
    conv_rhs => rw [← h2]
    have e : bary K u x = -(bary K w x / h u * h w) - bary K z x / h u * h z := by
      field_simp
      linear_combination h3
    rw [e, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, div_mul_cancel₀ _ hu,
      div_mul_cancel₀ _ hu]
    module

end Segment

section Cut

variable {M : Type*} [TopologicalSpace M] {T : Canon.Triangulation M}
  {K' : Geometry.SimplicialComplex ℝ (Fin T.numVertices → ℝ)} {h : (Fin T.numVertices → ℝ) → ℝ}
  {D : Set (Fin T.numVertices → ℝ)} (C : T.IsDiscCut K' h D)
  {a b c τ τ' : Finset (Fin T.numVertices → ℝ)} {F : Finset (Fin T.numVertices)}

include C

/-- The zeros of a segment in a triangle form an arc between its two points, and no third point lies
on it. -/
theorem exists_isArc_zeroCell (hτ : τ ∈ C.links F) :
    ∃ a ∈ C.nodes F, ∃ b ∈ C.nodes F, a ≠ b ∧ a ⊆ τ ∧ b ⊆ τ ∧
      (∀ c ∈ C.nodes F, c ⊆ τ → c = a ∨ c = b) ∧
      Jordan.IsArc (zeroCell K' h τ) (zeroPoint K' h a) (zeroPoint K' h b) := by
  classical
  obtain ⟨hτP, hτ₃, hτF⟩ := C.mem_links.1 hτ
  obtain ⟨hτK, hτc, -⟩ := C.piece.mem_faces.1 hτP
  obtain ⟨p, q, hpq, hp, hq, hp₂, hq₂, hpc, hqc, hall⟩ := hτc.exists_pair C.piece.ne_zero hτ₃
  have hpn := C.mem_nodes_of_link hτ hp hp₂ hpc
  have hqn := C.mem_nodes_of_link hτ hq hq₂ hqc
  refine ⟨p, hpn, q, hqn, hpq, hp, hq, fun c hc hcτ => hall c hcτ (C.mem_nodes.1 hc).2.1
    (C.piece.mem_faces.1 (C.mem_nodes.1 hc).1).2.1, ?_⟩
  have hne : zeroPoint K' h p ≠ zeroPoint K' h q := fun e =>
    hpq (C.eq_of_zeroPoint_eq (C.mem_nodes.1 hpn).1 (C.mem_nodes.1 hqn).1 e)
  -- the vertex that the two edges have in common
  obtain ⟨u, hu⟩ : (p ∩ q).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := Finset.card_union_add_card_inter p q
    have h2 := Finset.card_le_card (Finset.union_subset hp hq)
    omega
  rw [Finset.mem_inter] at hu
  have hother : ∀ {p : Finset (Fin T.numVertices → ℝ)}, u ∈ p → p.card = 2 → IsCrossed h p →
      ∃ w, u ≠ w ∧ p = {u, w} ∧ h u * h w < 0 := by
    intro p hup hp₂ hpc
    obtain ⟨w, hw⟩ := Finset.card_eq_one.1 (show (p.erase u).card = 1 by
      rw [Finset.card_erase_of_mem hup, hp₂])
    have hp : p = {u, w} := by rw [← Finset.insert_erase hup, hw]
    have huw : u ≠ w := fun e => by simp [e, hp] at hp₂
    refine ⟨w, huw, hp, ?_⟩
    obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := hpc
    rw [hp, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd hx' hy'.not_gt
    · exact mul_neg_of_pos_of_neg hx' hy'
    · exact mul_neg_of_neg_of_pos hy' hx'
    · exact absurd hx' hy'.not_gt
  obtain ⟨w, huw, rfl, hw⟩ := hother hu.1 hp₂ hpc
  obtain ⟨z, huz, rfl, hz⟩ := hother hu.2 hq₂ hqc
  have hwz : w ≠ z := fun e => hpq (by rw [e])
  have hτe : τ = {u, w, z} := (Finset.eq_of_subset_of_card_le (by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hp (by simp), hp (by simp), hq (by simp)⟩) (by simp [hτ₃, huw, huz, hwz])).symm
  subst hτe
  rw [zeroCell_eq_segment huw huz hwz hτK hw hz]
  exact Jordan.isArc_segment hne

/-- Two segments have at most a common end in common. -/
theorem exists_eq_zeroPoint (hτ : τ ∈ C.links F) (hτ' : τ' ∈ C.links F) (hne : τ ≠ τ')
    {x : Fin T.numVertices → ℝ} (hx : x ∈ zeroCell K' h τ) (hx' : x ∈ zeroCell K' h τ') :
    ∃ c ∈ C.nodes F, c ⊆ τ ∧ c ⊆ τ' ∧ x = zeroPoint K' h c := by
  classical
  obtain ⟨hτP, hτ₃, hτF⟩ := C.mem_links.1 hτ
  obtain ⟨hτP', hτ₃', -⟩ := C.mem_links.1 hτ'
  obtain ⟨hτK, hτc, hτD⟩ := C.piece.mem_faces.1 hτP
  obtain ⟨hτK', -, -⟩ := C.piece.mem_faces.1 hτP'
  obtain ⟨c, hc, hxc⟩ := C.piece.exists_mem_faces (hτD hx)
  obtain ⟨hcK, hcc, -⟩ := C.piece.mem_faces.1 hc
  have hcτ := face_subset_of_mem hcK hτK hxc hx.1
  have hcτ' := face_subset_of_mem hcK hτK' hxc hx'.1
  have hc₂ : c.card = 2 := by
    refine le_antisymm ?_ hcc.two_le_card
    by_contra! h3
    exact hne ((Finset.eq_of_subset_of_card_le hcτ (by omega)).symm.trans
      (Finset.eq_of_subset_of_card_le hcτ' (by omega)))
  exact ⟨c, C.mem_nodes_of_link hτ hcτ hc₂ hcc, hcτ, hcτ', eq_of_mem_zeroCell hcK hc₂ hcc
    ⟨openFace_subset_convexHull c hxc, hx.2⟩ (hcc.zeroPoint_mem hcK).2⟩

/-- The surface meets a triangle in its segments. -/
theorem inter_closedSimplex_eq (hF : F ∈ T.tetraComplex.triangles) :
    D ∩ closedSimplex F = ⋃ τ ∈ C.links F, zeroCell K' h τ := by
  classical
  obtain ⟨hFf, hF₃⟩ := (Triangulation.mem_triangles_iff C.manifold).1 hF
  ext x
  simp only [mem_iUnion₂, exists_prop]
  constructor
  · rintro ⟨hx, hxF⟩
    obtain ⟨s, hs, hxs⟩ := C.piece.exists_mem_faces hx
    obtain ⟨hsK, hsc, hsD⟩ := C.piece.mem_faces.1 hs
    have hsF := C.carrier_subset_of_mem hsK hFf hxs hxF
    have hx0 : x ∈ zeroCell K' h s := ⟨openFace_subset_convexHull s hxs, (C.piece.mem_space hx).2⟩
    have h1 := (C.card_carrier hsK).1
    have h2 := Finset.card_le_card hsF
    rcases hsc.two_le_card.eq_or_lt with h3 | h3
    · have hn := C.mem_nodes.2 ⟨hs, h3.symm, hsF⟩
      obtain ⟨τ, hτ⟩ : ((C.links F).filter (s ⊆ ·)).Nonempty := by
        rw [← Finset.card_pos, C.card_linksAt hF hn]
        split_ifs <;> simp
      exact ⟨τ, (Finset.mem_filter.1 hτ).1, zeroCell_mono (Finset.mem_filter.1 hτ).2 hx0⟩
    · exact ⟨s, C.mem_links.2 ⟨hs, by omega, Finset.eq_of_subset_of_card_le hsF (by omega)⟩, hx0⟩
  · rintro ⟨τ, hτ, hx⟩
    obtain ⟨hτP, -, hτF⟩ := C.mem_links.1 hτ
    obtain ⟨hτK, -, hτD⟩ := C.piece.mem_faces.1 hτP
    exact ⟨hτD hx, C.convexHull_subset_of_carrier_subset hτK hτF.subset hx.1⟩

/-- Two points lie on at most one segment. -/
theorem eq_of_subset (hτ : τ ∈ C.links F) (hτ' : τ' ∈ C.links F) (ha : a ∈ C.nodes F)
    (hb : b ∈ C.nodes F) (hab : a ≠ b) (haτ : a ⊆ τ) (hbτ : b ⊆ τ) (haτ' : a ⊆ τ') (hbτ' : b ⊆ τ') :
    τ = τ' := by
  classical
  have ha₂ := (C.mem_nodes.1 ha).2.1
  have hb₂ := (C.mem_nodes.1 hb).2.1
  have h3 : 3 ≤ (a ∪ b).card := by
    by_contra! hlt
    have h1 := Finset.eq_of_subset_of_card_le (Finset.subset_union_left (s₁ := a) (s₂ := b))
      (by omega)
    exact hab (Finset.eq_of_subset_of_card_le (Finset.union_eq_left.1 h1.symm) (by omega)).symm
  have key : ∀ {τ}, τ ∈ C.links F → a ⊆ τ → b ⊆ τ → a ∪ b = τ := fun {τ} hτ h1 h2 =>
    Finset.eq_of_subset_of_card_le (Finset.union_subset h1 h2) (by rwa [(C.mem_links.1 hτ).2.1])
  exact (key hτ haτ hbτ).symm.trans (key hτ' haτ' hbτ')

/-- The segments of a path form an arc. -/
theorem isArc_of_isPath {u v : ↥(C.nodes F)} {p : (C.faceGraph F).Walk u v} (hp : p.IsPath)
    (huv : u ≠ v) :
    Jordan.IsArc {x | ∃ τ ∈ C.links F, (∃ d ∈ p.darts, d.fst.1 ⊆ τ ∧ d.snd.1 ⊆ τ) ∧
      x ∈ zeroCell K' h τ} (zeroPoint K' h u) (zeroPoint K' h v) := by
  induction p with
  | nil => exact absurd rfl huv
  | @cons u v w hadj p ih =>
    obtain ⟨hp, hup⟩ := (SimpleGraph.Walk.cons_isPath_iff hadj p).1 hp
    obtain ⟨hne, τ, hτ, huτ, hvτ⟩ := id hadj
    have hne' : u.1 ≠ v.1 := fun e => hne (Subtype.ext e)
    obtain ⟨a, ha, b, hb, hab, haτ, hbτ, hall, harc⟩ := exists_isArc_zeroCell C hτ
    have harc' : Jordan.IsArc (zeroCell K' h τ) (zeroPoint K' h u) (zeroPoint K' h v) := by
      rcases hall u u.2 huτ with e | e <;> rcases hall v v.2 hvτ with e' | e'
      · exact absurd (e.trans e'.symm) hne'
      · rwa [e, e']
      · rw [e, e']
        exact harc.symm
      · exact absurd (e.trans e'.symm) hne'
    have hunion : {x | ∃ τ ∈ C.links F, (∃ d ∈ (SimpleGraph.Walk.cons hadj p).darts,
        d.fst.1 ⊆ τ ∧ d.snd.1 ⊆ τ) ∧ x ∈ zeroCell K' h τ} = zeroCell K' h τ ∪
          {x | ∃ τ ∈ C.links F, (∃ d ∈ p.darts, d.fst.1 ⊆ τ ∧ d.snd.1 ⊆ τ) ∧
            x ∈ zeroCell K' h τ} := by
      ext x
      simp only [SimpleGraph.Walk.darts_cons, List.mem_cons, exists_eq_or_imp, mem_union,
        mem_ofPred_eq]
      constructor
      · rintro ⟨τ', hτ', ⟨h1, h2⟩ | hd, hx⟩
        · exact Or.inl (eq_of_subset C hτ hτ' u.2 v.2 hne' huτ hvτ h1 h2 ▸ hx)
        · exact Or.inr ⟨τ', hτ', hd, hx⟩
      · rintro (hx | ⟨τ', hτ', hd, hx⟩)
        · exact ⟨τ, hτ, Or.inl ⟨huτ, hvτ⟩, hx⟩
        · exact ⟨τ', hτ', Or.inr hd, hx⟩
    rw [hunion]
    by_cases hvw : v = w
    · subst hvw
      obtain rfl := SimpleGraph.Walk.eq_nil_iff_nil.2 (SimpleGraph.Walk.isPath_iff_nil.1 hp)
      simpa using harc'
    · have hp' := ih hp hvw
      refine harc'.union hp' (Subset.antisymm ?_
        (singleton_subset_iff.2 ⟨harc'.right_mem, hp'.left_mem⟩))
      rintro x ⟨hx, τ', hτ', ⟨d, hd, h1, h2⟩, hx'⟩
      -- the first point of the path is not on a later segment
      have hu : ¬ u.1 ⊆ τ' := fun hu => by
        obtain ⟨a', -, b', -, -, -, -, hall', -⟩ := exists_isArc_zeroCell C hτ'
        have hd' : d.fst.1 ≠ d.snd.1 := fun e => d.adj.1 (Subtype.ext e)
        have hmem : u = d.fst ∨ u = d.snd := by
          rcases hall' u u.2 hu with e | e <;> rcases hall' _ d.fst.2 h1 with e₁ | e₁ <;>
            rcases hall' _ d.snd.2 h2 with e₂ | e₂
          all_goals first
            | exact Or.inl (Subtype.ext (e.trans e₁.symm))
            | exact Or.inr (Subtype.ext (e.trans e₂.symm))
            | exact absurd (e₁.trans e₂.symm) hd'
        rcases hmem with e | e
        · exact hup (e ▸ p.dart_fst_mem_support_of_mem_darts hd)
        · exact hup (e ▸ p.dart_snd_mem_support_of_mem_darts hd)
      obtain ⟨c, hc, hcτ, hcτ', rfl⟩ := exists_eq_zeroPoint C hτ hτ' (fun e => hu (e ▸ huτ)) hx hx'
      have hcv : c = v := by
        rcases hall u u.2 huτ with e | e <;> rcases hall v v.2 hvτ with e' | e' <;>
          rcases hall c hc hcτ with e₁ | e₁
        all_goals first
          | exact e₁.trans e'.symm
          | exact absurd (e.trans e'.symm) hne'
          | exact absurd ((e₁.trans e.symm) ▸ hcτ') hu
      exact congrArg (zeroPoint K' h) hcv

/-- **The arc of a surface at a point on the rim of a triangle** consists of the segments joined to
this point. -/
theorem isArc_of_mem_nodes (hF : F ∈ T.tetraComplex.triangles) (ha : a ∈ C.nodes F)
    (hne : T.carrier a ≠ F) :
    Jordan.IsArc {x | ∃ τ ∈ C.links F, (∃ c ⊆ τ, C.Joined F a c) ∧ x ∈ zeroCell K' h τ}
      (zeroPoint K' h a) (zeroPoint K' h (C.endAt F a)) := by
  classical
  obtain ⟨hba, hbF, _, hb, hr⟩ := C.endAt_spec hF ha hne
  set b := C.endAt F a
  obtain ⟨q⟩ := hr
  obtain ⟨p, hp⟩ := q.toPath
  have hab : (⟨a, ha⟩ : ↥(C.nodes F)) ≠ ⟨b, hb⟩ := fun e => hba (congrArg Subtype.val e).symm
  have hnil : ¬ p.Nil := fun hn => hab hn.eq
  have hcard : ∀ c : ↥(C.nodes F), ((C.faceGraph F).neighborSet c).ncard =
      if T.carrier c.1 = F then 2 else 1 := fun c => by
    rw [← C.degree_faceGraph hF c, ← SimpleGraph.card_neighborSet_eq_degree,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  -- all segments at a point of the path belong to the path
  have hadj : ∀ c ∈ p.support, ∀ c', (C.faceGraph F).Adj c c' → p.toSubgraph.Adj c c' := by
    intro c hc c' hcc'
    have hle : ((C.faceGraph F).neighborSet c).ncard ≤ (p.toSubgraph.neighborSet c).ncard := by
      rw [hcard]
      obtain ⟨n, rfl, hn⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 hc
      rcases Nat.eq_zero_or_pos n with rfl | h0
      · rw [p.getVert_zero, hp.neighborSet_toSubgraph_startpoint hnil, if_neg hne, ncard_singleton]
      rcases hn.eq_or_lt with rfl | hn
      · rw [p.getVert_length, hp.neighborSet_toSubgraph_endpoint hnil, if_neg hbF, ncard_singleton]
      · rw [hp.ncard_neighborSet_toSubgraph_internal_eq_two h0.ne' hn]
        split_ifs <;> simp
    have h1 := eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset c) hle (toFinite _)
    exact (Set.ext_iff.1 h1 c').2 hcc'
  have hsupp : ∀ {c d : ↥(C.nodes F)} (q : (C.faceGraph F).Walk c d), c ∈ p.support →
      d ∈ p.support := by
    intro c d q
    induction q with
    | nil => exact id
    | cons h' q ih =>
      exact fun hc => ih (p.mem_verts_toSubgraph.1 (hadj _ hc _ h').snd_mem)
  convert isArc_of_isPath C hp hab using 1
  ext x
  refine exists_congr fun τ => and_congr_right fun hτ => and_congr_left fun _ => ⟨?_, ?_⟩
  · rintro ⟨c, hcτ, _, hc, ⟨q⟩⟩
    have hcp := hsupp q p.start_mem_support
    obtain ⟨a', ha', b', hb', hab', haτ, hbτ, hall, -⟩ := exists_isArc_zeroCell C hτ
    obtain ⟨c', hc', hcc', hcτ'⟩ : ∃ c', ∃ hc' : c' ∈ C.nodes F, c ≠ c' ∧ c' ⊆ τ := by
      rcases hall c hc hcτ with rfl | rfl
      · exact ⟨b', hb', hab', hbτ⟩
      · exact ⟨a', ha', hab'.symm, haτ⟩
    have h1 := hadj _ hcp ⟨c', hc'⟩ ⟨fun e => hcc' (congrArg Subtype.val e), τ, hτ, hcτ, hcτ'⟩
    rw [SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges, SimpleGraph.Walk.edges, List.mem_map] at h1
    obtain ⟨d, hd, he⟩ := h1
    refine ⟨d, hd, ?_⟩
    rcases SimpleGraph.dart_edge_eq_mk'_iff'.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      exact ⟨hcτ, hcτ'⟩
    · rw [h1, h2]
      exact ⟨hcτ', hcτ⟩
  · rintro ⟨d, hd, h1, -⟩
    exact ⟨d.fst, h1, ha, d.fst.2,
      (p.takeUntil _ (p.dart_fst_mem_support_of_mem_darts hd)).reachable⟩

end Cut

end Published2.Links.NormalSurface
