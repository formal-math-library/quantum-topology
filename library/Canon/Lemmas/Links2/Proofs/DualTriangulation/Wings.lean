/-
The wings of a triangulated simple polyhedron and its sheets.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SingularBlocks
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Skeleton
import Canon.Lemmas.Links2.Proofs.DualTriangulation.Sheets

/-!
# Wings and sheets

A wing of a triangulated simple polyhedron is a singular edge with one of its triangles.  At a point
of a triple line the wings on one sheet are those that follow each other.

## Main results

* `Published2.Links.DualTriangulation.exists_isWing_onSheet`: a wing on each sheet.
* `Published2.Links.DualTriangulation.wingLinked_of_onSheet`: wings on one sheet follow each other.
-/

noncomputable section

open Canon Canon.GluingSpines Filter Geometry Set SpineModel SpinePointKinds Topology

namespace Published2.Links.DualTriangulation

variable {X : Type*} [TopologicalSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : SimplicialComplex ℝ E} {θ : X ≃ₜ L.space} {x : X} {s t t' : Finset E} {q : E} {B : Set X}
  [DecidableEq E] (hL : L.faces.Finite)

/-- Triangles chained at a vertex are opposite edges of one arc. -/
theorem arcLinked_of_linked (hl : Relation.ReflTransGen (SheetStep hL {q}) t t') :
    ArcLinked (linkEdges hL q) (t.erase q) (t'.erase q) := by
  refine Relation.ReflTransGen.lift (·.erase q)
    (fun t t' ⟨u, hu, hqu, huc, hd, h1, h2⟩ => ?_) _ _ hl
  rw [Finset.singleton_subset_iff] at hqu
  obtain ⟨⟨h1f, h1c⟩, h1u⟩ := (mem_trianglesAt hL).1 h1
  obtain ⟨⟨h2f, h2c⟩, h2u⟩ := (mem_trianglesAt hL).1 h2
  obtain ⟨y, hy⟩ := Finset.card_eq_one.1
    (show (u.erase q).card = 1 by rw [Finset.card_erase_of_mem hqu, huc])
  have hyu : y ∈ u.erase q := hy ▸ Finset.mem_singleton_self y
  refine ⟨erase_mem_linkEdges hL h1f h1c (h1u hqu), erase_mem_linkEdges hL h2f h2c (h2u hqu), y,
    Finset.erase_subset_erase q h1u hyu, Finset.erase_subset_erase q h2u hyu, ?_⟩
  rw [card_filter_linkEdges hL (Finset.ne_of_mem_erase hyu), ← hy, Finset.insert_erase hqu, hd]

/-- The edges of one arc in a link span chained triangles. -/
theorem linked_of_arcLinked {e f : Finset E} (hl : ArcLinked (linkEdges hL q) e f) :
    Relation.ReflTransGen (SheetStep hL {q}) (insert q e) (insert q f) := by
  refine Relation.ReflTransGen.lift (insert q) (fun e f ⟨he, hf, y, hye, hyf, hd⟩ => ?_) _ _ hl
  obtain ⟨hqe, hec, het⟩ := (mem_linkEdges hL).1 he
  obtain ⟨hqf, hfc, hft⟩ := (mem_linkEdges hL).1 hf
  have hyq : y ≠ q := fun h => hqe (h ▸ hye)
  have hsub {e : Finset E} (hye : y ∈ e) : ({q, y} : Finset E) ⊆ insert q e :=
    Finset.insert_subset_insert q (Finset.singleton_subset_iff.2 hye)
  refine ⟨{q, y}, L.down_closed het (hsub hye) (Finset.insert_nonempty _ _), by simp,
    Finset.card_pair hyq.symm, by rw [← card_filter_linkEdges hL hyq, hd],
    (mem_trianglesAt hL).2 ⟨⟨het, ?_⟩, hsub hye⟩, (mem_trianglesAt hL).2 ⟨⟨hft, ?_⟩, hsub hyf⟩⟩
  · rw [Finset.card_insert_of_notMem hqe, hec]
  · rw [Finset.card_insert_of_notMem hqf, hfc]

variable [FiniteDimensional ℝ E] (h : IsSimpleSpine L.space)
include hL h

/-- A point of a triple line is in an edge with three triangles or a vertex with two triple
lines. -/
theorem carrier_of_tripleLine (hk : IsSpinePointOfKind X tripleLine x) (hs : s ∈ L.faces)
    (hx : x ∈ cell θ s) :
    IsSingularEdge hL s ∨ ∃ q, s = {q} ∧ IsSpineLink (linkEdges hL q) 2 := by
  have := h.2.2.1
  have : T2Space X := θ.isEmbedding.t2Space
  have hle := card_le_three h hs
  have hpos := (L.nonempty_of_mem_faces hs).card_pos
  obtain h1 | h2 | h3 : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  · obtain ⟨q, rfl⟩ := Finset.card_eq_one.1 h1
    refine .inr ⟨q, rfl, ?_⟩
    have hxq : (θ x : E) = q := by simpa [cell, openFace_singleton] using hx
    have hk' := (kind_openEmbedding_iff θ.isOpenEmbedding TetrahedralCone.isConeModel_tripleLine
      x).2 hk
    rcases vertex_kinds hL h hs (hqQ := hxq ▸ (θ x).2) with ⟨hd, -⟩ | ⟨-, hn⟩ | ⟨hd, -⟩
    · exact absurd (by simpa only [← hxq] using hd) (not_disc_of_tripleLine hk')
    · exact hn
    · exact absurd hk' (not_tripleLine_of_vertexCone (by simpa only [← hxq] using hd))
  · exact .inl ⟨hs, h2, ((cell_kinds hL h hs h2 hx).resolve_left fun h' =>
      not_disc_of_tripleLine hk h'.2).1⟩
  · exact absurd (disc_of_mem_cell hL h hs h3 hx) (not_disc_of_tripleLine hk)

/-- Every open set of surface points has a triangle on its sheet near each point of its closure. -/
theorem exists_onSheet (θ : X ≃ₜ L.space) (hB : IsOpen B)
    (hBd : ∀ z ∈ B, IsSpinePointOfKind X disc z) (hx : x ∈ closure B) :
    ∃ t ∈ L.faces, t.card = 3 ∧ OnSheet x (cell θ t) B := by
  have h1 : B ⊆ ⋃ t ∈ {t | t ∈ L.faces ∧ t.card = 3}, {z | OnSheet z (cell θ t) B} := fun z hz => by
    obtain ⟨s, hs, hzs⟩ := exists_mem_cell θ z
    obtain ⟨t, ht, hst, htc⟩ := exists_triangle_superset hL h hs
    refine mem_biUnion (x := t) ⟨ht, htc⟩ fun U hU => ?_
    obtain ⟨a, ⟨haU, haB⟩, ha⟩ := mem_closure_iff_nhds.1 (mem_closure_cell ht
      (convexHull_mono (Finset.coe_subset.2 hst) (openFace_subset_convexHull s hzs))) _
      (inter_mem hU (hB.mem_nhds hz))
    exact ⟨{a}, singleton_subset_iff.2 haU, fun w hw => hBd w (hw ▸ haB), isPreconnected_singleton,
      ⟨a, rfl, ha⟩, a, rfl, haB⟩
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 (closure_minimal h1
    ((hL.subset fun t ht => ht.1).isClosed_biUnion fun t _ => isClosed_onSheet _ _) hx)
  exact ⟨t, ht.1, ht.2, hxt⟩

/-- **Wings on sheets.** At a point of a triple line every open set of surface points has a wing on
its sheet. -/
theorem exists_isWing_onSheet (θ : X ≃ₜ L.space) (hk : IsSpinePointOfKind X tripleLine x)
    (hB : IsOpen B) (hBd : ∀ z ∈ B, IsSpinePointOfKind X disc z) (hx : x ∈ closure B) :
    ∃ p, IsWing hL p ∧ (θ x : E) ∈ convexHull ℝ (p.1 : Set E) ∧ OnSheet x (cell θ p.2) B := by
  obtain ⟨t, ht, htc, ho⟩ := exists_onSheet hL h θ hB hBd hx
  obtain ⟨s, hs, hxs⟩ := exists_mem_cell θ x
  have hst := subset_of_onSheet hL hs hxs ht ho
  rcases carrier_of_tripleLine hL h hk hs hxs with he | ⟨q, rfl, hn⟩
  · exact ⟨(s, t), ⟨he.1, he.2.1, he.2.2, (mem_trianglesAt hL).2 ⟨⟨ht, htc⟩, hst⟩⟩,
      openFace_subset_convexHull s hxs, ho⟩
  · have hqt := Finset.singleton_subset_iff.1 hst
    obtain ⟨b, hb⟩ := Finset.card_pos.1 (hn.card_branch.symm ▸ two_pos)
    obtain ⟨f, ⟨hbf, hf⟩, -⟩ := hn.existsUnique_edge_at rfl hb (erase_mem_linkEdges hL ht htc hqt)
    obtain ⟨hbq, he⟩ := (mem_branchVertices_iff (isSpineComplex_of_isSimpleSpine hL h) hs).1 hb
    obtain ⟨hqf, hfc, hft⟩ := (mem_linkEdges hL).1 (hf.mem (erase_mem_linkEdges hL ht htc hqt))
    have h1 := linked_of_arcLinked hL hf
    rw [Finset.insert_erase hqt] at h1
    refine ⟨({q, b}, insert q f), ⟨he.1, he.2.1, he.2.2, (mem_trianglesAt hL).2 ⟨⟨hft, ?_⟩,
      Finset.insert_subset_insert q (Finset.singleton_subset_iff.2 hbf)⟩⟩,
      convexHull_mono (by simp) (openFace_subset_convexHull _ hxs), ?_⟩
    · rw [Finset.card_insert_of_notMem hqf, hfc]
    · exact (onSheet_of_linked hL h ht htc hst hxs h1).symm.trans ho ht fun z =>
        disc_of_mem_cell hL h ht htc

/-- **Wings on one sheet follow each other**, at a point of a triple line. -/
theorem wingLinked_of_onSheet (hk : IsSpinePointOfKind X tripleLine x)
    {p p' : Finset E × Finset E} (hp : IsWing hL p) (hp' : IsWing hL p')
    (hxp : (θ x : E) ∈ convexHull ℝ (p.1 : Set E)) (hxp' : (θ x : E) ∈ convexHull ℝ (p'.1 : Set E))
    (ho : OnSheet x (cell θ p.2) (cell θ p'.2)) : WingLinked hL p p' := by
  have := h.2.2.1
  have : T2Space X := θ.isEmbedding.t2Space
  obtain ⟨s, hs, hxs⟩ := exists_mem_cell θ x
  obtain ⟨⟨ht, htc⟩, hpt⟩ := (mem_trianglesAt hL).1 hp.2.2.2
  obtain ⟨⟨ht', ht'c⟩, hpt'⟩ := (mem_trianglesAt hL).1 hp'.2.2.2
  have hsp := subset_of_mem_cell hs hp.1 hxs hxp
  have hsp' := subset_of_mem_cell hs hp'.1 hxs hxp'
  have hl := linked_of_onSheet hL h hs hxs (not_disc_of_tripleLine hk) ht htc ht' ht'c ho
  rcases carrier_of_tripleLine hL h hk hs hxs with he | ⟨q, rfl, hn⟩
  · -- on an open edge there is no step
    have h1 : p.1 = p'.1 :=
      (Finset.eq_of_subset_of_card_le hsp (hp.2.1.trans he.2.1.symm).le).symm.trans
        (Finset.eq_of_subset_of_card_le hsp' (hp'.2.1.trans he.2.1.symm).le)
    have h2 : p.2 = p'.2 := by
      rcases hl.cases_head with h2 | ⟨t, ⟨u, -, hsu, huc, hd, -⟩, -⟩
      · exact h2
      · rw [← Finset.eq_of_subset_of_card_le hsu (huc.trans he.2.1.symm).le, he.2.2] at hd
        omega
    exact Prod.ext h1 h2 ▸ .refl
  · rw [Finset.singleton_subset_iff] at hsp hsp'
    have harc := arcLinked_of_linked hL hl
    rcases eq_or_ne p.1 p'.1 with h1 | h1
    · obtain ⟨y, hy⟩ := Finset.card_eq_one.1
        (show (p.1.erase q).card = 1 by rw [Finset.card_erase_of_mem hsp, hp.2.1])
      have hyp : y ∈ p.1.erase q := hy ▸ Finset.mem_singleton_self y
      have hb : y ∈ branchVertices (linkEdges hL q) :=
        (mem_branchVertices_iff (isSpineComplex_of_isSimpleSpine hL h) hs).2
          ⟨Finset.ne_of_mem_erase hyp, by
            rw [← hy, Finset.insert_erase hsp]; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩⟩
      have h2 := hn.eq_of_linked_at two_ne_zero hb (erase_mem_linkEdges hL ht htc (hpt hsp))
        (Finset.erase_subset_erase q hpt hyp) (Finset.erase_subset_erase q hpt' (h1 ▸ hyp)) harc
      have h3 : p.2 = p'.2 := by
        rw [← Finset.insert_erase (hpt hsp), h2, Finset.insert_erase (hpt' hsp')]
      exact Prod.ext h1 h3 ▸ .refl
    · exact .single ⟨hp, hp', h1, q, hsp, hsp', hn.card_branch, harc⟩

end Published2.Links.DualTriangulation
