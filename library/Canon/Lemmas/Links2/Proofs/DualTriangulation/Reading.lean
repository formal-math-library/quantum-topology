/-
Gluings read from homeomorphic simple polyhedra.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.GluingReading
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineSubdivision
import Canon.Lemmas.Links2.Proofs.DualTriangulation.Nodes

/-!
# Gluings read from homeomorphic polyhedra

A gluing of tetrahedra is read from a triangulated simple polyhedron by following wings along the
triple lines.  The triangulation does not matter: a gluing read from one triangulated simple
polyhedron is read from every complex with a homeomorphic space.

## Main result

* `Published2.Links.DualTriangulation.exists_isReading_of_homeomorph`: readings along
  homeomorphisms.
-/

noncomputable section

open Canon Canon.GluingSpines Geometry Set SpineModel SpinePointKinds Topology

namespace Published2.Links.DualTriangulation

variable {X : Type*} [TopologicalSpace X] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq E] [DecidableEq F]
  {L : SimplicialComplex ℝ E} {M : SimplicialComplex ℝ F} (hL : L.faces.Finite)
  {hM : M.faces.Finite} (θ : X ≃ₜ L.space) {ψ : X ≃ₜ M.space} {x : X} {d : Finset F}
  {e : Finset E} [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (h : IsSimpleSpine L.space)
  (h' : IsSimpleSpine M.space)

include h h' in
/-- At a vertex of the polyhedron a wing matches a wing on the edge along its edge. -/
theorem exists_matches_along {τ : Finset F} (hd : IsSingularEdge hM d) (he : IsSingularEdge hL e)
    (hx : x ∈ closure (cell ψ d ∩ cell θ e)) (hτ : τ ∈ trianglesAt hM d) :
    ∃ τ' ∈ trianglesAt hL e, Matches hL θ ψ (d, τ) (e, τ') ∧ OnSheet x (cell θ τ') (cell ψ τ) := by
  obtain ⟨⟨e', τ'⟩, ⟨y, hy, hyp⟩, hxp⟩ := exists_matches h h' hL θ (r := (d, τ))
    ⟨hd.1, hd.2.1, hd.2.2, hτ⟩ inter_subset_left hx
  obtain rfl : e = e' := Finset.eq_of_subset_of_card_le
    (subset_of_mem_cell he.1 hyp.1.1 hy.2 hyp.2.1) (hyp.1.2.1.trans he.2.1.symm).le
  exact ⟨τ', hyp.1.2.2.2, ⟨y, hy.1, hyp⟩, hxp.2.2⟩

include h h' in
/-- At a vertex of the polyhedron a wing that leads from one triple line to another matches a wing
that leads from and to the triple lines along them. -/
theorem exists_matches_at {p a b : F} {a' b' : E} (hp : (ψ x : F) = p)
    (hk : IsSpinePointOfKind X vertexCone x) (ha : IsSingularEdge hM {p, a})
    (hb : IsSingularEdge hM {p, b}) (ha' : a' ∈ branchVertices (linkEdges hL (θ x : E)))
    (hb' : b' ∈ branchVertices (linkEdges hL (θ x : E))) (hab' : a' ≠ b')
    (hxa : x ∈ closure (cell ψ {p, a} ∩ cell θ {(θ x : E), a'}))
    (hxb : x ∈ closure (cell ψ {p, b} ∩ cell θ {(θ x : E), b'})) {τ : Finset F}
    (hτ : τ ∈ trianglesAt hM {p, a}) (harc : arcEnds (linkEdges hM p) (τ.erase p) = {a, b}) :
    ∃ τ' ∈ trianglesAt hL {(θ x : E), a'},
      arcEnds (linkEdges hL (θ x : E)) (τ'.erase (θ x : E)) = {a', b'} ∧
        Matches hL θ ψ ({p, a}, τ) ({(θ x : E), a'}, τ') := by
  obtain ⟨hq, hn⟩ := node_of_vertexCone hL θ h hk
  have hS := isSpineComplex_of_isSimpleSpine hL h
  obtain ⟨haq, hea⟩ := (mem_branchVertices_iff hS hq).1 ha'
  obtain ⟨hbq, heb⟩ := (mem_branchVertices_iff hS hq).1 hb'
  obtain ⟨τ', hτ', hm, ho⟩ := exists_matches_along hL θ h h' ha hea hxa hτ
  obtain ⟨⟨hτf, hτc⟩, hτs⟩ := (mem_trianglesAt hM).1 hτ
  obtain ⟨⟨hτ'f, hτ'c⟩, hτ's⟩ := (mem_trianglesAt hL).1 hτ'
  have hpτ : p ∈ τ := hτs (by simp)
  have hqτ' : (θ x : E) ∈ τ' := hτ's (by simp)
  -- the wing at the other end
  obtain ⟨-, f, hf, hbf⟩ : b ∈ arcEnds (linkEdges hM p) (τ.erase p) := harc ▸ .inr rfl
  obtain ⟨hpf, hfc, hft⟩ := (mem_linkEdges hM).1
    (ArcLinked.mem hf (erase_mem_linkEdges hM hτf hτc hpτ))
  have hfc' : (insert p f).card = 3 := by rw [Finset.card_insert_of_notMem hpf, hfc]
  obtain ⟨ρ', hρ', -, ho'⟩ := exists_matches_along hL θ h h' hb heb hxb
    ((mem_trianglesAt hM).2 ⟨⟨hft, hfc'⟩,
      Finset.insert_subset_insert _ (Finset.singleton_subset_iff.2 hbf)⟩)
  obtain ⟨⟨hρ'f, hρ'c⟩, hρ's⟩ := (mem_trianglesAt hL).1 hρ'
  have h1 := linked_of_arcLinked hM hf
  rw [Finset.insert_erase hpτ] at h1
  have h2 := onSheet_of_linked hM h' (θ := ψ) (x := x) hτf hτc (Finset.singleton_subset_iff.2 hpτ)
    (by simp [cell, openFace_singleton, hp]) h1
  have h3 := (ho.trans h2 hτf fun z => disc_of_mem_cell hM h' hτf hτc).trans ho'.symm hft fun z =>
    disc_of_mem_cell hM h' hft hfc'
  have := h.2.2.1
  have : T2Space X := θ.isEmbedding.t2Space
  have h4 := arcLinked_of_linked hL (linked_of_onSheet hL h hq (θ := θ) (x := x)
    (by simp [cell, openFace_singleton]) (not_disc_of_vertexCone hk) hτ'f hτ'c hρ'f hρ'c h3)
  refine ⟨τ', hτ', ?_, hm⟩
  have ha : a' ∈ arcEnds (linkEdges hL (θ x : E)) (τ'.erase (θ x : E)) :=
    mem_arcEnds_of_mem ha' (Finset.mem_erase.2 ⟨haq, hτ's (by simp)⟩)
  have hb : b' ∈ arcEnds (linkEdges hL (θ x : E)) (τ'.erase (θ x : E)) :=
    ⟨hb', _, h4, Finset.mem_erase.2 ⟨hbq, hρ's (by simp)⟩⟩
  obtain ⟨c, c', -, hc⟩ := hn.ends (by norm_num) _ (erase_mem_linkEdges hL hτ'f hτ'c hqτ')
  rw [hc] at ha hb ⊢
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  exacts [absurd rfl hab', rfl, pair_comm _ _, absurd rfl hab']

omit [DecidableEq E] [FiniteDimensional ℝ E] in
/-- Simple polyhedra are preserved by homeomorphisms. -/
theorem isSimpleSpine_of_homeomorph {Y : Type*} [TopologicalSpace Y] (φ : Y ≃ₜ L.space)
    (h : IsSimpleSpine L.space) : IsSimpleSpine Y := by
  obtain ⟨hne, hc, ht, hk⟩ := h
  refine ⟨hne.map φ.symm, φ.symm.compactSpace, φ.isEmbedding.t2Space, fun y => ?_⟩
  rw [← kind_openEmbedding_iff φ.isOpenEmbedding isConeModel_disc,
    ← kind_openEmbedding_iff φ.isOpenEmbedding TetrahedralCone.isConeModel_tripleLine,
    ← kind_openEmbedding_iff φ.isOpenEmbedding TetrahedralCone.isConeModel_vertexCone]
  exact hk (φ y)

include h h' in
/-- The vertices of the polyhedron are the nodes of the complex. -/
theorem node_bijOn_of_homeomorph {σ : Type} {η : σ → F} (hη : BijOn η univ (nodes hM)) :
    ∃ ζ : σ → X, (∀ t, (ψ (ζ t) : F) = η t ∧ IsSpinePointOfKind X vertexCone (ζ t)) ∧
      BijOn (fun t => (θ (ζ t) : E)) univ (nodes hL) := by
  have := h.2.2.1
  have := h'.2.2.1
  have h1 (x : X) : (ψ x : F) ∈ nodes hM ↔ IsSpinePointOfKind X vertexCone x := by
    rw [nodes_eq_image hM h', Subtype.val_injective.mem_set_image]
    exact kind_openEmbedding_iff ψ.isOpenEmbedding TetrahedralCone.isConeModel_vertexCone x
  have h2 (x : X) : (θ x : E) ∈ nodes hL ↔ IsSpinePointOfKind X vertexCone x := by
    rw [nodes_eq_image hL h, Subtype.val_injective.mem_set_image]
    exact kind_openEmbedding_iff θ.isOpenEmbedding TetrahedralCone.isConeModel_vertexCone x
  have h3 {q : F} (hq : q ∈ nodes hM) : ∃ x, (ψ x : F) = q :=
    ⟨ψ.symm ⟨q, M.convexHull_subset_space hq.1 (by simp)⟩, by simp⟩
  choose ζ hζ using fun t => h3 (hη.mapsTo (mem_univ t))
  refine ⟨ζ, fun t => ⟨hζ t, (h1 _).1 (hζ t ▸ hη.mapsTo (mem_univ t))⟩, fun t _ => (h2 _).2
    ((h1 _).1 (hζ t ▸ hη.mapsTo (mem_univ t))), fun t _ u _ e => hη.injOn (mem_univ t) (mem_univ u)
    ?_, fun q hq => ?_⟩
  · rw [← hζ t, ← hζ u, θ.injective (Subtype.ext e)]
  · obtain ⟨x, rfl⟩ : ∃ x, (θ x : E) = q :=
      ⟨θ.symm ⟨q, L.convexHull_subset_space hq.1 (by simp)⟩, by simp⟩
    obtain ⟨t, -, ht⟩ := hη.surjOn ((h1 x).2 ((h2 x).1 hq))
    exact ⟨t, mem_univ t,
      congrArg (fun x => (θ x : E)) (ψ.injective (Subtype.ext ((hζ t).trans ht)))⟩

include h h' in
/-- **Readings do not depend on the triangulation**: a gluing read from one triangulation of a
simple polyhedron is read from every other. -/
theorem exists_isReading_of_homeomorph (θ : X ≃ₜ L.space) (φ : X ≃ₜ M.space) {σ : Type}
    {g : TetrahedralGluing σ} {η : σ → F} {germ : σ → Fin 4 → F} (hg : IsReading hM g η germ) :
    ∃ η' germ', IsReading hL g η' germ' := by
  have hS := isSpineComplex_of_isSimpleSpine hL h
  have hS' := isSpineComplex_of_isSimpleSpine hM h'
  obtain ⟨ζ, hζ, hη⟩ := node_bijOn_of_homeomorph hL θ h h' (ψ := φ) hg.node_bijOn
  have hq t := node_of_vertexCone hL θ h (hζ t).2
  have hq' t : {η t} ∈ M.faces := (hg.node_bijOn.mapsTo (mem_univ t)).1
  have hd t a : germ t a ≠ η t ∧ IsSingularEdge hM {η t, germ t a} :=
    (mem_branchVertices_iff hS' (hq' t)).1 ((hg.germ_bijOn t).mapsTo (mem_univ a))
  -- the edges along the edges
  have hex (t : σ) (a : Fin 4) : ∃ b ∈ branchVertices (linkEdges hL (θ (ζ t) : E)),
      ζ t ∈ closure (cell φ {η t, germ t a} ∩ cell θ {(θ (ζ t) : E), b}) := by
    obtain ⟨e, he, hxe, hxc⟩ := exists_edge_along hL hM θ h h' (hζ t).2 (hd t a).2
      (by rw [(hζ t).1]; simp)
    obtain ⟨b, hb⟩ := Finset.card_eq_one.1
      (show (e.erase (θ (ζ t) : E)).card = 1 by rw [Finset.card_erase_of_mem hxe, he.2.1])
    have hbe : b ∈ e.erase (θ (ζ t) : E) := hb ▸ Finset.mem_singleton_self b
    obtain rfl : e = {(θ (ζ t) : E), b} := by rw [← hb, Finset.insert_erase hxe]
    exact ⟨b, (mem_branchVertices_iff hS (hq t).1).2 ⟨Finset.ne_of_mem_erase hbe, he⟩, hxc⟩
  choose germ' hgerm hclos using hex
  have he t a : germ' t a ≠ (θ (ζ t) : E) ∧ IsSingularEdge hL {(θ (ζ t) : E), germ' t a} :=
    (mem_branchVertices_iff hS (hq t).1).1 (hgerm t a)
  have hinj t : Function.Injective (germ' t) := fun a b hab => by
    have h1 := eq_of_along hM hL φ h' h (hζ t).2 (he t a).2 (hd t a).2.1 (hd t b).2.1
      (inter_comm _ _ ▸ hclos t a) (hab ▸ inter_comm _ _ ▸ hclos t b)
    have h2 : germ t a ∈ ({η t, germ t b} : Finset F) := h1 ▸ by simp
    exact (hg.germ_bijOn t).injOn (mem_univ a) (mem_univ b) (by simpa [(hd t a).1] using h2)
  have hgerm_bijOn t : BijOn (germ' t) univ
      (branchVertices (linkEdges hL (θ (ζ t) : E)) : Set E) := by
    refine ⟨fun a _ => hgerm t a, (hinj t).injOn, ?_⟩
    rw [← Finset.coe_univ]
    exact Finset.surjOn_of_injOn_of_card_le _ (fun a _ => hgerm t a) (hinj t).injOn
      (by rw [(hq t).2.card_branch, Finset.card_univ, Fintype.card_fin])
  -- the wings at the nodes
  have hwing (t : σ) {a b : Fin 4} (hab : a ≠ b) {τ : Finset F}
      (hτ : IsWingAt hM η germ t a b τ) : ∃ τ', IsWingAt hL (fun t => θ (ζ t)) germ' t a b τ' ∧
        Matches hL θ φ ({η t, germ t a}, τ) ({(θ (ζ t) : E), germ' t a}, τ') := by
    obtain ⟨τ', h1, h2, h3⟩ := exists_matches_at hL θ h h' (hζ t).1 (hζ t).2 (hd t a).2 (hd t b).2
      (hgerm t a) (hgerm t b) ((hinj t).ne hab) (hclos t a) (hclos t b) hτ.1 hτ.2
    exact ⟨τ', ⟨h1, h2⟩, h3⟩
  refine ⟨fun t => θ (ζ t), germ', hη, hgerm_bijOn, fun t a b hab τ' hτ' => ?_⟩
  obtain ⟨τ, hτ, -⟩ := existsUnique_isWingAt hS' hg.node_bijOn hg.germ_bijOn t hab
  obtain ⟨τ'', hτ'', hm⟩ := hwing t hab hτ
  obtain rfl := (existsUnique_isWingAt hS hη hgerm_bijOn t hab).unique hτ' hτ''
  obtain ⟨ρ, hρ, hl⟩ := hg.wing t a b hab τ hτ
  have hne : (g.partner (t, a)).2 ≠ g.vertexMap (t, a) b := fun e =>
    hab ((g.vertexMap (t, a)).injective ((g.vertexMap_self (t, a)).trans e))
  obtain ⟨ρ', hρ', hm'⟩ := hwing _ hne hρ
  have hw : IsWing hM ({η t, germ t a}, τ) :=
    ⟨(hd t a).2.1, (hd t a).2.2.1, (hd t a).2.2.2, hτ.1⟩
  have hl' := wingLinked_of_matches h h' hw hl hm hm'
  exact ⟨ρ', hρ', hl'⟩

end Published2.Links.DualTriangulation
