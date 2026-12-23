import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.BoundaryCycles
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Regions

/-!
# Vertex links in a set of tetrahedra

For a finite set of tetrahedra the triangles opposite a vertex form the link of the vertex. If the
simplices round each simplex have the signed counts of a three-manifold, the links are spheres and
discs. Both properties are kept when the vertices are renamed.

## Main results

* `Published2.Links.TriangleSurface.hasVertexLinks_of_isThreeManifoldComplex`: the links.
* `Published2.Links.TriangleSurface.hasVertexLinks_image`,
  `Published2.Links.TriangleSurface.isThreeManifoldComplex_image`: other names for the vertices.
-/

open Finset Canon.TriangleSurface

namespace Published2.Links.TriangleSurface

variable {α : Type*} [DecidableEq α] {Q : Finset (Finset α)}

/-- The triangles opposite `v` in the tetrahedra at `v`. -/
theorem mem_link {v : α} {t : Finset α} :
    t ∈ (Q.filter (v ∈ ·)).image (·.erase v) ↔ v ∉ t ∧ insert v t ∈ Q := by
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨q, ⟨hq, hv⟩, rfl⟩
    exact ⟨notMem_erase v q, by rwa [insert_erase hv]⟩
  · rintro ⟨hv, h⟩
    exact ⟨_, ⟨h, mem_insert_self v t⟩, erase_insert hv⟩

/-- The alternating count of the simplices round a vertex is the Euler characteristic of the
triangles opposite it, less one. -/
theorem starCount_singleton (h4 : ∀ q ∈ Q, q.card = 4) {v : α} (hv : v ∈ vertices Q) :
    starCount Q {v} = eulerChar ((Q.filter (v ∈ ·)).image (·.erase v)) - 1 := by
  set L := (Q.filter (v ∈ ·)).image (·.erase v) with hL
  have h3 : ∀ t ∈ L, t.card = 3 := fun t ht => by
    obtain ⟨hvt, ht⟩ := mem_link.1 ht
    have := h4 _ ht
    rw [card_insert_of_notMem hvt] at this
    omega
  have hset : (simplices Q).filter ({v} ⊆ ·) = (insert ∅ (simplices L)).image (insert v) := by
    ext s
    simp only [mem_filter, singleton_subset_iff, mem_image, mem_insert, mem_simplices]
    constructor
    · rintro ⟨⟨-, q, hq, hsq⟩, hvs⟩
      refine ⟨s.erase v, ?_, insert_erase hvs⟩
      refine (s.erase v).eq_empty_or_nonempty.imp_right fun hne => ⟨hne, q.erase v, ?_,
        erase_subset_erase v hsq⟩
      exact mem_link.2 ⟨notMem_erase v q, by rwa [insert_erase (hsq hvs)]⟩
    · rintro ⟨t, rfl | ⟨-, u, hu, htu⟩, rfl⟩
      · obtain ⟨q, hq, hvq⟩ := mem_vertices.1 hv
        exact ⟨⟨insert_nonempty _ _, q, hq, by simpa using hvq⟩, mem_insert_self _ _⟩
      · exact ⟨⟨insert_nonempty _ _, _, (mem_link.1 hu).2, insert_subset_insert v htu⟩,
          mem_insert_self _ _⟩
  have hnot : ∀ t ∈ insert ∅ (simplices L), v ∉ t := by
    intro t ht hvt
    rcases mem_insert.1 ht with rfl | ht
    · exact notMem_empty v hvt
    · obtain ⟨-, u, hu, htu⟩ := mem_simplices.1 ht
      exact (mem_link.1 hu).1 (htu hvt)
  rw [starCount, alternatingCount, hset, sum_image fun s hs t ht h => by
      rw [← erase_insert (hnot s hs), ← erase_insert (hnot t ht), h],
    sum_congr rfl (g := fun t => -(-1 : ℤ) ^ t.card) fun t ht => by
      rw [card_insert_of_notMem (hnot t ht), pow_succ, mul_neg_one],
    sum_insert (by simp [mem_simplices]), sum_neg_distrib]
  have := alternatingCount_simplices_triangles h3
  rw [alternatingCount] at this
  rw [this]
  simp
  ring

/-- In a set of tetrahedra with the local structure of a three-manifold the links of the vertices
are spheres and discs. -/
theorem hasVertexLinks_of_isThreeManifoldComplex (hQ : IsThreeManifoldComplex Q) :
    HasVertexLinks Q := by
  intro v hv
  have hstep : ∀ (c : Finset α) (P : Finset α → Prop), v ∈ c →
      (∀ u : Finset α, c ⊆ u → P (u.erase v)) → ∀ q q', TetAdj Q c q q' →
        Adj ((Q.filter (v ∈ ·)).image (·.erase v)) P (q.erase v) (q'.erase v) := by
    rintro c P hvc hP q q' ⟨hq, hq', u, hu, hcu, huq, huq'⟩
    have hmem : ∀ q ∈ Q, u ⊆ q → q.erase v ∈ (Q.filter (v ∈ ·)).image (·.erase v) :=
      fun q hq huq => mem_link.2 ⟨notMem_erase v q, by rwa [insert_erase (huq (hcu hvc))]⟩
    exact ⟨hmem q hq huq, hmem q' hq' huq', u.erase v,
      mem_edges.2 ⟨by rw [card_erase_of_mem (hcu hvc), hu], _, hmem q hq huq,
        erase_subset_erase v huq⟩, hP u hcu, erase_subset_erase v huq, erase_subset_erase v huq'⟩
  have hjoin : ∀ (c : Finset α) (P : Finset α → Prop), v ∈ c → c.card ≤ 2 →
      (∀ u : Finset α, c ⊆ u → P (u.erase v)) →
      ∀ s ∈ (Q.filter (v ∈ ·)).image (·.erase v), c ⊆ insert v s →
        ∀ t ∈ (Q.filter (v ∈ ·)).image (·.erase v), c ⊆ insert v t →
          Relation.ReflTransGen (Adj ((Q.filter (v ∈ ·)).image (·.erase v)) P) s t := by
    intro c P hvc hc hP s hs hcs t ht hct
    obtain ⟨hvs, hs⟩ := mem_link.1 hs
    obtain ⟨hvt, ht⟩ := mem_link.1 ht
    have := Relation.ReflTransGen.lift (fun q => q.erase v) (hstep c P hvc hP) _ _
      (hQ.star_connected c ⟨v, hvc⟩ hc _ hs hcs _ ht hct)
    change Relation.ReflTransGen _ ((insert v s).erase v) ((insert v t).erase v) at this
    rwa [erase_insert hvs, erase_insert hvt] at this
  refine ⟨⟨fun t ht => ?_, fun e he => ?_, fun w s hs hws t ht hwt => ?_⟩,
    ⟨?_, fun s hs t ht => ?_⟩, ?_⟩
  · obtain ⟨hvt, ht⟩ := mem_link.1 ht
    have := hQ.card_eq _ ht
    rw [card_insert_of_notMem hvt] at this
    omega
  · obtain ⟨hve, hc, -⟩ := mem_edges_link.1 he
    rw [degree_link hve]
    exact hQ.degree_le _ (by rw [card_insert_of_notMem hve, hc])
  · have hwv : w ≠ v := fun h => (mem_link.1 hs).1 (h ▸ hws)
    exact hjoin {v, w} (w ∈ ·) (by simp) card_le_two
      (fun u hu => mem_erase.2 ⟨hwv, hu (by simp)⟩) s hs (by simp [insert_subset_iff, hws]) t ht
      (by simp [insert_subset_iff, hwt])
  · obtain ⟨q, hq, hvq⟩ := mem_vertices.1 hv
    exact ⟨q.erase v, mem_image.2 ⟨q, mem_filter.2 ⟨hq, hvq⟩, rfl⟩⟩
  · exact hjoin {v} (fun _ => True) (by simp) (by simp) (fun _ _ => trivial) s hs (by simp) t ht
      (by simp)
  · have hvs : {v} ∈ simplices Q := by
      obtain ⟨q, hq, hvq⟩ := mem_vertices.1 hv
      exact mem_simplices.2 ⟨singleton_nonempty v, q, hq, singleton_subset_iff.2 hvq⟩
    have hχ := starCount_singleton hQ.card_eq hv
    have hb : (boundary ((Q.filter (v ∈ ·)).image (·.erase v))).Nonempty ↔
        IsBoundaryFace Q {v} := by
      constructor
      · rintro ⟨e, he⟩
        obtain ⟨he, hd⟩ := mem_boundary.1 he
        obtain ⟨hve, hc, -⟩ := mem_edges_link.1 he
        exact ⟨insert v e, by rw [card_insert_of_notMem hve, hc], by simp, degree_link hve ▸ hd⟩
      · rintro ⟨u, hu, hvu, hd⟩
        rw [singleton_subset_iff] at hvu
        obtain ⟨q, hq⟩ := card_pos.1 (show 0 < (Q.filter (u ⊆ ·)).card by
          rw [← degree, hd]; exact one_pos)
        refine ⟨u.erase v, mem_boundary.2 ⟨mem_edges_link.2 ⟨notMem_erase v u,
          by rw [card_erase_of_mem hvu, hu], q, (mem_filter.1 hq).1, ?_⟩, ?_⟩⟩
        · rw [insert_erase hvu]
          exact (mem_filter.1 hq).2
        · rw [degree_link (notMem_erase v u), insert_erase hvu, hd]
    split_ifs with h
    · rw [hQ.starCount_of_boundary _ hvs (by simp) (hb.1 h)] at hχ
      omega
    · rw [hQ.starCount_of_interior _ hvs (by simp) (mt hb.2 h)] at hχ
      omega

section Image

variable {β : Type*} [DecidableEq β] {r : α → β}

/-- Under a map that is one-to-one on the vertices, images of simplices lie in each other exactly
when the simplices do. -/
theorem image_subset_image_iff_of_injOn (hr : Set.InjOn r (vertices Q)) {s t : Finset α}
    (hs : s ⊆ vertices Q) (ht : t ⊆ vertices Q) : s.image r ⊆ t.image r ↔ s ⊆ t := by
  refine ⟨fun h x hx => ?_, image_subset_image⟩
  obtain ⟨y, hy, hxy⟩ := mem_image.1 (h (mem_image_of_mem r hx))
  exact hr (ht hy) (hs hx) hxy ▸ hy

/-- The link of a vertex in a relabelled set of tetrahedra is the relabelled link. -/
theorem link_image (hr : Set.InjOn r (vertices Q)) {v : α} (hv : v ∈ vertices Q) :
    ((Q.image (Finset.image r)).filter (r v ∈ ·)).image (·.erase (r v)) =
      ((Q.filter (v ∈ ·)).image (·.erase v)).image (Finset.image r) := by
  have hmem : ∀ q ∈ Q, r v ∈ q.image r ↔ v ∈ q := fun q hq => by
    rw [← singleton_subset_iff, ← image_singleton, image_subset_image_iff_of_injOn hr
      (singleton_subset_iff.2 hv) (fun x hx => mem_vertices.2 ⟨q, hq, hx⟩), singleton_subset_iff]
  rw [filter_image, image_image, image_image, filter_congr hmem]
  refine image_congr fun q hq => ?_
  obtain ⟨hq, hvq⟩ := mem_filter.1 (mem_coe.1 hq)
  ext y
  simp only [Function.comp_apply, mem_erase, mem_image]
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    exact ⟨x, ⟨fun h => hy (h ▸ rfl), hx⟩, rfl⟩
  · rintro ⟨x, ⟨hxv, hx⟩, rfl⟩
    exact ⟨fun h => hxv (hr (mem_vertices.2 ⟨q, hq, hx⟩) hv h), x, hx, rfl⟩

/-- A relabelled set of tetrahedra has spheres and discs as links when the set has. -/
theorem hasVertexLinks_image (hr : Set.InjOn r (vertices Q)) (h : HasVertexLinks Q) :
    HasVertexLinks (Q.image (Finset.image r)) := by
  intro w hw
  rw [vertices_image] at hw
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
  have hr' : Set.InjOn r (vertices ((Q.filter (v ∈ ·)).image (·.erase v))) := by
    refine hr.mono fun x hx => ?_
    obtain ⟨t, ht, hxt⟩ := mem_vertices.1 (mem_coe.1 hx)
    exact mem_vertices.2 ⟨_, (mem_link.1 ht).2, mem_insert_of_mem hxt⟩
  obtain ⟨h1, h2, h3⟩ := h v hv
  rw [link_image hr hv, boundary_image hr', eulerChar_image hr', h3]
  exact ⟨h1.image hr', h2.image hr', by simp only [image_nonempty]⟩

/-- The simplices of a relabelled set of tetrahedra. -/
theorem simplices_image : simplices (Q.image (Finset.image r)) =
    (simplices Q).image (Finset.image r) := by
  ext s
  simp only [mem_simplices, mem_image]
  constructor
  · rintro ⟨hs, _, ⟨q, hq, rfl⟩, hsq⟩
    obtain ⟨t, ht, rfl⟩ := subset_image_iff.1 hsq
    exact ⟨t, ⟨image_nonempty.1 hs, q, hq, ht⟩, rfl⟩
  · rintro ⟨t, ⟨ht, q, hq, htq⟩, rfl⟩
    exact ⟨ht.image r, _, ⟨q, hq, rfl⟩, image_subset_image htq⟩

/-- A relabelled set of tetrahedra has the local structure of a three-manifold when the set has. -/
theorem isThreeManifoldComplex_image (hr : Set.InjOn r (vertices Q))
    (h : IsThreeManifoldComplex Q) : IsThreeManifoldComplex (Q.image (Finset.image r)) := by
  have hV : ∀ q ∈ Q, q ⊆ vertices Q := fun q hq x hx => mem_vertices.2 ⟨q, hq, hx⟩
  have hsimp : ∀ s ∈ simplices Q, s ⊆ vertices Q := fun s hs => by
    obtain ⟨-, q, hq, hsq⟩ := mem_simplices.1 hs
    exact hsq.trans (hV q hq)
  have hcard : ∀ s ⊆ vertices Q, (s.image r).card = s.card := fun s hs =>
    card_image_of_injOn (hr.mono (coe_subset.2 hs))
  have hinj : Set.InjOn (Finset.image r) {s | s ⊆ vertices Q} := fun s hs t ht hst =>
    subset_antisymm ((image_subset_image_iff_of_injOn hr hs ht).1 hst.subset)
      ((image_subset_image_iff_of_injOn hr ht hs).1 hst.superset)
  have hdeg : ∀ s ⊆ vertices Q, degree (Q.image (Finset.image r)) (s.image r) = degree Q s := by
    intro s hs
    rw [degree, degree, filter_image, card_image_of_injOn (hinj.mono fun q hq =>
      hV q (mem_filter.1 (mem_coe.1 hq)).1)]
    exact congrArg card (filter_congr fun q hq => image_subset_image_iff_of_injOn hr hs (hV q hq))
  have hlift : ∀ u : Finset β, degree (Q.image (Finset.image r)) u ≠ 0 →
      ∃ s ⊆ vertices Q, s.image r = u := by
    intro u hu
    obtain ⟨p, hp⟩ := card_pos.1 (Nat.pos_of_ne_zero hu)
    obtain ⟨hp, hup⟩ := mem_filter.1 hp
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
    obtain ⟨s, hs, rfl⟩ := subset_image_iff.1 hup
    exact ⟨s, hs.trans (hV q hq), rfl⟩
  have hstar : ∀ s ∈ simplices Q,
      starCount (Q.image (Finset.image r)) (s.image r) = starCount Q s := by
    intro s hs
    rw [starCount, starCount, alternatingCount, alternatingCount, simplices_image, filter_image,
      sum_image fun a ha b hb hab => hinj (hsimp a (mem_filter.1 ha).1)
        (hsimp b (mem_filter.1 hb).1) hab,
      filter_congr fun t ht => image_subset_image_iff_of_injOn hr (hsimp s hs) (hsimp t ht)]
    exact sum_congr rfl fun t ht => by rw [hcard t (hsimp t (mem_filter.1 ht).1)]
  have hface : ∀ s ∈ simplices Q,
      IsBoundaryFace (Q.image (Finset.image r)) (s.image r) ↔ IsBoundaryFace Q s := by
    intro s hs
    constructor
    · rintro ⟨u, hu, hsu, hd⟩
      obtain ⟨t, ht, rfl⟩ := hlift u (by rw [hd]; exact one_ne_zero)
      exact ⟨t, (hcard t ht).symm.trans hu,
        (image_subset_image_iff_of_injOn hr (hsimp s hs) ht).1 hsu, (hdeg t ht).symm.trans hd⟩
    · rintro ⟨u, hu, hsu, hd⟩
      have huV : u ⊆ vertices Q := by
        obtain ⟨q, hq⟩ := card_pos.1 (show 0 < (Q.filter (u ⊆ ·)).card by
          rw [← degree, hd]; exact one_pos)
        exact (mem_filter.1 hq).2.trans (hV q (mem_filter.1 hq).1)
      exact ⟨u.image r, (hcard u huV).trans hu, image_subset_image hsu, (hdeg u huV).trans hd⟩
  refine ⟨fun p hp => ?_, fun u hu => ?_, fun c hc hc2 p hp hcp p' hp' hcp' => ?_,
    fun c hc hc2 hb => ?_, fun c hc hc2 hb => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
    rw [hcard q (hV q hq), h.card_eq q hq]
  · by_cases hd : degree (Q.image (Finset.image r)) u = 0
    · omega
    · obtain ⟨s, hs, rfl⟩ := hlift u hd
      rw [hdeg s hs]
      exact h.degree_le s ((hcard s hs).symm.trans hu)
  · obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
    obtain ⟨q', hq', rfl⟩ := mem_image.1 hp'
    obtain ⟨s, hs, rfl⟩ := subset_image_iff.1 hcp
    have hsV := hs.trans (hV q hq)
    have hs' := (image_subset_image_iff_of_injOn hr hsV (hV q' hq')).1 hcp'
    refine Relation.ReflTransGen.lift (Finset.image r) ?_ _ _
      (h.star_connected s (image_nonempty.1 hc) (hcard s hsV ▸ hc2) q hq hs q' hq' hs')
    rintro a b ⟨ha, hb, u, hu, hsu, hua, hub⟩
    exact ⟨mem_image_of_mem _ ha, mem_image_of_mem _ hb, u.image r,
      (hcard u (hua.trans (hV a ha))).trans hu, image_subset_image hsu, image_subset_image hua,
      image_subset_image hub⟩
  · rw [simplices_image] at hc
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hc
    rw [hstar s hs]
    exact h.starCount_of_boundary s hs (hcard s (hsimp s hs) ▸ hc2) ((hface s hs).1 hb)
  · rw [simplices_image] at hc
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hc
    rw [hstar s hs]
    exact h.starCount_of_interior s hs (hcard s (hsimp s hs) ▸ hc2) (mt (hface s hs).2 hb)

end Image

end Published2.Links.TriangleSurface
