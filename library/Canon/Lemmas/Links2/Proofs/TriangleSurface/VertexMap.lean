/-
Surfaces and discs of triangles under injective maps of the vertices, and the star of a vertex.
-/
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.StarConnected

/-!
# Surfaces of triangles: renaming the vertices, and stars

Being a surface or a disc of triangles depends only on the pattern of the triangles, not on the
names of the vertices, and the triangles at a vertex of a surface form a disc.

## Main statements

* `Published2.Links.TriangleSurface.isSurface_image`,
  `Published2.Links.TriangleSurface.isDisc_image`: renaming the vertices.
* `Published2.Links.TriangleSurface.isDisc_star`: the star of a vertex.
-/

open Finset Canon.TriangleSurface

namespace Published2.Links.TriangleSurface

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {T : Finset (Finset α)}

private theorem subset_vertices {t : Finset α} (ht : t ∈ T) : t ⊆ vertices T :=
  fun _ hv => mem_vertices.2 ⟨t, ht, hv⟩

private theorem edge_subset {e : Finset α} (he : e ∈ edges T) : e ⊆ vertices T := by
  obtain ⟨t, ht, het⟩ := (mem_edges.1 he).2
  exact het.trans (subset_vertices ht)

private theorem vertices_image (f : α → β) :
    vertices (T.image (Finset.image f)) = (vertices T).image f := by
  simp only [vertices, image_biUnion, biUnion_image, id]

section Image

variable {f : α → β} (hf : Set.InjOn f (vertices T))
include hf

private theorem image_subset_iff {s t : Finset α} (hs : s ⊆ vertices T) (ht : t ⊆ vertices T) :
    s.image f ⊆ t.image f ↔ s ⊆ t := by
  refine ⟨fun h x hx => ?_, image_subset_image⟩
  obtain ⟨y, hy, hyx⟩ := mem_image.1 (h (mem_image_of_mem f hx))
  rwa [← hf (ht hy) (hs hx) hyx]

private theorem injOn_image : Set.InjOn (Finset.image f) {s | s ⊆ vertices T} :=
  fun _ hs _ ht h => Subset.antisymm ((image_subset_iff hf hs ht).1 h.le)
    ((image_subset_iff hf ht hs).1 h.ge)

private theorem edges_image :
    edges (T.image (Finset.image f)) = (edges T).image (Finset.image f) := by
  ext e'
  simp only [mem_edges, mem_image, exists_exists_and_eq_and]
  constructor
  · rintro ⟨h2, t, ht, h⟩
    obtain ⟨e, he, rfl⟩ := subset_image_iff.1 h
    rw [card_image_of_injOn (hf.mono (coe_subset.2 (he.trans (subset_vertices ht))))] at h2
    exact ⟨e, ⟨h2, t, ht, he⟩, rfl⟩
  · rintro ⟨e, ⟨h2, t, ht, he⟩, rfl⟩
    exact ⟨by rw [card_image_of_injOn (hf.mono (coe_subset.2 (he.trans (subset_vertices ht)))), h2],
      t, ht, image_subset_image he⟩

private theorem degree_image {e : Finset α} (he : e ⊆ vertices T) :
    degree (T.image (Finset.image f)) (e.image f) = degree T e := by
  rw [degree, degree, filter_image, card_image_of_injOn ((injOn_image hf).mono fun t ht =>
    subset_vertices (mem_filter.1 ht).1)]
  exact congrArg card (filter_congr fun t ht => image_subset_iff hf he (subset_vertices ht))

/-- Chains of triangles go to chains of triangles. -/
private theorem reflTransGen_image {P : Finset α → Prop} {Q : Finset β → Prop}
    (hPQ : ∀ e, P e → Q (e.image f)) {s t : Finset α}
    (h : Relation.ReflTransGen (Adj T P) s t) :
    Relation.ReflTransGen (Adj (T.image (Finset.image f)) Q) (s.image f) (t.image f) :=
  h.lift _ fun _ _ ⟨ha, hb, e, he, hP, hea, heb⟩ => ⟨mem_image_of_mem _ ha, mem_image_of_mem _ hb,
    e.image f, edges_image hf ▸ mem_image_of_mem _ he, hPQ e hP, image_subset_image hea,
    image_subset_image heb⟩

/-- The image of a surface of triangles under a map that is injective on the vertices is one. -/
theorem isSurface_image (hT : IsSurface T) : IsSurface (T.image (Finset.image f)) where
  card_eq := forall_mem_image.2 fun t ht => by
    rw [card_image_of_injOn (hf.mono (coe_subset.2 (subset_vertices ht))), hT.card_eq t ht]
  degree_le := by
    rw [edges_image hf]
    exact forall_mem_image.2 fun e he => (degree_image hf (edge_subset he)).trans_le
      (hT.degree_le e he)
  star_connected := by
    intro _ _ hs' hvs _ ht' hvt
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hs'
    obtain ⟨t, ht, rfl⟩ := mem_image.1 ht'
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hvs
    obtain ⟨w, hw, hwv⟩ := mem_image.1 hvt
    obtain rfl := hf (subset_vertices ht hw) (subset_vertices hs hv) hwv
    exact reflTransGen_image hf (fun e he => mem_image_of_mem f he)
      (hT.star_connected w s hs hv t ht hw)

/-- The image of a disc of triangles under a map that is injective on the vertices is one. -/
theorem isDisc_image (hT : IsDisc T) : IsDisc (T.image (Finset.image f)) where
  toIsSurface := isSurface_image hf hT.toIsSurface
  connected := ⟨hT.connected.1.image _, forall_mem_image.2 fun s hs => forall_mem_image.2
    fun t ht => reflTransGen_image hf (fun _ _ => trivial) (hT.connected.2 s hs t ht)⟩
  boundary_nonempty := by
    obtain ⟨e, he⟩ := hT.boundary_nonempty
    obtain ⟨he, hd⟩ := mem_filter.1 he
    exact ⟨e.image f, mem_filter.2 ⟨edges_image hf ▸ mem_image_of_mem _ he,
      (degree_image hf (edge_subset he)).trans hd⟩⟩
  eulerChar_eq := by
    rw [← hT.eulerChar_eq, eulerChar, eulerChar, edges_image hf, vertices_image,
      card_image_of_injOn hf,
      card_image_of_injOn ((injOn_image hf).mono fun _ he => edge_subset he),
      card_image_of_injOn ((injOn_image hf).mono fun _ ht => subset_vertices ht)]

/-- A map that is injective on the vertices can be undone. -/
private theorem exists_inverse (hT : ∀ t ∈ T.image (Finset.image f), t.card = 3)
    (hne : T.Nonempty) : ∃ g : β → α, Set.InjOn g (vertices (T.image (Finset.image f))) ∧
      (T.image (Finset.image f)).image (Finset.image g) = T := by
  obtain ⟨t, ht⟩ := hne
  obtain ⟨v, -⟩ := image_nonempty.1 (card_pos.1 (by rw [hT _ (mem_image_of_mem _ ht)]; simp))
  have : Nonempty α := ⟨v⟩
  have h := hf.leftInvOn_invFunOn
  refine ⟨Function.invFunOn f (vertices T), ?_, ?_⟩
  · rw [vertices_image, coe_image]
    exact Function.invFunOn_injOn_image f _
  · rw [image_image]
    refine (image_congr fun t ht => ?_).trans image_id
    rw [Function.comp_apply, image_image]
    exact (image_congr fun v hv => h (subset_vertices ht hv)).trans image_id

/-- A set of triangles is a surface exactly when its image under a map that is injective on the
vertices is one. -/
theorem isSurface_image_iff : IsSurface (T.image (Finset.image f)) ↔ IsSurface T := by
  refine ⟨fun h => ?_, isSurface_image hf⟩
  obtain rfl | hne := T.eq_empty_or_nonempty
  · exact ⟨by simp, by simp [edges], by simp⟩
  · obtain ⟨g, hg, hgT⟩ := exists_inverse hf h.card_eq hne
    exact hgT ▸ isSurface_image hg h

/-- A set of triangles is a disc exactly when its image under a map that is injective on the
vertices is one. -/
theorem isDisc_image_iff : IsDisc (T.image (Finset.image f)) ↔ IsDisc T := by
  refine ⟨fun h => ?_, isDisc_image hf⟩
  obtain ⟨g, hg, hgT⟩ := exists_inverse hf h.card_eq (image_nonempty.1 h.connected.1)
  exact hgT ▸ isDisc_image hg h

end Image

/-- The triangles at a vertex have Euler characteristic one: they form a cone. -/
private theorem eulerChar_star {S : Finset (Finset α)} (h3 : ∀ t ∈ S, t.card = 3) {v : α}
    (hS : ∀ t ∈ S, v ∈ t) (hne : S.Nonempty) : eulerChar S = 1 := by
  have hv : v ∈ vertices S := let ⟨t, ht⟩ := hne; mem_vertices.2 ⟨t, ht, hS t ht⟩
  have he : edges S = ((vertices S).erase v).image (fun w => {v, w}) ∪ S.image (·.erase v) := by
    ext e
    simp only [mem_union, mem_image, mem_edges, mem_erase, mem_vertices]
    refine ⟨fun ⟨h2, t, ht, het⟩ => ?_, ?_⟩
    · by_cases hve : v ∈ e
      · obtain ⟨w, hw⟩ := card_eq_one.1 (show (e.erase v).card = 1 by
          rw [card_erase_of_mem hve, h2])
        obtain ⟨hwv, hwe⟩ := mem_erase.1 (hw ▸ mem_singleton_self w)
        exact .inl ⟨w, ⟨hwv, t, ht, het hwe⟩, by rw [← insert_erase hve, hw]⟩
      · exact .inr ⟨t, ht, (eq_of_subset_of_card_le (subset_erase.2 ⟨het, hve⟩)
          (by rw [card_erase_of_mem (hS t ht), h3 t ht, h2])).symm⟩
    · rintro (⟨w, ⟨hwv, t, ht, hwt⟩, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact ⟨card_pair hwv.symm, t, ht, by simp [insert_subset_iff, hS t ht, hwt]⟩
      · exact ⟨by rw [card_erase_of_mem (hS t ht), h3 t ht], t, ht, erase_subset _ _⟩
  have hdisj : Disjoint (((vertices S).erase v).image fun w => ({v, w} : Finset α))
      (S.image (·.erase v)) := by
    simp only [disjoint_left, mem_image]
    rintro _ ⟨w, -, rfl⟩ ⟨t, -, ht⟩
    exact notMem_erase v t (ht ▸ mem_insert_self v _)
  rw [eulerChar, he, card_union_of_disjoint hdisj, card_image_of_injOn, card_image_of_injOn,
    card_erase_of_mem hv]
  · have := card_pos.2 ⟨v, hv⟩
    omega
  · intro s hs t ht h
    rw [← insert_erase (hS s hs), ← insert_erase (hS t ht)]
    exact congrArg (insert v) h
  · intro a ha b hb h
    have : a ∈ ({v, b} : Finset α) := by simp [← h]
    simpa [(mem_erase.1 ha).1] using this

/-- The triangles at a vertex of a surface form a disc. -/
theorem isDisc_star (hT : IsSurface T) {v : α} (hv : v ∈ vertices T) :
    IsDisc (T.filter (v ∈ ·)) := by
  obtain ⟨t₀, ht₀, hvt₀⟩ := mem_vertices.1 hv
  set S := T.filter (v ∈ ·)
  have hS : ∀ {t}, t ∈ S ↔ t ∈ T ∧ v ∈ t := mem_filter
  have h3 : ∀ t ∈ S, t.card = 3 := fun t ht => hT.card_eq t (hS.1 ht).1
  have hedge : ∀ {e}, e ∈ edges S → e ∈ edges T := fun he =>
    mem_edges.2 ((mem_edges.1 he).imp_right fun ⟨t, ht, h⟩ => ⟨t, (hS.1 ht).1, h⟩)
  refine isDisc_of_eulerChar_eq_one h3 (fun e he => ?_)
    ⟨⟨t₀, hS.2 ⟨ht₀, hvt₀⟩⟩, fun s hs t ht => ?_⟩ ⟨t₀.erase v, ?_⟩
    (eulerChar_star h3 (fun t ht => (hS.1 ht).2) ⟨t₀, hS.2 ⟨ht₀, hvt₀⟩⟩)
  · exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
      (hT.degree_le e (hedge he))
  · refine Relation.ReflTransGen.mono ?_ _ _
      (hT.star_connected v s (hS.1 hs).1 (hS.1 hs).2 t (hS.1 ht).1 (hS.1 ht).2)
    rintro a b ⟨ha, hb, e, he, hve, hea, heb⟩
    exact ⟨hS.2 ⟨ha, hea hve⟩, hS.2 ⟨hb, heb hve⟩, e,
      mem_edges.2 ⟨(mem_edges.1 he).1, a, hS.2 ⟨ha, hea hve⟩, hea⟩, trivial, hea, heb⟩
  · refine mem_filter.2 ⟨mem_edges.2 ⟨by rw [card_erase_of_mem hvt₀, hT.card_eq t₀ ht₀], t₀,
      hS.2 ⟨ht₀, hvt₀⟩, erase_subset _ _⟩, card_eq_one.2 ⟨t₀, ?_⟩⟩
    refine eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨hS.2 ⟨ht₀, hvt₀⟩, erase_subset _ _⟩,
      fun t ht => ?_⟩
    obtain ⟨ht, h⟩ := mem_filter.1 ht
    refine (eq_of_subset_of_card_le ?_ (by rw [h3 t ht, hT.card_eq t₀ ht₀])).symm
    rw [← insert_erase hvt₀]
    exact insert_subset (hS.1 ht).2 h

end Published2.Links.TriangleSurface
