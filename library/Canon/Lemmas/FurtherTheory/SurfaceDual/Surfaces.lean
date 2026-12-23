import Canon.Lemmas.Combinatorics.FinePattern.SurfaceComplex
import Canon.Lemmas.FurtherTheory.SurfaceDual.Fillings
import Canon.Lemmas.SimplicialComplex.Pachner.Faces

/-!
# Triangulated surfaces as fillings

The simplices of a triangulated surface, placed on a type of vertices, are a filling of the curves
on its boundary edges.

## Main results

* `FurtherTheory.SurfaceDual.isFilling_of_surface`: the filling.
-/

open Finset Pachner DefectTQFT FinePattern TopManifold

namespace FurtherTheory.SurfaceDual

section Rename

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {f : W → V} (hf : Function.Injective f)
  {K L : Set (Finset W)}

include hf

/-- The cofaces in a renamed complex. -/
theorem cofaces_rename (e : Finset W) : cofaces (rename f K) (e.image f) = f '' cofaces K e := by
  ext x
  constructor
  · rintro ⟨hx, t, ht, h⟩
    obtain ⟨z, hz, rfl⟩ := mem_image.1 (h.ge (mem_insert_self x _))
    refine ⟨z, ⟨fun hze => hx (mem_image_of_mem f hze), ?_⟩, rfl⟩
    rw [← image_insert] at h
    exact image_injective hf h ▸ ht
  · rintro ⟨z, ⟨hz, hm⟩, rfl⟩
    exact ⟨fun h => hz ((hf.mem_finset_image).1 h), _, hm, image_insert ..⟩

/-- The link in a renamed complex. -/
theorem link_rename_of_injective (e : Finset W) :
    link (rename f K) (e.image f) = rename f (link K e) := by
  ext t
  constructor
  · rintro ⟨hd, s, hs, h⟩
    replace h : s.image f = e.image f ∪ t := h
    have hes : e ⊆ s := (image_subset_image_iff hf).1 (h ▸ subset_union_left)
    refine ⟨s \ e, ⟨disjoint_sdiff, by rwa [union_sdiff_of_subset hes]⟩, ?_⟩
    show (s \ e).image f = t
    rw [image_sdiff _ _ hf, h, union_sdiff_cancel_left hd]
  · rintro ⟨s, ⟨hd, hm⟩, rfl⟩
    exact ⟨(disjoint_image hf).2 hd, _, hm, image_union ..⟩

omit hf [DecidableEq W] in
/-- A vertex of a renamed complex is the image of one. -/
theorem exists_vertex_of_rename (hL : IsFiniteComplex L) {x : V} (hx : {x} ∈ rename f L) :
    ∃ z, {z} ∈ L ∧ f z = x := by
  obtain ⟨t, ht, e⟩ := hx
  replace e : t.image f = {x} := e
  obtain ⟨z, hz, hzx⟩ := mem_image.1 (e.ge (mem_singleton_self x))
  exact ⟨z, hL.mem_of_subset ht (singleton_subset_iff.2 hz), hzx⟩

/-- A renamed graph is a graph. -/
theorem IsGraph.rename (h : IsGraph L) : IsGraph (rename f L) where
  toIsFiniteComplex := h.toIsFiniteComplex.rename f
  card_le := by
    rintro _ ⟨t, ht, rfl⟩
    exact card_image_le.trans (h.card_le t ht)
  spread F hF x y hx hy := by
    obtain ⟨x, hx', rfl⟩ := exists_vertex_of_rename h.toIsFiniteComplex hx
    obtain ⟨y, hy', rfl⟩ := exists_vertex_of_rename h.toIsFiniteComplex hy
    exact h.spread (F ∘ f) (fun z hz w hw => hF _ hz _
      ⟨hf.ne hw.1, _, hw.2, (image_insert f z {w}).trans (by rw [image_singleton])⟩) x y hx' hy'

end Rename

section Surface

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : AbstractSimplicialComplex ι}
  (hK : IsTopologicalManifold 2 K.stdRealization)

omit [Fintype ι] in
/-- The cofaces of an edge are the triangles on it. -/
theorem cofaces_pair {a c : ι} (hne : a ≠ c) :
    cofaces (augment K.toPreAbstractSimplicialComplex) {a, c} = trianglesAt (smallFaces K) a c := by
  ext z
  have e : insert z {a, c} = ({a, c, z} : Finset ι) := by ext; simp; tauto
  simp only [cofaces, trianglesAt, Set.mem_ofPred_eq, mem_insert, mem_singleton, not_or, e,
    mem_augment_iff_of_nonempty (insert_nonempty a {c, z}), and_assoc]
  refine and_congr_right fun h1 => and_congr_right fun h2 => ⟨fun h => ⟨h, Or.inr ?_⟩, And.left⟩
  exact card_eq_three.2 ⟨a, c, z, hne, Ne.symm h1, Ne.symm h2, rfl⟩

include hK

/-- The link of a vertex of a surface is a graph. -/
theorem isGraph_link {w : ι} (hw : {w} ∈ K.faces) :
    IsGraph (link (augment K.toPreAbstractSimplicialComplex) {w}) where
  toIsFiniteComplex := (isFiniteComplex_augment (Set.toFinite _)).link (Or.inr hw)
  card_le := by
    rintro t ⟨hd, ht⟩
    have := card_le_three_of_surface K hK (ht.resolve_left (by simp))
    rw [card_union_of_disjoint hd, card_singleton] at this
    omega
  spread F hF x y hx hy hFx := by
    have hv : ∀ {z}, {z} ∈ link (augment K.toPreAbstractSimplicialComplex) {w} →
        w ≠ z ∧ ({w, z} : Finset ι) ∈ smallFaces K := fun {z} hz => by
      have hwz : w ≠ z := by simpa using hz.1
      exact ⟨hwz, hz.2.resolve_left (by simp), Or.inl (card_pair hwz)⟩
    have key : ∀ {c d : {v // w ≠ v ∧ ({w, v} : Finset ι) ∈ smallFaces K}},
        (linkGraph (smallFaces K) w).Reachable c d → F c.1 → F d.1 := by
      rintro c d ⟨p⟩
      induction p with
      | nil => exact id
      | @cons c d _ h _ ih =>
        refine fun hc => ih (hF _ hc _ ⟨fun e => h.1 (Subtype.ext e.symm), ?_, Or.inr h.2.1⟩)
        simpa using ⟨c.2.1, d.2.1⟩
    exact key (linkGraph_preconnected_of_surface K hK w ⟨x, hv hx⟩ ⟨y, hv hy⟩) hFx

/-- **A triangulated surface is a filling of its boundary edges.** -/
theorem isFilling_of_surface {V : Type*} [DecidableEq V] [Infinite V] {f : ι → V}
    (hf : Function.Injective f) {R : Set (Finset ι)} (hR : ∀ s ∈ R, s ∈ K.faces ∧ s.card = 2)
    (hb : {x : K.stdRealization | ∃ s ∈ R, (x : ι → ℝ) ∈ AbstractSimplicialComplex.closedFace s} =
      TopManifold.boundary 2 K.stdRealization) :
    IsFilling 2 (rename f {s | s = ∅ ∨ ∃ e ∈ R, s ⊆ e})
      (rename f (augment K.toPreAbstractSimplicialComplex)) := by
  set K' := augment K.toPreAbstractSimplicialComplex
  set B := {s | s = ∅ ∨ ∃ e ∈ R, s ⊆ e}
  have hKfin : IsFiniteComplex K' := isFiniteComplex_augment (Set.toFinite _)
  have hBK : B ⊆ K' := by
    rintro s (rfl | ⟨e, he, hse⟩)
    exacts [Or.inl rfl, hKfin.mem_of_subset (Or.inr (hR e he).1) hse]
  have hBfin : IsFiniteComplex B := ⟨Or.inl rfl, fun {s t} hs hts => hs.elim
    (fun h => Or.inl (subset_empty.1 (h ▸ hts))) fun ⟨e, he, h⟩ => Or.inr ⟨e, he, hts.trans h⟩,
    univ, fun _ _ => subset_univ _⟩
  have hpair : ∀ {e : Finset ι}, e ∈ B → e.card = 2 → e ∈ R := by
    rintro e (rfl | ⟨r, hr, her⟩) h2
    · simp at h2
    · rwa [eq_of_subset_of_card_le her ((hR r hr).2.trans h2.symm).le]
  have hadj := rimGraph_adj_iff_of_boundary_eq K hK hR hb
  have hcof : ∀ {a c : ι}, a ≠ c → (cofaces (rename f K') (image f {a, c})).ncard =
      (trianglesAt (smallFaces K) a c).ncard := fun {a c} hne => by
    rw [cofaces_rename hf, cofaces_pair hne, Set.ncard_image_of_injective _ hf]
  refine isFilling_two (hKfin.rename f) (hBfin.rename f) (Set.image_mono hBK) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨s, rfl | hs, rfl⟩
    exacts [by simp, card_image_le.trans (card_le_three_of_surface K hK hs)]
  · rintro _ ⟨s, rfl | ⟨e, he, hs⟩, rfl⟩
    exacts [by simp, card_image_le.trans ((card_le_card hs).trans_eq (hR e he).2)]
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := exists_vertex_of_rename hKfin hx
    rw [← image_singleton, link_rename_of_injective hf]
    exact (isGraph_link hK (hw.resolve_left (by simp))).rename hf
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := exists_vertex_of_rename hKfin hx
    obtain ⟨s, hs, hws, h3⟩ := exists_triangle_superset K hK (hw.resolve_left (by simp))
    obtain ⟨c, hc, hcw⟩ := exists_mem_ne (s := s) (by omega) w
    refine ⟨f c, by simpa [hf.eq_iff] using Ne.symm hcw, {w, c}, hKfin.mem_of_subset (Or.inr hs)
      (insert_subset (singleton_subset_iff.1 hws) (singleton_subset_iff.2 hc)), ?_⟩
    simp
  · rintro _ ⟨e, he, rfl⟩ h2 heB
    rw [card_image_of_injective _ hf] at h2
    obtain ⟨a, c, hne, rfl⟩ := card_eq_two.1 h2
    have he' : ({a, c} : Finset ι) ∈ smallFaces K := ⟨he.resolve_left (by simp), Or.inl h2⟩
    rw [hcof hne]
    have := ncard_trianglesAt_of_surface K hK hne he'
    have h1 : (trianglesAt (smallFaces K) a c).ncard ≠ 1 := fun h => heB
      ⟨_, Or.inr ⟨_, (hadj a c).1 ⟨hne, he', h⟩, subset_rfl⟩, rfl⟩
    omega
  · rintro _ ⟨e, he, rfl⟩ h2
    rw [card_image_of_injective _ hf] at h2
    obtain ⟨a, c, hne, rfl⟩ := card_eq_two.1 h2
    rw [hcof hne]
    exact ((hadj a c).2 (hpair he h2)).2.2
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := exists_vertex_of_rename hBfin hx
    obtain ⟨r, hr, hwr⟩ := hw.resolve_left (by simp)
    obtain ⟨c, hc, hcw⟩ := exists_mem_ne (s := r) (by rw [(hR r hr).2]; norm_num) w
    have e : cofaces B {w} = (rimGraph (smallFaces K)).neighborSet w := by
      ext z
      rw [SimpleGraph.mem_neighborSet, hadj]
      refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => ?_⟩
      · rw [pair_comm]
        exact hpair h2 (card_pair (by simpa using h1))
      · have hne : w ≠ z := fun h' => by simpa [h'] using (hR _ h).2
        exact ⟨by simpa using hne.symm, Or.inr ⟨_, h, by rw [pair_comm]⟩⟩
    rw [← image_singleton, cofaces_rename hf, Set.ncard_image_of_injective _ hf, e]
    exact rimGraph_isCycles_of_surface K hK ⟨c, (hadj w c).2 (hpair (Or.inr ⟨r, hr,
      insert_subset (singleton_subset_iff.1 hwr) (singleton_subset_iff.2 hc)⟩)
      (card_pair hcw.symm))⟩

end Surface

end FurtherTheory.SurfaceDual
