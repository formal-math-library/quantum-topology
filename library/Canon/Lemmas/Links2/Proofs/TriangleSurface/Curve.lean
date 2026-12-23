/-
Curves of interior edges in a triangulated surface.
-/
import Canon.Lemmas.Links2.Proofs.TriangleSurface.BoundaryComplex
import Canon.Lemmas.Links2.SimplicialCurve.OneManifold
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Cut
import Canon.Published2.SimplicialCurve

/-!
# Curves in a set of triangles

The proofs cut a triangulated surface, given by the set `T` of its triangles, along a connected set
`Z` of interior edges of which one ends at each vertex on the boundary and two meet at each of the
other vertices.  These are the sets of edges of the official properly embedded curves.

## Main results

* `Published2.Links.TriangleSurface.isCurve_iff`: the curves agree.
* `Published2.Links.TriangleSurface.exists_complex_eq`: every properly embedded curve arises.
-/

open Finset

namespace Published2.Links.TriangleSurface

open _root_.Published2.Links.SimplicialCurve (neighbours link_eq_iff inf_boundary_iff)
open _root_.Published2.SimplicialCurve (IsProperlyEmbedded)

variable {α : Type*} {T Z : Finset (Finset α)}

/-- A complex of edges has no simplices but vertices and edges. -/
theorem card_le_two (hZ : ∀ e ∈ Z, e.card = 2) (s : Finset α) (hs : s ∈ complex Z) :
    s.card ≤ 2 := by
  obtain ⟨-, e, he, hse⟩ := hs
  exact (card_le_card hse).trans (hZ e he).le

variable [DecidableEq α]

/-- In a complex of edges the neighbours of a vertex are the other ends of its edges. -/
theorem mem_neighbours (hZ : ∀ e ∈ Z, e.card = 2) {v w : α} :
    w ∈ neighbours (complex Z) v ↔ w ≠ v ∧ {v, w} ∈ Z := by
  refine and_congr_right fun hne => ⟨fun ⟨s, ⟨_, e, he, hse⟩, hv, hw⟩ => ?_, fun h =>
    ⟨_, ⟨insert_nonempty _ _, _, h, subset_rfl⟩, by simp, by simp⟩⟩
  rwa [eq_of_subset_of_card_le (insert_subset (hse hv) (singleton_subset_iff.2 (hse hw)))
    (by rw [card_pair hne.symm, hZ e he])]

/-- In a complex of edges a vertex has as many neighbours as edges. -/
theorem ncard_neighbours (hZ : ∀ e ∈ Z, e.card = 2) (v : α) :
    (neighbours (complex Z) v).ncard = (Z.filter (v ∈ ·)).card := by
  have hinj : Set.InjOn (fun w => ({v, w} : Finset α)) (neighbours (complex Z) v) := by
    intro a ha b hb h
    have : a ∈ ({v, b} : Finset α) := (show ({v, a} : Finset α) = {v, b} from h) ▸ by simp
    simpa [ha.1] using this
  rw [← Set.ncard_coe_finset, ← hinj.ncard_image]
  congr 1
  ext e
  simp only [Set.mem_image, mem_neighbours hZ, coe_filter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, ⟨-, h⟩, rfl⟩
    exact ⟨h, by simp⟩
  · rintro ⟨he, hve⟩
    obtain ⟨w, hw⟩ := card_eq_one.1 (show (e.erase v).card = 1 by
      rw [card_erase_of_mem hve, hZ e he])
    have h : {v, w} = e := by rw [← insert_erase hve, hw]
    exact ⟨w, ⟨ne_of_mem_erase (hw ▸ mem_singleton_self w), h ▸ he⟩, h⟩

/-- Any two edges are joined by a chain of edges that meet exactly when any two of their ends are
joined by a path of edges. -/
theorem connected_iff (hZ : ∀ e ∈ Z, e.Nonempty) :
    (∀ e ∈ Z, ∀ f ∈ Z, Relation.ReflTransGen (fun a b => a ∈ Z ∧ b ∈ Z ∧ (a ∩ b).Nonempty) e f) ↔
      ∀ v ∈ (complex Z).vertices, ∀ w ∈ (complex Z).vertices,
        Relation.ReflTransGen (fun x y => ∃ e ∈ complex Z, x ∈ e ∧ y ∈ e) v w := by
  have hmem {e} (he : e ∈ Z) : e ∈ complex Z := ⟨hZ e he, e, he, subset_rfl⟩
  constructor
  · rintro h v ⟨-, e, he, hve⟩ w ⟨-, f, hf, hwf⟩
    rw [singleton_subset_iff] at hve hwf
    have key (f)
        (p : Relation.ReflTransGen (fun a b => a ∈ Z ∧ b ∈ Z ∧ (a ∩ b).Nonempty) e f) :
        ∀ x ∈ f, Relation.ReflTransGen (fun x y => ∃ e ∈ complex Z, x ∈ e ∧ y ∈ e) v x := by
      induction p with
      | refl => exact fun x hx => .single ⟨e, hmem he, hve, hx⟩
      | tail _ hab ih =>
        obtain ⟨-, hb, y, hy⟩ := hab
        rw [mem_inter] at hy
        exact fun x hx => (ih y hy.1).tail ⟨_, hmem hb, hy.2, hx⟩
    exact key f (h e he f hf) w hwf
  · intro h e he f hf
    obtain ⟨v, hv⟩ := hZ e he
    obtain ⟨w, hw⟩ := hZ f hf
    have hvert {u g} (hu : u ∈ g) (hg : g ∈ Z) : u ∈ (complex Z).vertices :=
      ⟨singleton_nonempty u, g, hg, singleton_subset_iff.2 hu⟩
    have key (w) (p : Relation.ReflTransGen (fun x y => ∃ e ∈ complex Z, x ∈ e ∧ y ∈ e) v w) :
        ∀ f ∈ Z, w ∈ f →
          Relation.ReflTransGen (fun a b => a ∈ Z ∧ b ∈ Z ∧ (a ∩ b).Nonempty) e f := by
      induction p with
      | refl => exact fun f hf hw => .single ⟨he, hf, v, mem_inter.2 ⟨hv, hw⟩⟩
      | tail _ hab ih =>
        obtain ⟨s, ⟨-, g, hg, hsg⟩, ha, hb⟩ := hab
        exact fun f hf hw => (ih g hg (hsg ha)).tail ⟨hg, hf, _, mem_inter.2 ⟨hsg hb, hw⟩⟩
    exact key w (h v (hvert hv he) w (hvert hw hf)) f hf hw

/-- **The curves agree**, for every set `T` of triangles: a set `Z` is a curve in the sense of
`Canon.TriangleSurface.IsCurve` exactly when it consists of edges and generates an official properly
embedded curve in the complex of the triangles. -/
theorem isCurve_iff (hT : ∀ t ∈ T, t.card = 3) :
    Canon.TriangleSurface.IsCurve T Z ↔
      (∀ e ∈ Z, e.card = 2) ∧ IsProperlyEmbedded (complex T) (complex Z) := by
  have hcard (e) (he : e ∈ Canon.TriangleSurface.edges T) : e.card = 2 :=
    (Canon.TriangleSurface.mem_edges.1 he).1
  have hb (v : α) : {v} ∈ Pseudomanifold.boundary (complex T) 2 ↔
      v ∈ Canon.TriangleSurface.vertices (Canon.TriangleSurface.boundary T) := by
    rw [boundary_complex hT, singleton_mem_complex]
  constructor
  · intro h
    have hZ (e) (he : e ∈ Z) : e.card = 2 := hcard e (mem_sdiff.1 (h.subset he)).1
    have hne (e) (he : e ∈ Z) : e.Nonempty := card_pos.1 (by rw [hZ e he]; exact two_pos)
    have hdeg (v) (hv : v ∈ (complex Z).vertices) := (ncard_neighbours hZ v).trans
      (h.card_at v (singleton_mem_complex.1 hv))
    have hnb (v) (hv : v ∈ (complex Z).vertices) : ∃ a b, neighbours (complex Z) v = {a, b} := by
      have h1 := hdeg v hv
      split_ifs at h1
      · obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 h1
        exact ⟨a, a, by simpa using ha⟩
      · obtain ⟨a, b, -, hab⟩ := Set.ncard_eq_two.1 h1
        exact ⟨a, b, hab⟩
    refine ⟨hZ, ⟨?_, ?_, ?_, (connected_iff hne).1 h.connected, ?_, ?_⟩⟩
    · rintro s ⟨hs, e, he, hse⟩
      obtain ⟨-, t, ht, het⟩ := Canon.TriangleSurface.mem_edges.1 (mem_sdiff.1 (h.subset he)).1
      exact ⟨hs, t, ht, hse.trans het⟩
    · exact (Z.biUnion powerset).finite_toSet.subset fun s ⟨_, e, he, hse⟩ =>
        mem_biUnion.2 ⟨e, he, mem_powerset.2 hse⟩
    · obtain ⟨e, he⟩ := h.nonempty
      obtain ⟨v, hv⟩ := hne e he
      exact ⟨v, singleton_nonempty v, e, he, singleton_subset_iff.2 hv⟩
    · exact (link_eq_iff _).2 ⟨card_le_two hZ, hnb⟩
    · refine (inf_boundary_iff (card_le_two hZ) hnb).2 ⟨fun e he h2 => ?_, fun v hv => ?_⟩
      · rw [mem_boundary_complex_iff hT h2]
        exact (mem_sdiff.1 (h.subset ((mem_complex_iff_mem hZ two_ne_zero h2).1 he))).2
      · rw [hb, hdeg v hv]
        exact ⟨fun h => if_pos h, fun h => if_neg h⟩
  · rintro ⟨hZ, h⟩
    have hne (e) (he : e ∈ Z) : e.Nonempty := card_pos.1 (by rw [hZ e he]; exact two_pos)
    obtain ⟨h1, h2⟩ := (inf_boundary_iff (card_le_two hZ) ((link_eq_iff _).1 h.link_eq).2).1
      h.inf_boundary
    refine ⟨fun e he => mem_sdiff.2 ⟨?_, ?_⟩, ?_, (connected_iff hne).2 h.connected, fun v hv => ?_⟩
    · exact (mem_complex_iff_mem_edges (hZ e he)).1 (h.le ⟨hne e he, e, he, subset_rfl⟩)
    · rw [← mem_boundary_complex_iff hT (hZ e he)]
      exact h1 e ⟨hne e he, e, he, subset_rfl⟩ (hZ e he)
    · obtain ⟨v, -, e, he, -⟩ := h.nonempty
      exact ⟨e, he⟩
    · rw [← ncard_neighbours hZ]
      have := h2 v (singleton_mem_complex.2 hv)
      rw [hb] at this
      split_ifs with hv
      · exact this.1 hv
      · exact this.2 hv

omit [DecidableEq α] in
/-- **Every properly embedded curve arises**: in every simplicial complex it is generated by a
finite set of edges. -/
theorem exists_complex_eq {K C : PreAbstractSimplicialComplex α} (h : IsProperlyEmbedded K C) :
    ∃ Z : Finset (Finset α), (∀ e ∈ Z, e.card = 2) ∧ complex Z = C := by
  refine ⟨h.finite.toFinset.filter (·.card = 2), fun e he => (mem_filter.1 he).2,
    SetLike.ext fun s => ⟨?_, fun hs => ?_⟩⟩
  · rintro ⟨hs, e, he, hse⟩
    exact (C.isRelLowerSet_faces (h.finite.mem_toFinset.1 (mem_filter.1 he).1)).2 hse hs
  · have hs0 := (C.isRelLowerSet_faces hs).1
    obtain ⟨h2, hnb⟩ := (link_eq_iff C).1 h.link_eq
    obtain h1 | h1 := (h2 s hs).lt_or_eq
    · obtain ⟨v, rfl⟩ := card_eq_one.1 (show s.card = 1 by have := card_pos.2 hs0; omega)
      obtain ⟨a, b, hab⟩ := hnb v hs
      obtain ⟨ha, e, he, hve, hae⟩ : a ∈ neighbours C v := hab ▸ Set.mem_insert a _
      refine ⟨hs0, e, mem_filter.2 ⟨h.finite.mem_toFinset.2 he, le_antisymm (h2 e he) ?_⟩,
        singleton_subset_iff.2 hve⟩
      exact one_lt_card.2 ⟨a, hae, v, hve, ha⟩
    · exact ⟨hs0, s, mem_filter.2 ⟨h.finite.mem_toFinset.2 hs, h1⟩, subset_rfl⟩

end Published2.Links.TriangleSurface
