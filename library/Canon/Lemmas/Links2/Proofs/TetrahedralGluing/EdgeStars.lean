/-
Connected stars of edges in a set of tetrahedra.
-/
import Canon.Lemmas.Links2.Proofs.TriangleSurface.TetrahedraAdjacency
import Canon.Lemmas.Topology.TetrahedralGluing.EdgesConnected

/-!
# Sets of tetrahedra with connected edge stars

The proofs ask of a finite set of tetrahedra, each given by its four vertices, that a property which
passes between tetrahedra with a common triangle around an edge hold of all the tetrahedra around
this edge, or of none of them.  In official terms the star of every edge is strongly connected in
the complex that the tetrahedra generate.

## Main results

* `Published2.Links.TetrahedralGluing.edgesConnected_iff`: the two conditions agree.
-/

open Finset Published2.Pseudomanifold Published2.SimplicialComplex

namespace Published2.Links.TetrahedralGluing

open _root_.TetrahedralGluing (EdgesConnected SharesAround)
open Published2.Links.TriangleSurface (mem_facets_simplexStar_iff port_tetAdj_iff)

variable {U : Type} {F : Finset (Finset U)}

/-- A finite set `F` of tetrahedra satisfies `TetrahedralGluing.EdgesConnected` exactly when, in the
three-dimensional complex that it generates, the star of every edge is strongly connected. -/
theorem edgesConnected_iff (hF : ∀ s ∈ F, s.card = 4) :
    EdgesConnected F ↔ ∀ e : (generatedBy (F : Set (Finset U))).faces, e.1.card = 2 →
      IsStronglyConnected ((generatedBy (F : Set (Finset U))).simplexStar e) 3 := by
  classical
  constructor
  · rintro h ⟨e, he⟩ h2
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 h2
    obtain ⟨-, t, ht, het⟩ := id he
    refine (SimpleGraph.connected_iff _).2
      ⟨fun a b => ?_, ⟨t, (mem_facets_simplexStar_iff hF).2 ⟨ht, het⟩⟩⟩
    obtain ⟨ha, hea⟩ := (mem_facets_simplexStar_iff hF).1 a.2
    obtain ⟨hb, heb⟩ := (mem_facets_simplexStar_iff hF).1 b.2
    simp only [insert_subset_iff, singleton_subset_iff] at hea heb
    refine (h x y hxy (fun q => ∃ hq, (dualGraph _ 3).Reachable a ⟨q, hq⟩) ?_ a ha b hb
      hea.1 hea.2 heb.1 heb.2 ⟨a.2, .refl _⟩).2
    rintro s hs s' hs' hxs hys hxs' hys' ⟨u, hux, huy, hus, hus'⟩ ⟨_, hr⟩
    obtain ⟨_, h', hss⟩ := (port_tetAdj_iff (c := ⟨{x, y}, he⟩) hF (by simp [h2])).1
      ⟨hs, hs', {x, y, u}, card_eq_three.2 ⟨x, y, u, hxy, hux.symm, huy.symm, rfl⟩,
        by grind, by grind, by grind⟩
    obtain rfl | hss := hss
    exacts [⟨h', hr⟩, ⟨h', hr.trans hss.reachable⟩]
  · intro h x y hxy p hp s hs s' hs' hxs hys hxs' hys' hps
    have he : {x, y} ∈ (generatedBy (F : Set (Finset U))).faces :=
      ⟨insert_nonempty _ _, s, hs, by grind⟩
    have hs₀ := (mem_facets_simplexStar_iff (c := ⟨_, he⟩) hF).2 ⟨hs, by grind⟩
    have hs₁ := (mem_facets_simplexStar_iff (c := ⟨_, he⟩) hF).2 ⟨hs', by grind⟩
    have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).1
      ((h ⟨_, he⟩ (card_pair hxy)).preconnected ⟨s, hs₀⟩ ⟨s', hs₁⟩)
    suffices ∀ b, Relation.ReflTransGen (dualGraph _ 3).Adj ⟨s, hs₀⟩ b → p b from this _ hr
    intro b hb
    induction hb with
    | refl => exact hps
    | @tail a b _ hab ih =>
      obtain ⟨ha, hb, u, hu, hcu, hua, hub⟩ :=
        (port_tetAdj_iff (c := ⟨{x, y}, he⟩) hF (by simp [card_pair hxy])).2
          ⟨a.2, b.2, .inr hab⟩
      obtain ⟨z, hz, hz'⟩ := exists_mem_notMem_of_card_lt_card
        (show ({x, y} : Finset U).card < u.card by rw [card_pair hxy, hu]; norm_num)
      simp only [mem_insert, mem_singleton, not_or] at hz'
      exact hp a ha b hb (hua (hcu (by simp))) (hua (hcu (by simp))) (hub (hcu (by simp)))
        (hub (hcu (by simp))) ⟨z, hz'.1, hz'.2, hua hz, hub hz⟩ ih

end Published2.Links.TetrahedralGluing
