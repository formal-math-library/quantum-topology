import Canon.Lemmas.Links2.Pseudomanifold.DualGraph
import Canon.Lemmas.Port.Combinatorics.TriangleSurface.Tetrahedra
import Canon.Published2.SimplicialComplex.Generated

/-!
# Neighbours among the tetrahedra at a simplex

The proofs call two tetrahedra of a finite set neighbours at a simplex `c` when they share a
triangle that contains `c`. These are the neighbours in the dual graph of the star of `c`.

## Main results

* `Published2.Links.TriangleSurface.mem_facets_simplexStar_iff`: the tetrahedra of the star.
* `Published2.Links.TriangleSurface.port_tetAdj_iff`: the neighbours agree.
-/

open Finset Published2.Pseudomanifold Published2.SimplicialComplex

namespace Published2.Links.TriangleSurface

variable {α : Type*} [DecidableEq α] {Q : Finset (Finset α)}
  {c : (generatedBy (Q : Set (Finset α))).faces} {q q' : Finset α}

omit [DecidableEq α] in
/-- The tetrahedra of the star of a simplex `c` are the given tetrahedra that contain `c`. -/
theorem mem_facets_simplexStar_iff (hQ : ∀ q ∈ Q, q.card = 4) :
    q ∈ PureComplex.facets ((generatedBy (Q : Set (Finset α))).simplexStar c) 3 ↔
      q ∈ Q ∧ c.1 ⊆ q := by
  constructor
  · rintro ⟨⟨-, u, ⟨-, p, hp, hup⟩, hcu, hqu⟩, h4⟩
    obtain rfl : q = p := eq_of_subset_of_card_le (hqu.trans hup) (by rw [hQ p hp, h4])
    exact ⟨hp, hcu.trans hup⟩
  · rintro ⟨hq, hcq⟩
    have hne : q.Nonempty := card_pos.1 (by rw [hQ q hq]; norm_num)
    exact ⟨⟨hne, q, ⟨hne, q, hq, subset_rfl⟩, hcq, subset_rfl⟩, hQ q hq⟩

/-- **Neighbours at a simplex.** For every finite set `Q` of tetrahedra and every simplex `c` with
at most three vertices, two sets are neighbours at `c` in the sense of
`Port.TriangleSurface.TetAdj` exactly when they are equal or neighbouring nodes of the dual graph of
the star of `c` in the three-dimensional complex that `Q` generates. -/
theorem port_tetAdj_iff (hQ : ∀ q ∈ Q, q.card = 4) (hc : c.1.card ≤ 3) :
    Port.TriangleSurface.TetAdj Q c q q' ↔
      ∃ (h : q ∈ PureComplex.facets ((generatedBy (Q : Set (Finset α))).simplexStar c) 3)
        (h' : q' ∈ PureComplex.facets ((generatedBy (Q : Set (Finset α))).simplexStar c) 3),
        q = q' ∨ (dualGraph ((generatedBy (Q : Set (Finset α))).simplexStar c) 3).Adj
          ⟨q, h⟩ ⟨q', h'⟩ := by
  constructor
  · rintro ⟨hq, hq', u, hu, hcu, huq, huq'⟩
    have h := (mem_facets_simplexStar_iff (c := c) hQ).2 ⟨hq, hcu.trans huq⟩
    exact ⟨h, (mem_facets_simplexStar_iff hQ).2 ⟨hq', hcu.trans huq'⟩,
      or_iff_not_imp_left.2 fun hne =>
        ⟨fun e => hne (congrArg Subtype.val e), u, ⟨⟨q, h, huq⟩, hu⟩, huq, huq'⟩⟩
  · rintro ⟨h, h', hadj⟩
    obtain ⟨hq, hcq⟩ := (mem_facets_simplexStar_iff hQ).1 h
    obtain ⟨hq', hcq'⟩ := (mem_facets_simplexStar_iff hQ).1 h'
    rcases hadj with rfl | hadj
    · obtain ⟨u, hcu, huq, hu⟩ := exists_subsuperset_card_eq hcq hc (by rw [hQ q hq]; norm_num)
      exact ⟨hq, hq', u, hu, hcu, huq, huq⟩
    · exact ⟨hq, hq', q ∩ q', (dualGraph_adj_iff _ _).1 hadj, subset_inter hcq hcq',
        inter_subset_left, inter_subset_right⟩

end Published2.Links.TriangleSurface
