import Canon.Lemmas.Links2.Proofs.FacetComplex.Moves
import Canon.Lemmas.Links3.SimplicialComplex.Join
import Canon.Other.Proofs.Lemmas.Topology.FacetComplex.PolygonJoin
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# The join of two cycles

The proofs write the join of two cycles as the list of its facets, each as the number whose binary
digits are its vertices.  This is the official join of the two cycles, as simplicial complexes.

## Main results

* `complexOf_joinFacets`: the complex of the list is the join of the two cycles.
* `mem_joinFacets_iff`: the list consists of the facets of the join.
-/

open Canon.FacetComplex Geometry.AbstractSimplicialComplex SimpleGraph

namespace Published2.Links.FacetComplex

variable {n : ℕ}

/-- The simplices of a cycle, the empty one counted, are the sets of neighbouring vertices. -/
theorem mem_insert_cycle {s : Finset (Fin (n + 1))} :
    s ∈ insert ∅ (ofSimpleGraph (cycleGraph (n + 1))).faces ↔ ∃ i, s ⊆ {i, i + 1} := by
  constructor
  · rintro (rfl | ⟨v, rfl⟩ | ⟨e, he, rfl⟩)
    · exact ⟨0, Finset.empty_subset _⟩
    · exact ⟨v, by simp⟩
    · induction e with | _ u v
      cases n with
      | zero => exact (cycleGraph_one_adj (u := u) (v := v) he).elim
      | succ n =>
        rcases cycleGraph_adj.1 he with h | h
        · exact ⟨v, by rw [← h]; intro k; simp; tauto⟩
        · exact ⟨u, by rw [← h]; intro k; simp⟩
  · rintro ⟨i, h⟩
    refine s.eq_empty_or_nonempty.imp id fun hs => ?_
    refine ((ofSimpleGraph _).isRelLowerSet_faces (a := {i, i + 1}) ?_).2 h hs
    cases n with
    | zero => exact .inl ⟨0, by decide +revert⟩
    | succ n =>
      refine .inr ⟨s(i, i + 1), cycleGraph_adj.2 (.inr (by simp)), ?_⟩
      ext k
      simp

private theorem val_add_one (i : Fin (n + 1)) :
    ((i + 1 : Fin (n + 1)) : ℕ) = (i + 1) % (n + 1) := by
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]

/-- The simplices of the list of the proofs. -/
theorem mem_complexOf_joinFacets {u : Finset ℕ} : u ∈ (complexOf (joinFacets n)).faces ↔
    u.Nonempty ∧ ∃ i j : Fin (n + 1), ∀ k ∈ u,
      k = i ∨ k = (i + 1 : Fin (n + 1)) ∨ k = n + 1 + j ∨ k = n + 1 + (j + 1 : Fin (n + 1)) := by
  simp [mem_complexOf, joinFacets, testBit_maskOf, val_add_one, Fin.exists_iff]

/-- The simplices of the image of a cycle are the images of the sets of neighbouring vertices. -/
private theorem mem_insert_map {f : Fin (n + 1) → ℕ} {r : Finset ℕ} :
    r ∈ insert ∅ (((ofSimpleGraph (cycleGraph (n + 1))).map f).faces) ↔
      ∃ s : Finset (Fin (n + 1)), (∃ i, s ⊆ {i, i + 1}) ∧ s.image f = r := by
  simp_rw [← mem_insert_cycle]
  constructor
  · rintro (rfl | ⟨s, hs, rfl⟩)
    · exact ⟨∅, .inl rfl, rfl⟩
    · exact ⟨s, .inr hs, rfl⟩
  · rintro ⟨s, rfl | hs, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨s, hs, rfl⟩

/-- The list of facets of the proofs is that of the join of two cycles with `n + 1` vertices each,
the vertices of the first being `0, …, n` and those of the second `n + 1, …, 2 n + 1`.  This holds
for all `n`. -/
theorem complexOf_joinFacets (n : ℕ) : complexOf (joinFacets n) =
    Published3.join ((ofSimpleGraph (cycleGraph (n + 1))).map fun i => (i : ℕ))
      ((ofSimpleGraph (cycleGraph (n + 1))).map fun i => n + 1 + (i : ℕ)) := by
  ext u
  refine mem_complexOf_joinFacets.trans (Iff.trans (and_congr_right fun _ => ⟨?_, ?_⟩)
    Published3.mem_join_iff.symm)
  · rintro ⟨i, j, h⟩
    obtain ⟨⟨i', hi⟩, j', hj⟩ : (∃ i', i' = i + 1) ∧ ∃ j', j' = j + 1 := ⟨⟨_, rfl⟩, _, rfl⟩
    rw [← hi, ← hj] at h
    refine ⟨_, _, mem_insert_map.2 ⟨Finset.univ.filter (↑· ∈ u), ⟨i, fun k hk => ?_⟩, rfl⟩,
      mem_insert_map.2 ⟨Finset.univ.filter (n + 1 + ↑· ∈ u), ⟨j, fun k hk => ?_⟩, rfl⟩, ?_⟩
    · have := h _ (Finset.mem_filter.1 hk).2
      simp only [← hi, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    · have := h _ (Finset.mem_filter.1 hk).2
      simp only [← hj, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    · ext k
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter_univ]
      refine ⟨fun hk => ?_, ?_⟩
      · rcases lt_or_ge k (n + 1) with h' | h'
        · exact .inl ⟨⟨k, h'⟩, hk, rfl⟩
        · have := h k hk
          have hlt : k - (n + 1) < n + 1 := by omega
          exact .inr ⟨⟨k - (n + 1), hlt⟩, by simpa [h'] using hk, by simp [h']⟩
      · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> exact hk
  · rintro ⟨_, _, hs, ht, rfl⟩
    obtain ⟨s, ⟨i, hi⟩, rfl⟩ := mem_insert_map.1 hs
    obtain ⟨t, ⟨j, hj⟩, rfl⟩ := mem_insert_map.1 ht
    refine ⟨i, j, fun k hk => ?_⟩
    simp only [Finset.mem_union, Finset.mem_image] at hk
    rcases hk with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · have := hi hk
      simp [Fin.ext_iff] at this
      omega
    · have := hj hk
      simp [Fin.ext_iff] at this
      omega

/-- The list of the proofs consists of the facets of the join, for all `n`. -/
theorem mem_joinFacets_iff {t : ℕ} :
    t ∈ joinFacets n ↔ Maximal (· ∈ (complexOf (joinFacets n)).faces) (vertexSet t) := by
  refine mem_iff_maximal fun t ht => ?_
  have hpair {i i' : Fin (n + 1)} (h : i = i' ∨ i = i' + 1) (h' : i + 1 = i' ∨ i + 1 = i' + 1) :
      (i' = i ∨ i' = i + 1) ∧ (i' + 1 = i ∨ i' + 1 = i + 1) := by
    rcases h with rfl | rfl
    · simp
    · rcases h' with h' | h'
      · simp [h']
      · simp [add_right_cancel h']
  simp only [joinFacets, List.mem_flatMap, List.mem_map, List.mem_range] at ht
  obtain ⟨i, hi, j, hj, rfl⟩ := ht
  lift i to Fin (n + 1) using hi
  lift j to Fin (n + 1) using hj
  rw [← val_add_one, ← val_add_one]
  refine ⟨mem_complexOf_joinFacets.2 ⟨⟨i, by simp [testBit_maskOf]⟩, i, j, fun k hk => ?_⟩,
    fun s hs hts k hk => ?_⟩
  · simpa [testBit_maskOf] using hk
  · obtain ⟨-, i', j', h⟩ := mem_complexOf_joinFacets.1 hs
    have hv {v : ℕ} (hv : v ∈ [(i : ℕ), ↑(i + 1), n + 1 + j, n + 1 + ↑(j + 1)]) : v ∈ s :=
      hts (mem_vertexSet.2 (testBit_maskOf.2 hv))
    have hA {a : Fin (n + 1)} (ha : ↑a ∈ s) : a = i' ∨ a = i' + 1 := by
      have := h _ ha
      generalize i' + 1 = i'', j' + 1 = j'' at this ⊢
      simp only [Fin.ext_iff]
      omega
    have hB {a : Fin (n + 1)} (ha : n + 1 + ↑a ∈ s) : a = j' ∨ a = j' + 1 := by
      have := h _ ha
      generalize i' + 1 = i'', j' + 1 = j'' at this ⊢
      simp only [Fin.ext_iff]
      omega
    have hi := hpair (hA (hv (by simp))) (hA (hv (v := ↑(i + 1)) (by simp)))
    have hj := hpair (hB (hv (by simp))) (hB (hv (v := n + 1 + ↑(j + 1)) (by simp)))
    refine mem_vertexSet.2 (testBit_maskOf.2 ?_)
    rcases h k hk with rfl | rfl | rfl | rfl
    · rcases hi.1 with h | h <;> simp [h]
    · rcases hi.2 with h | h <;> simp [h]
    · rcases hj.1 with h | h <;> simp [h]
    · rcases hj.2 with h | h <;> simp [h]

end Published2.Links.FacetComplex
