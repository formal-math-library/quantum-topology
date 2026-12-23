import Canon.Lemmas.Graph.Classed.Basic
import Canon.Lemmas.Graph.EdgeListRelabel
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# A second edge beside an edge: the Tutte sum

Doubling an edge of a multigraph composes the weights of the two parallel edges in the Tutte sum
with two weights on every edge (`Graph.tutteSum`).  The sets of edges of the new graph are the
sets `A` of edges of the old one and the sets `A` with the new edge; the new edge joins the ends
of the `i`-th edge, so a set with the new edge has the components of the set with the `i`-th
edge, and one more edge.

## Main results

* `Graph.edgeListComponents_eq_of_forall_mem_iff`: the number of labels left after merging along
  the pairs of an edge list at a set of positions depends only on the set of these pairs.
* `Graph.tutteSum_eq_sum_powerset_range`: the Tutte sum as a sum over sets of natural numbers.
* `Graph.tutteSum_append_getElem`: the Tutte sum of an edge list with a copy of its `i`-th pair
  at the end.
* `Graph.Classed.tutteSum_double`: the Tutte sum of a multigraph with classes after
  `Graph.Classed.double`.
-/

namespace Graph

open Finset

section Merge

variable {α : Type*} [DecidableEq α]

/-- Merging along more pairs leaves at most as many labels. -/
theorem card_image_foldl_mergeLabel_le [Fintype α] {ps ps' : List (α × α)}
    (h : ∀ p ∈ ps, p ∈ ps') :
    (univ.image (ps'.foldl mergeLabel id)).card ≤ (univ.image (ps.foldl mergeLabel id)).card := by
  classical
  have hker : ∀ x y, ps.foldl mergeLabel id x = ps.foldl mergeLabel id y →
      ps'.foldl mergeLabel id x = ps'.foldl mergeLabel id y := fun x y hxy =>
    rel_of_foldl_mergeLabel_eq
      (S := fun u v => ps'.foldl mergeLabel id u = ps'.foldl mergeLabel id v)
      ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩ ps id
      (fun u v huv => congrArg _ huv) (fun p hp => foldl_mergeLabel_fst_eq_snd ps' id (h p hp))
      hxy
  -- the labels after the longer merging are a function of the labels after the shorter one
  have himg : univ.image (ps'.foldl mergeLabel id) = (univ.image (ps.foldl mergeLabel id)).image
      fun c => if hc : ∃ x, ps.foldl mergeLabel id x = c then ps'.foldl mergeLabel id hc.choose
        else c := by
    rw [image_image]
    refine image_congr fun x _ => ?_
    have hx : ∃ y, ps.foldl mergeLabel id y = ps.foldl mergeLabel id x := ⟨x, rfl⟩
    simp only [Function.comp_apply, dif_pos hx]
    exact (hker _ _ hx.choose_spec).symm
  rw [himg]
  exact card_image_le

end Merge

variable {n : ℕ}

/-- A pair is selected from an edge list at a set of positions if it stands at one of them. -/
theorem mem_edgeListSelect_filter {es : List (Fin n × Fin n)} {X : Finset ℕ}
    {p : Fin n × Fin n} :
    p ∈ edgeListSelect es (univ.filter fun j : Fin es.length => (j : ℕ) ∈ X) ↔
      ∃ k ∈ X, ∃ h : k < es.length, es[k] = p := by
  simp only [edgeListSelect, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    mem_filter, mem_univ, decide_eq_true_eq]
  exact ⟨fun ⟨j, hj, hp⟩ => ⟨j, hj, j.2, hp⟩, fun ⟨k, hk, h, hp⟩ => ⟨⟨k, h⟩, hk, hp⟩⟩

/-- The number of labels left after merging along the pairs of an edge list at a set of
positions depends only on the set of these pairs. -/
theorem edgeListComponents_eq_of_forall_mem_iff {es es' : List (Fin n × Fin n)}
    {A : Finset (Fin es.length)} {A' : Finset (Fin es'.length)}
    (h : ∀ p, p ∈ edgeListSelect es A ↔ p ∈ edgeListSelect es' A') :
    edgeListComponents es A = edgeListComponents es' A' :=
  le_antisymm (card_image_foldl_mergeLabel_le fun p hp => (h p).2 hp)
    (card_image_foldl_mergeLabel_le fun p hp => (h p).1 hp)

section Sum

variable {R : Type*} [CommRing R]

/-- The Tutte sum with two weights on every edge as a sum over the sets of natural numbers
below the length of the edge list. -/
theorem tutteSum_eq_sum_powerset_range (a b : R) (es : List (Fin n × Fin n)) (w : ℕ → R × R) :
    tutteSum a b es w = ∑ A ∈ (range es.length).powerset,
      (a - 1) ^ ((n - edgeListComponents es univ) -
          (n - edgeListComponents es (univ.filter fun j : Fin es.length => (j : ℕ) ∈ A))) *
        (b - 1) ^ (A.card -
          (n - edgeListComponents es (univ.filter fun j : Fin es.length => (j : ℕ) ∈ A))) *
          ((∏ i ∈ A, (w i).1) * ∏ i ∈ range es.length \ A, (w i).2) := by
  have hleft : ∀ A : Finset (Fin es.length),
      (univ.filter fun j : Fin es.length => (j : ℕ) ∈ A.map Fin.valEmbedding) = A := fun A => by
    ext j
    simp [Fin.val_inj]
  refine sum_nbij' (fun A => A.map Fin.valEmbedding)
    (fun B => univ.filter fun j : Fin es.length => (j : ℕ) ∈ B) (fun A _ => ?_)
    (fun _ _ => mem_univ _) (fun A _ => hleft A) (fun B hB => ?_) fun A _ => ?_
  · refine mem_powerset.2 fun x hx => ?_
    obtain ⟨j, -, rfl⟩ := mem_map.1 hx
    exact mem_range.2 j.2
  · ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
    exact ⟨fun ⟨j, hj, hx⟩ => hx ▸ hj,
      fun hx => ⟨⟨x, mem_range.1 (mem_powerset.1 hB hx)⟩, hx, rfl⟩⟩
  · have hcompl : range es.length \ A.map Fin.valEmbedding = Aᶜ.map Fin.valEmbedding := by
      ext x
      simp only [mem_sdiff, mem_range, mem_map, mem_compl, Fin.valEmbedding_apply]
      constructor
      · rintro ⟨hx, hxA⟩
        exact ⟨⟨x, hx⟩, fun hA => hxA ⟨_, hA, rfl⟩, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j.2, fun ⟨k, hk, hkj⟩ => hj (Fin.val_injective hkj ▸ hk)⟩
    rw [hleft, card_map, prod_map, hcompl, prod_map]
    rfl

/-- The positions below the length of an edge list select the same pairs from the list and
from the list with one more pair. -/
theorem edgeListComponents_append_of_subset (es : List (Fin n × Fin n)) (e : Fin n × Fin n)
    {X : Finset ℕ} (hX : X ⊆ range es.length) :
    edgeListComponents (es ++ [e]) (univ.filter fun j : Fin (es ++ [e]).length => (j : ℕ) ∈ X) =
      edgeListComponents es (univ.filter fun j : Fin es.length => (j : ℕ) ∈ X) := by
  refine edgeListComponents_eq_of_forall_mem_iff fun p => ?_
  rw [mem_edgeListSelect_filter, mem_edgeListSelect_filter]
  constructor
  · rintro ⟨k, hk, h, rfl⟩
    have hk' : k < es.length := mem_range.1 (hX hk)
    exact ⟨k, hk, hk', (List.getElem_append_left hk').symm⟩
  · rintro ⟨k, hk, h, rfl⟩
    exact ⟨k, hk, by simp; omega, List.getElem_append_left h⟩

/-- With a copy of its `i`-th pair at the end of an edge list, the last position together with
positions below the length selects the same pairs as the `i`-th position with them. -/
theorem edgeListComponents_append_getElem_insert (es : List (Fin n × Fin n)) {i : ℕ}
    (hi : i < es.length) {X : Finset ℕ} (hX : X ⊆ range es.length) :
    edgeListComponents (es ++ [es[i]])
        (univ.filter fun j : Fin (es ++ [es[i]]).length => (j : ℕ) ∈ insert es.length X) =
      edgeListComponents es (univ.filter fun j : Fin es.length => (j : ℕ) ∈ insert i X) := by
  refine edgeListComponents_eq_of_forall_mem_iff fun p => ?_
  rw [mem_edgeListSelect_filter, mem_edgeListSelect_filter]
  constructor
  · rintro ⟨k, hk, h, rfl⟩
    rcases mem_insert.1 hk with rfl | hk
    · exact ⟨i, mem_insert_self _ _, hi, by simp⟩
    · have hk' : k < es.length := mem_range.1 (hX hk)
      exact ⟨k, mem_insert_of_mem hk, hk', (List.getElem_append_left hk').symm⟩
  · rintro ⟨k, hk, h, rfl⟩
    rcases mem_insert.1 hk with rfl | hk
    · exact ⟨es.length, mem_insert_self _ _, by simp, by simp⟩
    · exact ⟨k, mem_insert_of_mem hk, by simp; omega, List.getElem_append_left h⟩

/-- A copy of a pair of an edge list at its end does not change the number of labels left after
merging along all pairs. -/
theorem edgeListComponents_append_getElem_univ (es : List (Fin n × Fin n)) {i : ℕ}
    (hi : i < es.length) :
    edgeListComponents (es ++ [es[i]]) univ = edgeListComponents es univ := by
  refine edgeListComponents_eq_of_forall_mem_iff fun p => ?_
  simp only [edgeListSelect, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    mem_univ, decide_true]
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hj : (j : ℕ) < es.length
    · exact ⟨⟨j, hj⟩, (List.getElem_append_left hj).symm⟩
    · refine ⟨⟨i, hi⟩, ?_⟩
      have hj' : (j : ℕ) = es.length := by
        have := j.2
        simp only [List.length_append, List.length_singleton] at this
        omega
      simp [hj']
  · rintro ⟨j, rfl⟩
    exact ⟨⟨j, j.2.trans_le (by simp)⟩, List.getElem_append_left j.2⟩

/-- **A copy of an edge at the end of an edge list.**  The Tutte sum with two weights on every
edge of an edge list with a copy of its `i`-th pair at the end is the Tutte sum of the list, the
`i`-th edge with the weights of the two edges composed in parallel. -/
theorem tutteSum_append_getElem (a b : R) (es : List (Fin n × Fin n)) {i : ℕ}
    (hi : i < es.length) (w : ℕ → R × R) :
    tutteSum a b (es ++ [es[i]]) w =
      tutteSum a b es (Function.update w i (parWeight b (w i) (w es.length))) := by
  rw [tutteSum_eq_sum_powerset_range, tutteSum_eq_sum_powerset_range]
  have hr : range (es ++ [es[i]]).length = insert es.length (range es.length) := by
    rw [List.length_append, List.length_singleton, range_add_one]
  have key : ∀ f : Finset ℕ → R, ∑ t ∈ (range es.length).powerset, f t =
      ∑ t ∈ ((range es.length).erase i).powerset, (f t + f (insert i t)) := fun f => by
    conv_lhs => rw [← insert_erase (mem_range.2 hi)]
    rw [sum_powerset_insert (notMem_erase i _), sum_add_distrib]
  rw [hr, sum_powerset_insert notMem_range_self, key, key, key, ← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  have ht' : t ⊆ (range es.length).erase i := mem_powerset.1 ht
  have htm : t ⊆ range es.length := ht'.trans (erase_subset _ _)
  have hit : i ∉ t := fun h => notMem_erase i _ (ht' h)
  have hmt : es.length ∉ t := fun h => notMem_range_self (htm h)
  have hitm : insert i t ⊆ range es.length := insert_subset (mem_range.2 hi) htm
  have hmit : es.length ∉ insert i t := fun h => notMem_range_self (hitm h)
  -- the numbers of components
  rw [edgeListComponents_append_getElem_univ es hi, edgeListComponents_append_of_subset es _ htm,
    edgeListComponents_append_of_subset es _ hitm,
    edgeListComponents_append_getElem_insert es hi htm,
    edgeListComponents_append_getElem_insert es hi hitm, insert_idem]
  -- the cardinalities
  rw [card_insert_of_notMem hmit, card_insert_of_notMem hmt, card_insert_of_notMem hit]
  have hrank := sub_edgeListComponents_le_card es
    (univ.filter fun j : Fin es.length => (j : ℕ) ∈ insert i t)
  have hcard : (univ.filter fun j : Fin es.length => (j : ℕ) ∈ insert i t).card ≤ t.card + 1 := by
    rw [← card_insert_of_notMem hit, ← card_map Fin.valEmbedding]
    refine card_le_card fun x hx => ?_
    obtain ⟨j, hj, rfl⟩ := mem_map.1 hx
    exact (mem_filter.1 hj).2
  have hpow : (b - 1) ^ (t.card + 1 + 1 - (n - edgeListComponents es
        (univ.filter fun j : Fin es.length => (j : ℕ) ∈ insert i t))) =
      (b - 1) * (b - 1) ^ (t.card + 1 - (n - edgeListComponents es
        (univ.filter fun j : Fin es.length => (j : ℕ) ∈ insert i t))) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hpow]
  -- the products of the weights
  have hE : i ∈ range es.length \ t := mem_sdiff.2 ⟨mem_range.2 hi, hit⟩
  have hmE : es.length ∉ range es.length \ t := fun h => notMem_range_self (mem_sdiff.1 h).1
  have hmE' : es.length ∉ (range es.length \ t).erase i := fun h => hmE (mem_of_mem_erase h)
  have hC1 : insert es.length (range es.length) \ t = insert es.length (range es.length \ t) :=
    insert_sdiff_of_notMem _ hmt
  have hC2 : insert es.length (range es.length) \ insert i t =
      insert es.length ((range es.length \ t).erase i) := by
    rw [insert_sdiff_of_notMem _ hmit, sdiff_insert]
  have hC3 : insert es.length (range es.length) \ insert es.length t = range es.length \ t := by
    rw [insert_sdiff_insert, sdiff_insert, erase_eq_of_notMem hmE]
  have hC4 : insert es.length (range es.length) \ insert es.length (insert i t) =
      (range es.length \ t).erase i := by
    rw [insert_sdiff_insert, sdiff_insert, sdiff_insert, erase_eq_of_notMem hmE']
  have hC5 : range es.length \ insert i t = (range es.length \ t).erase i := sdiff_insert _ _ _
  have hw1 : ∀ j ∈ t, (Function.update w i (parWeight b (w i) (w es.length)) j).1 = (w j).1 :=
    fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hit)]
  have hw2 : ∀ j ∈ (range es.length \ t).erase i,
      (Function.update w i (parWeight b (w i) (w es.length)) j).2 = (w j).2 :=
    fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [hC1, hC2, hC3, hC4, hC5, prod_insert hmE, prod_insert hmE', prod_insert hmt,
    prod_insert hmit, prod_insert hit, prod_insert hit, ← mul_prod_erase _ _ hE,
    ← mul_prod_erase (range es.length \ t)
      (fun j => (Function.update w i (parWeight b (w i) (w es.length)) j).2) hE,
    prod_congr rfl hw1, prod_congr rfl hw2, Function.update_self]
  simp only [parWeight]
  ring

end Sum

section Double

variable {R : Type*} [CommRing R] {r : ℕ}

/-- **A second edge beside an edge.**  The Tutte sum with two weights on every edge of a
multigraph with a second edge beside the `i`-th is the Tutte sum of the multigraph before, the
`i`-th edge with the weights of the two edges composed in parallel. -/
theorem Classed.tutteSum_double (a b : R) (G : Classed r) {i : ℕ} (hi : i < G.2.length)
    (w : ℕ → R × R) :
    tutteSum a b (G.double i).edges w =
      tutteSum a b G.edges (Function.update w i (parWeight b (w i) (w G.2.length))) := by
  have hi' : i < G.edges.length := by simpa [Classed.edges] using hi
  have h1 : (G.double i).edges = G.edges ++ [G.edges[i]] := by
    simp [Classed.double, Classed.edges, List.getElem?_eq_getElem hi]
  have h2 : G.2.length = G.edges.length := by simp [Classed.edges]
  rw [h1, h2]
  exact tutteSum_append_getElem a b G.edges hi' w

end Double

end Graph
