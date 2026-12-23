import Canon.Lemmas.Complexity.CoordinateSumBound
import Canon.Lemmas.Graph.Classed.Models
import Canon.Lemmas.Graph.EdgeListPotts

/-!
# The cluster sum of a multigraph with classes: a list given by a function, and its word

Two facts about `Graph.Classed.pottsConn`, the cluster sum normalised by the components.

* `Graph.Classed.pow_mul_pottsConn_ofFn`: for a multigraph whose edges are the values of a
  function on `Fin m`, the cluster sum times `q ^ k(E)` is a sum over the sets of indices, the
  components counted as classes of the vertices under the joins of the ends.
* `Graph.Classed.exists_polynomial_length_coordinateCode_pottsConn_le`: in a field with a finite
  basis over `ℚ`, the word that writes the cluster sum with fixed `q` and fixed weights has
  length at most a polynomial in the number of edges, whatever the number of vertices.
* `Graph.Classed.exists_polynomial_length_coordinateCode_pottsForest_le`: the same bound for
  the cluster sum in its nullity form, `Graph.Classed.pottsForest`.
-/

namespace Graph

namespace Classed

open Complexity

variable {R : Type*} [CommRing R]

/-- **The cluster sum of a multigraph with classes given by a function.** For the multigraph on
`Fin n` whose `m` edges, with their classes, are the values of a function `f` on `Fin m`, the
cluster sum normalised by the components, times `q ^ k(E)`, is the sum over the sets `T` of
indices of `q ^ k(T)` times the weights of the classes of the edges in `T`, where `k(T)` counts
the classes of the vertices when the two ends of every edge in `T` are joined. -/
theorem pow_mul_pottsConn_ofFn {n m r : ℕ} (f : Fin m → (Fin n × Fin n) × Fin r) (q : R)
    (v : Fin r → R) :
    q ^ edgeListComponents (edges ⟨n, List.ofFn f⟩) Finset.univ *
        pottsConn q v ⟨n, List.ofFn f⟩ =
      ∑ T : Finset (Fin m),
        q ^ Nat.card (Quotient (Relation.EqvGen.setoid fun a b : Fin n =>
            ∃ c ∈ T, a = (f c).1.1 ∧ b = (f c).1.2)) * ∏ c ∈ T, v (f c).2 := by
  have hlen : (edges (⟨n, List.ofFn f⟩ : Classed r)).length = m := by
    rw [length_edges, List.length_ofFn]
  have hget : ∀ i : Fin (edges (⟨n, List.ofFn f⟩ : Classed r)).length,
      (edges (⟨n, List.ofFn f⟩ : Classed r))[i] = (f (finCongr hlen i)).1 := by
    rintro ⟨i, hi⟩
    have hi' : i < (List.map Prod.fst (List.ofFn f)).length := hi
    change (List.map Prod.fst (List.ofFn f))[i]'hi' = _
    rw [List.getElem_map, List.getElem_ofFn]
    rfl
  unfold pottsConn
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (finCongr hlen).finsetCongr _ _ fun A => ?_
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (edgeListComponents_univ_le _ A)]
  congr 1
  · congr 1
    rw [← numComponentsB_restrict_toGraph, ← natCard_quotient_ends_toGraph]
    congr 3
    funext a b
    refine propext ⟨?_, ?_⟩
    · rintro ⟨e, he, h1, h2⟩
      refine ⟨finCongr hlen e, ?_, ?_, ?_⟩
      · rw [Equiv.finsetCongr_apply]
        exact Finset.mem_map_of_mem _ he
      · rw [h1, hget]
      · rw [h2, hget]
    · rintro ⟨c, hc, h1, h2⟩
      rw [Equiv.finsetCongr_apply, Finset.mem_map] at hc
      obtain ⟨e, he, rfl⟩ := hc
      exact ⟨e, he, by rw [h1, hget]; rfl, by rw [h2, hget]; rfl⟩
  · rw [Equiv.finsetCongr_apply, Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi : (i : ℕ) < (⟨n, List.ofFn f⟩ : Classed r).2.length := by
      rw [← length_edges]
      exact i.isLt
    rw [weight_of_lt _ v hi]
    simp only [List.getElem_ofFn]
    rfl

/-- **The word of the cluster sum.** Let `q` and the weights `v` of the classes be fixed
elements of a field with a finite basis `b` over `ℚ`. The word that writes the cluster sum of a
multigraph with classes in the basis `b` has length at most a polynomial in the number of its
edges: the sum has `2 ^ |E|` terms, each a product of at most `2 * |E|` elements among `q` and
the weights. -/
theorem exists_polynomial_length_coordinateCode_pottsConn_le {d r : ℕ} {K : Type*} [Field K]
    [Algebra ℚ K] (b : Module.Basis (Fin d) ℚ K) (q : K) (v : Fin r → K) :
    ∃ B : Polynomial ℕ, ∀ G : Classed r,
      (coordinateCode b (G.pottsConn q v)).length ≤ B.eval G.2.length := by
  classical
  obtain ⟨B, hB⟩ := exists_polynomial_length_coordinateCode_sum_prod_le b
    (insert q (Finset.univ.image v))
  refine ⟨B.comp (Polynomial.C 3 * Polynomial.X), fun G => ?_⟩
  have hE := length_edges G
  have key := hB (Finset.univ : Finset (Finset (Fin G.edges.length)))
    (fun A => List.replicate
        (edgeListComponents G.edges A - edgeListComponents G.edges Finset.univ) q ++
      A.toList.map fun i : Fin G.edges.length => G.weight v (i : ℕ))
    (2 * G.2.length) G.2.length
    (by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, hE])
    (fun A _ => ⟨by
      rw [List.length_append, List.length_replicate, List.length_map, Finset.length_toList]
      have h1 := edgeListComponents_le G.edges A
      have h2 := sub_edgeListComponents_le_card G.edges Finset.univ
      have h3 : A.card ≤ G.edges.length := by
        simpa using Finset.card_le_univ A
      rw [Finset.card_univ, Fintype.card_fin] at h2
      omega, fun y hy => by
      rcases List.mem_append.1 hy with hy | hy
      · rw [(List.mem_replicate.1 hy).2]
        exact Finset.mem_insert_self _ _
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
        rw [weight_of_lt G v (hE ▸ i.isLt)]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩)
  have hsum : G.pottsConn q v = ∑ A : Finset (Fin G.edges.length),
      (List.replicate
          (edgeListComponents G.edges A - edgeListComponents G.edges Finset.univ) q ++
        A.toList.map fun i : Fin G.edges.length => G.weight v (i : ℕ)).prod := by
    unfold pottsConn
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [List.prod_append, List.prod_replicate, Finset.prod_map_toList]
  rw [hsum, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  refine key.trans (le_of_eq ?_)
  congr 1
  ring

/-- **The word of the cluster sum in its nullity form.** Let `q` and the weights `w` of the
classes be fixed elements of a field with a finite basis `b` over `ℚ`. The word that writes in
the basis `b` the cluster sum of a multigraph with classes in its nullity form has length at
most a polynomial in the number of its edges: the sum has `2 ^ |E|` terms, each a product of at
most `2 * |E|` elements among `q` and the weights. -/
theorem exists_polynomial_length_coordinateCode_pottsForest_le {d r : ℕ} {K : Type*} [Field K]
    [Algebra ℚ K] (b : Module.Basis (Fin d) ℚ K) (q : K) (w : Fin r → K) :
    ∃ B : Polynomial ℕ, ∀ G : Classed r,
      (coordinateCode b (G.pottsForest q w)).length ≤ B.eval G.2.length := by
  classical
  obtain ⟨B, hB⟩ := exists_polynomial_length_coordinateCode_sum_prod_le b
    (insert q (Finset.univ.image w))
  refine ⟨B.comp (Polynomial.C 3 * Polynomial.X), fun G => ?_⟩
  have hE := length_edges G
  have key := hB (Finset.univ : Finset (Finset (Fin G.edges.length)))
    (fun A => List.replicate (A.card - (G.1 - edgeListComponents G.edges A)) q ++
      A.toList.map fun i : Fin G.edges.length => G.weight w (i : ℕ))
    (2 * G.2.length) G.2.length
    (by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, hE])
    (fun A _ => ⟨by
      rw [List.length_append, List.length_replicate, List.length_map, Finset.length_toList]
      have h3 : A.card ≤ G.edges.length := by
        simpa using Finset.card_le_univ A
      omega, fun y hy => by
      rcases List.mem_append.1 hy with hy | hy
      · rw [(List.mem_replicate.1 hy).2]
        exact Finset.mem_insert_self _ _
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
        rw [weight_of_lt G w (hE ▸ i.isLt)]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩)
  have hsum : G.pottsForest q w = ∑ A : Finset (Fin G.edges.length),
      (List.replicate (A.card - (G.1 - edgeListComponents G.edges A)) q ++
        A.toList.map fun i : Fin G.edges.length => G.weight w (i : ℕ)).prod := by
    unfold pottsForest
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [List.prod_append, List.prod_replicate, Finset.prod_map_toList]
  rw [hsum, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  refine key.trans (le_of_eq ?_)
  congr 1
  ring

end Classed

end Graph
