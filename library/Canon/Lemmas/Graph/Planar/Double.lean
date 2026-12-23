import Canon.Lemmas.CombinatorialMap.ParallelEdge
import Canon.Lemmas.Graph.Classed.PlanarInstance
import Canon.Lemmas.Graph.Planar.Subdivide
import Canon.Lemmas.Graph.PlanarPotentials

/-!
# A second edge beside an edge keeps a graph planar

* `Graph.IsPlanar.of_parallel`: a graph obtained from a planar graph by a new edge with the ends
  of an old edge is planar.
* `Graph.isPlanar_toGraph_of_parallel`: the same for the multigraphs of edge lists.
* `Graph.Classed.isPlanarInstance_double`: `Graph.Classed.double` keeps planar instances.

The new edge is drawn next to the old one: its two darts are placed next after one dart of the
old edge and next before the other in the rotation, so that the two edges bound a face with two
sides (`CombinatorialMapB.HasFacePotentials.parallelEdge`).
-/

namespace Graph

open CombinatorialMapB Equiv

variable {α β α' β' : Type*}

/-- **A second edge beside an edge keeps a graph planar.** Let `G` be planar and let `G'` have
finitely many vertices and the edges of `G` and one more (`ge`). Let `f` be a map of the
vertices that is injective on the vertices of `G`, and let `i` be an edge of `G`. If the edges
of `G` keep their ends (carried along `f`) and the new edge has the ends of `i`, then `G'` is
planar. -/
theorem IsPlanar.of_parallel {G : Graph α β} (hG : G.IsPlanar) (G' : Graph α' β')
    (hV : G'.vertexSet.Finite) {f : α → α'} (hf : Set.InjOn f G.vertexSet)
    (ge : Option ↥G.edgeSet ≃ ↥G'.edgeSet) (i : ↥G.edgeSet)
    (hlink : ∀ (j : ↥G.edgeSet) (x y : α), G.IsLink j x y → G'.IsLink (ge (some j)) (f x) (f y))
    (hnew : ∀ x y : α, G.IsLink i x y → G'.IsLink (ge none) (f x) (f y)) : G'.IsPlanar := by
  classical
  have : Finite ↥G.edgeSet := hG.2.1
  let _ : Fintype ↥G.edgeSet := Fintype.ofFinite _
  obtain ⟨base, σ, hrot, hpot⟩ := hG.exists_hasFacePotentials
  refine isPlanar_of_hasFacePotentials G' hV (dartOptionEquiv ge)
    (parallelRot σ (i, false) (i, true)) (Perm.sumCongr G.dartFlip boolNot)
    (Sum.elim (f ∘ base) fun t => (f ∘ base) (bif t then (i, true) else (i, false)))
    ?_ ?_ (sumElim_parallelRot σ _ _ fun d => congrArg f (hrot.2.1 d)) (fun d d' hdd' => ?_)
    (hpot.parallelEdge G.dartFlip_apply_dartFlip G.dartFlip_apply_ne (i, false))
  · rintro (d | t) <;> rfl
  · rintro (d | t)
    · exact hlink _ _ _ (hrot.isLink_dartFlip d)
    · cases t
      · exact hnew _ _ (hrot.isLink_dartFlip (i, false))
      · exact hnew _ _ (hrot.isLink_dartFlip (i, true))
  · refine sameCycle_parallelRot_of_base σ _ _ (b := f ∘ base) (fun a a' haa' => ?_) hdd'
    exact hrot.2.2 a a' (hf (hrot.isLink_dartFlip a).left_mem (hrot.isLink_dartFlip a').left_mem
      haa')

/-- **A second edge beside an edge of the multigraph of an edge list.** Let the multigraph of
the list `es` be planar, and let `es'` be a list on the same vertices with one more pair. If the
old pairs have the same entries in both lists (in one of the two orders) and the last pair of
`es'` has the entries of the `i`-th pair of `es`, then the multigraph of `es'` is planar. -/
theorem isPlanar_toGraph_of_parallel {n : ℕ} {es es' : List (Fin n × Fin n)}
    (h : (Code.toGraph es).IsPlanar) (hlen : es'.length = es.length + 1) {i : ℕ}
    (hi : i < es.length)
    (hold : ∀ (j : ℕ) (hj : j < es.length), s(es'[j].1, es'[j].2) = s(es[j].1, es[j].2))
    (hnew : s(es'[es.length].1, es'[es.length].2) = s(es[i].1, es[i].2)) :
    (Code.toGraph es').IsPlanar := by
  refine IsPlanar.of_parallel h (Code.toGraph es') Set.finite_univ (f := id) (Set.injOn_id _)
    (edgeOptionEquiv hlen) ⟨⟨i, hi⟩, Set.mem_univ _⟩ (fun j x y hxy => ?_) fun x y hxy => ?_
  · exact Eq.trans hxy (hold j.1.1 j.1.2).symm
  · exact Eq.trans hxy hnew.symm

/-- **(P-dbl) A second edge beside an edge keeps a planar instance planar.** If the multigraph
of a list of edges with classes is a planar instance, so is the multigraph with a second edge
beside the `i`-th edge. -/
theorem Classed.isPlanarInstance_double {r : ℕ} (G : Classed r) (i : ℕ)
    (h : IsPlanarInstance G.toSym) : IsPlanarInstance (G.double i).toSym := by
  rw [Classed.isPlanarInstance_toSym_iff] at h ⊢
  by_cases hi : i < G.2.length
  · have hd : G.double i = ⟨G.1, G.2 ++ [G.2[i]]⟩ := by
      simp [Classed.double, hi]
    rw [hd]
    have hi' : i < G.edges.length := by rw [Classed.edges, List.length_map]; exact hi
    have he : (G.2 ++ [G.2[i]]).map Prod.fst = G.edges ++ [G.edges[i]] := by
      simp [Classed.edges]
    change (Code.toGraph (n := G.1) ((G.2 ++ [G.2[i]]).map Prod.fst)).IsPlanar
    rw [he]
    refine isPlanar_toGraph_of_parallel h (by simp) hi' (fun j hj => ?_) ?_
    · rw [List.getElem_append_left hj]
    · rw [List.getElem_append_right (le_refl _)]
      simp
  · have hd : G.double i = G := by
      simp [Classed.double, List.getElem?_eq_none (not_lt.1 hi)]
    rw [hd]
    exact h

end Graph
