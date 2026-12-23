/-
The Tutte sum of a multigraph with classes after a list of single steps.
-/
import Canon.Lemmas.Graph.Classed.Basic

/-!
# Iterating a single step on a multigraph with classes

Doubling an edge and cutting an edge in two are single steps `op i` on a multigraph with classes
of edges: the classes of the edges are kept, one edge of the class of the `i`-th is put at the
end of the list, and the Tutte sum with a pair of weights on every edge becomes the Tutte sum of
the graph before, the weights of the `i`-th edge composed with those of the new one by a law
`comp`.  This file iterates such a step.

## Main statements

* `Graph.tutteSum_congr`: the Tutte sum depends only on the weights of the edges of the list.
* `Graph.Classed.tutteSum_foldl_iterate`: the step applied `k c - 1` times to every edge of
  class `c`, all edges with the weights `W` of their classes, gives the Tutte sum of the graph
  before with the weights of the class `c` composed `k c` times.
-/

namespace Graph

variable {R : Type*} [CommRing R] {r : ℕ}

/-- The Tutte sum depends only on the weights of the edges of the list. -/
theorem tutteSum_congr (a b : R) {n : ℕ} (es : List (Fin n × Fin n)) {w w' : ℕ → R × R}
    (h : ∀ i < es.length, w i = w' i) : tutteSum a b es w = tutteSum a b es w' := by
  unfold tutteSum
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.prod_congr rfl fun i _ => by rw [h i i.2],
    Finset.prod_congr (s₁ := Aᶜ) rfl fun i _ => by rw [h i i.2]]

namespace Classed

/-- The value of a function of the classes at the `i`-th edge, read on the list of the
classes. -/
theorem weight_eq {M : Type*} [One M] (G : Classed r) (v : Fin r → M) (i : ℕ) :
    G.weight v i = (((G.2.map Prod.snd)[i]?).map v).getD 1 := by
  rw [weight, List.getElem?_map, Option.map_map]
  rfl

/-- After a list of single steps the list of the classes begins with the list before. -/
theorem exists_map_snd_foldl_eq {op : ℕ → Classed r → Classed r}
    (hcls : ∀ i H, (op i H).2.map Prod.snd =
      H.2.map Prod.snd ++ ((H.2.map Prod.snd)[i]?).toList) (I : List ℕ) (G : Classed r) :
    ∃ t, (I.foldl (fun H i => op i H) G).2.map Prod.snd = G.2.map Prod.snd ++ t := by
  induction I generalizing G with
  | nil => exact ⟨[], (List.append_nil _).symm⟩
  | cons i I ih =>
    obtain ⟨t, ht⟩ := ih (op i G)
    exact ⟨_, by rw [List.foldl_cons, ht, hcls, List.append_assoc]⟩

/-- **A list of single steps.**  Let `op i` keep the classes of the edges and put an edge of the
class of the `i`-th at the end, and let it turn the Tutte sum into that of the graph before with
the weights of the `i`-th edge and of the new edge composed by `comp`.  After the steps at the
places of a list `I` of places of edges of `G`, with the weights `v` on the edges of `G` and the
weights `W` of their classes on the new edges, the Tutte sum is that of `G`, the weights `v j`
of the `j`-th edge composed with those of its class once for every occurrence of `j` in `I`. -/
theorem tutteSum_foldl_of_forall {op : ℕ → Classed r → Classed r}
    {comp : R × R → R × R → R × R} (a b : R)
    (hcls : ∀ i H, (op i H).2.map Prod.snd =
      H.2.map Prod.snd ++ ((H.2.map Prod.snd)[i]?).toList)
    (hsum : ∀ i (H : Classed r), i < H.2.length → ∀ w : ℕ → R × R,
      tutteSum a b (op i H).edges w =
        tutteSum a b H.edges (Function.update w i (comp (w i) (w H.2.length))))
    (G : Classed r) (W : Fin r → R × R) (I : List ℕ) (hI : ∀ i ∈ I, i < G.2.length)
    (v : ℕ → R × R) :
    tutteSum a b (I.foldl (fun H i => op i H) G).edges
        (fun j => if j < G.2.length then v j else (I.foldl (fun H i => op i H) G).weight W j) =
      tutteSum a b G.edges fun j => (fun x => comp x (G.weight W j))^[I.count j] (v j) := by
  induction I using List.reverseRecOn generalizing v with
  | nil =>
    refine tutteSum_congr a b _ fun j hj => ?_
    have hj' : j < G.2.length := by simpa [edges] using hj
    simp [hj']
  | append_singleton I i ih =>
    have hi : i < G.2.length := hI i (List.mem_append_right _ (List.mem_singleton_self i))
    obtain ⟨t, ht⟩ := exists_map_snd_foldl_eq hcls I G
    obtain ⟨H, hH⟩ : ∃ H, H = I.foldl (fun H i => op i H) G := ⟨_, rfl⟩
    rw [← hH] at ht ih
    have hlen : H.2.length = G.2.length + t.length := by
      have := congrArg List.length ht
      simpa using this
    have hiH : i < H.2.length := by omega
    -- the class of the `i`-th edge of `H` is that of the `i`-th edge of `G`
    have hci : (H.2.map Prod.snd)[i]? = (G.2.map Prod.snd)[i]? := by
      rw [ht, List.getElem?_append_left (by simpa using hi)]
    obtain ⟨c, hc⟩ : ∃ c, (G.2.map Prod.snd)[i]? = some c :=
      ⟨_, List.getElem?_eq_getElem (by simpa using hi)⟩
    have hop : (op i H).2.map Prod.snd = H.2.map Prod.snd ++ [c] := by
      rw [hcls, hci, hc]
      rfl
    have hWi : G.weight W i = W c := by
      rw [weight_eq, hc]
      rfl
    have hlast : (op i H).weight W H.2.length = W c := by
      rw [weight_eq, hop, List.getElem?_append_right (by simp)]
      simp
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← hH, hsum i H hiH]
    rw [← tutteSum_congr a b H.edges (w := fun j => if j < G.2.length then
      Function.update v i (comp (v i) (W c)) j else H.weight W j), ih (fun j hj =>
        hI j (List.mem_append_left _ hj))]
    · refine congrArg (tutteSum a b G.edges) (funext fun j => ?_)
      by_cases hji : j = i
      · subst hji
        rw [List.count_append, List.count_singleton_self, Function.iterate_succ_apply,
          Function.update_self, hWi]
      · rw [List.count_append, List.count_singleton, if_neg (by simpa using Ne.symm hji),
          add_zero, Function.update_of_ne hji]
    · intro j hj
      rw [edges, List.length_map] at hj
      by_cases hji : j = i
      · subst hji
        simp only [hi, if_true, Function.update_self]
        rw [if_neg (by omega), hlast]
      · rw [Function.update_of_ne hji, Function.update_of_ne hji]
        by_cases hjG : j < G.2.length
        · rw [if_pos hjG, if_pos hjG]
        · rw [if_neg hjG, if_neg hjG, weight_eq, weight_eq, hop,
            List.getElem?_append_left (by simpa using hj)]

/-- The steps at one place, one after the other, are the iterates of the step. -/
theorem foldl_replicate_eq_iterate (op : ℕ → Classed r → Classed r) (i n : ℕ)
    (H : Classed r) : (List.replicate n i).foldl (fun H i => op i H) H = (op i)^[n] H := by
  induction n generalizing H with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.foldl_cons, ih, Function.iterate_succ_apply]

/-- The number of occurrences of a place in the list of the places `i < m`, each repeated
`f i` times. -/
theorem count_flatMap_range_replicate (f : ℕ → ℕ) (m j : ℕ) :
    ((List.range m).flatMap fun i => List.replicate (f i) i).count j =
      if j < m then f j else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.count_append, ih, List.flatMap_singleton,
      List.count_replicate]
    by_cases h1 : j < m
    · simp [h1, Nat.lt_succ_of_lt h1, (Nat.ne_of_lt h1).symm]
    · by_cases h2 : j = m
      · subst h2
        simp
      · simp [h1, show ¬ j < m + 1 by omega, Ne.symm h2]

/-- **The step iterated on every edge.**  Let `op i` keep the classes of the edges and put an
edge of the class of the `i`-th at the end, and let it turn the Tutte sum into that of the graph
before with the weights of the `i`-th edge and of the new edge composed by `comp`.  If the step
is applied `k c - 1` times at every edge of class `c` of `G`, and all edges of the result have
the weights `W` of their classes, the Tutte sum is that of `G` with the weights of every edge
of class `c` composed `k c` times. -/
theorem tutteSum_foldl_iterate {op : ℕ → Classed r → Classed r}
    {comp : R × R → R × R → R × R} (a b : R)
    (hcls : ∀ i H, (op i H).2.map Prod.snd =
      H.2.map Prod.snd ++ ((H.2.map Prod.snd)[i]?).toList)
    (hsum : ∀ i (H : Classed r), i < H.2.length → ∀ w : ℕ → R × R,
      tutteSum a b (op i H).edges w =
        tutteSum a b H.edges (Function.update w i (comp (w i) (w H.2.length))))
    (G : Classed r) (k : Fin r → ℕ) (W : Fin r → R × R) :
    tutteSum a b
        ((List.range G.2.length).foldl (fun H i => (op i)^[G.weight k i - 1] H) G).edges
        (((List.range G.2.length).foldl (fun H i => (op i)^[G.weight k i - 1] H) G).weight W) =
      tutteSum a b G.edges (G.weight fun c => (fun x => comp x (W c))^[k c - 1] (W c)) := by
  have hfold : (List.range G.2.length).foldl (fun H i => (op i)^[G.weight k i - 1] H) G =
      ((List.range G.2.length).flatMap fun i => List.replicate (G.weight k i - 1) i).foldl
        (fun H i => op i H) G := by
    rw [List.foldl_flatMap]
    simp only [foldl_replicate_eq_iterate]
  have hI : ∀ i ∈ (List.range G.2.length).flatMap fun i =>
      List.replicate (G.weight k i - 1) i, i < G.2.length := by
    intro i hi
    obtain ⟨j, hj, hij⟩ := List.mem_flatMap.1 hi
    rw [(List.mem_replicate.1 hij).2]
    exact List.mem_range.1 hj
  obtain ⟨t, ht⟩ := exists_map_snd_foldl_eq hcls
    ((List.range G.2.length).flatMap fun i => List.replicate (G.weight k i - 1) i) G
  rw [hfold]
  refine (tutteSum_congr a b _ fun j _ => ?_).trans
    ((tutteSum_foldl_of_forall a b hcls hsum G W _ hI (G.weight W)).trans
      (tutteSum_congr a b G.edges fun j hj => ?_))
  · by_cases hjG : j < G.2.length
    · rw [if_pos hjG, weight_eq, weight_eq, ht, List.getElem?_append_left (by simpa using hjG)]
    · rw [if_neg hjG]
  · rw [edges, List.length_map] at hj
    obtain ⟨c, hc⟩ : ∃ c, (G.2.map Prod.snd)[j]? = some c :=
      ⟨_, List.getElem?_eq_getElem (by simpa using hj)⟩
    rw [count_flatMap_range_replicate, if_pos hj, weight_eq, weight_eq, weight_eq, hc]
    rfl

end Classed

end Graph
