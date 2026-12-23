import Canon.Lemmas.Graph.Classed.Basic

/-!
# Multigraphs with classes from lists of numbers

The programs that write a multigraph with classes produce a list of triples of natural numbers:
the two ends and the class of each edge. This file turns such a list, with the bounds on its
entries, into a term of `Graph.Classed r`, and reads the list, the word and the pairs of ends
back from it.

* `Graph.Classed.ofRaw`: the multigraph with classes of a list of triples.
* `Graph.Classed.map_ofRaw`, `Graph.Classed.map_ofRaw_of_eq`: its edges, as triples of numbers,
  are the list.
* `Graph.Classed.code_ofRaw`: its word.
* `Graph.Classed.map_edges_ofRaw`: the pairs of the numbers of its ends.
-/

namespace Graph.Classed

open Complexity

variable {r : ℕ}

/-- The multigraph with classes on `n` vertices of a list of triples of numbers: the two ends
of an edge, below `n`, and its class, below `r`. -/
def ofRaw (n : ℕ) (es : List (ℕ × ℕ × ℕ)) (h : ∀ e ∈ es, e.1 < n ∧ e.2.1 < n ∧ e.2.2 < r) :
    Classed r :=
  ⟨n, es.pmap (fun e he => ((⟨e.1, he.1⟩, ⟨e.2.1, he.2.1⟩), ⟨e.2.2, he.2.2⟩)) h⟩

/-- The edges of the multigraph of a list of triples, as triples of numbers, are the list. -/
theorem map_ofRaw (n : ℕ) (es : List (ℕ × ℕ × ℕ))
    (h : ∀ e ∈ es, e.1 < n ∧ e.2.1 < n ∧ e.2.2 < r) :
    (ofRaw n es h).2.map (fun e => ((e.1.1 : ℕ), (e.1.2 : ℕ), (e.2 : ℕ))) = es := by
  unfold ofRaw
  rw [List.map_pmap]
  exact (List.pmap_eq_map ..).trans (List.map_id _)

/-- A function of the edges of the multigraph of a list of triples that is a function of the
numbers of the ends and of the class has, on its list of edges, the values of that function on
the list of triples. -/
theorem map_ofRaw_of_eq {β : Type*} (n : ℕ) (es : List (ℕ × ℕ × ℕ))
    (h : ∀ e ∈ es, e.1 < n ∧ e.2.1 < n ∧ e.2.2 < r) (F : (Fin n × Fin n) × Fin r → β)
    (F' : ℕ × ℕ × ℕ → β) (hF : ∀ e, F e = F' ((e.1.1 : ℕ), (e.1.2 : ℕ), (e.2 : ℕ))) :
    (ofRaw n es h).2.map F = es.map F' := by
  have e : (ofRaw n es h).2.map F =
      ((ofRaw n es h).2.map fun e => ((e.1.1 : ℕ), (e.1.2 : ℕ), (e.2 : ℕ))).map F' := by
    rw [List.map_map]
    exact List.map_congr_left fun e _ => hF e
  rw [e, map_ofRaw]

/-- The word of the multigraph of a list of triples: the number of vertices, then the entries
of the triples. -/
theorem code_ofRaw (n : ℕ) (es : List (ℕ × ℕ × ℕ))
    (h : ∀ e ∈ es, e.1 < n ∧ e.2.1 < n ∧ e.2.2 < r) :
    (ofRaw n es h).code = natListCode (n :: es.flatMap fun e => [e.1, e.2.1, e.2.2]) := by
  have e : (ofRaw n es h).2.flatMap (fun e => [(e.1.1 : ℕ), (e.1.2 : ℕ), (e.2 : ℕ)]) =
      ((ofRaw n es h).2.map fun e => ((e.1.1 : ℕ), (e.1.2 : ℕ), (e.2 : ℕ))).flatMap
        fun e => [e.1, e.2.1, e.2.2] := by
    rw [List.flatMap_map]
  rw [code, e, map_ofRaw]
  rfl

/-- The pairs of the numbers of the ends of the edges of the multigraph of a list of triples. -/
theorem map_edges_ofRaw (n : ℕ) (es : List (ℕ × ℕ × ℕ))
    (h : ∀ e ∈ es, e.1 < n ∧ e.2.1 < n ∧ e.2.2 < r) :
    (ofRaw n es h).edges.map (fun p => ((p.1 : ℕ), (p.2 : ℕ))) = es.map fun e => (e.1, e.2.1) := by
  have e : (ofRaw n es h).edges.map (fun p => ((p.1 : ℕ), (p.2 : ℕ))) =
      ((ofRaw n es h).2.map fun e => ((e.1.1 : ℕ), (e.1.2 : ℕ), (e.2 : ℕ))).map
        fun e => (e.1, e.2.1) := by
    rw [edges, List.map_map, List.map_map]
    rfl
  rw [e, map_ofRaw]

end Graph.Classed
