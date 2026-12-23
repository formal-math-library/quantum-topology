import Canon.Lemmas.Graph.Classed.Basic
import Canon.Lemmas.Graph.EdgeListCompress
import Canon.Lemmas.Graph.EdgeListOrbits
import Canon.Lemmas.JonesCounting.ReadWord

/-!
# Reading the word of a multigraph with classes of edges

The word `Graph.Classed.code G` writes the number of vertices and then, for every edge, its two
ends and its class, as a list of natural numbers in binary. This file reads it back on the typed
layer `Complexity.PolyTime`: `Complexity.readNatsBits` gives the numbers, and a pass over the
numbers after the first puts them in triples.

* `Graph.Classed.read`: the reader, defined on every word; `Graph.Classed.read_code`,
  `Graph.Classed.polyTime_read`: its value on the word of a multigraph with classes, and it is
  computed in polynomial time.
* `Graph.Classed.exists_polyTime_classes`: the list of the classes of the edges is computed in
  polynomial time from the word.
* `Graph.Classed.exists_polyTime_rank`: so is the rank, in unary. The number of vertices stands
  in binary in the word, so the ends are first renamed by the places of their first occurrences
  (`Graph.compressPairs`); this keeps the rank
  (`Graph.sub_edgeListComponents_eq_sub_componentCount_compressPairs`).
* `Graph.Classed.code_injective`: the word determines the multigraph with classes.
-/

namespace Graph

open Complexity PCode Computability

attribute [local instance] Complexity.instPCodeMachineLetter

/-! ## The rank after renaming the ends -/

/-- The rank of an edge list on `n` vertices, `n` minus the number of components, is computed
on `2 m + 1` vertices, `m` the number of edges, after every end is renamed by the place of its
first occurrence in the list of all ends. -/
theorem sub_edgeListComponents_eq_sub_componentCount_compressPairs {n : ℕ}
    (es : List (Fin n × Fin n)) :
    n - edgeListComponents es Finset.univ =
      2 * es.length + 1 - componentCount (2 * es.length + 1)
        (compressPairs (es.map fun p => ((p.1 : ℕ), (p.2 : ℕ)))) := by
  obtain ⟨ends, hends⟩ : ∃ ends : List ℕ, ends =
      (es.map fun p => ((p.1 : ℕ), (p.2 : ℕ))).flatMap fun q => [q.1, q.2] := ⟨_, rfl⟩
  have hlen : ends.length = 2 * es.length := by
    have h : ∀ l : List (ℕ × ℕ), (l.flatMap fun q => [q.1, q.2]).length = 2 * l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons q l ih =>
        rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
        simp only [List.length_cons, List.length_nil]
        omega
    rw [hends, h, List.length_map]
  have hmem : ∀ v ∈ {v : Fin n | ∃ p ∈ es, v = p.1 ∨ v = p.2}, (v : ℕ) ∈ ends := by
    rintro v ⟨p, hp, hv⟩
    rw [hends, List.mem_flatMap]
    refine ⟨((p.1 : ℕ), (p.2 : ℕ)), List.mem_map.2 ⟨p, hp, rfl⟩, ?_⟩
    rcases hv with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  have hlt : ∀ v : Fin n, ends.idxOf (v : ℕ) < 2 * es.length + 1 := fun v =>
    Nat.lt_succ_of_le (hlen ▸ List.idxOf_le_length)
  -- the renaming, injective on the ends
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin n → Fin (2 * es.length + 1),
      φ = fun v => ⟨ends.idxOf (v : ℕ), hlt v⟩ := ⟨_, rfl⟩
  have hinj : Set.InjOn φ {v | ∃ p ∈ es, v = p.1 ∨ v = p.2} := by
    intro x hx y _ hxy
    rw [hφ] at hxy
    exact Fin.ext ((List.idxOf_inj (hmem x hx)).1 (Fin.mk.inj hxy))
  have hraw : compressPairs (es.map fun p => ((p.1 : ℕ), (p.2 : ℕ))) =
      (es.map (Prod.map φ φ)).map fun p => ((p.1 : ℕ), (p.2 : ℕ)) := by
    rw [compressPairs, ← hends, List.map_map, List.map_map, hφ]
    rfl
  have huniv : (Finset.univ : Finset (Fin es.length)).map
      (finCongr (List.length_map (Prod.map φ φ)).symm).toEmbedding = Finset.univ :=
    Finset.map_univ_equiv _
  have hcount := mergeCount_edgeListSelect_map φ es hinj Finset.univ
  rw [huniv, ← sub_edgeListComponents_eq_mergeCount, ← sub_edgeListComponents_eq_mergeCount,
    ← numComponentsB_toGraph, ← numComponentsB_toGraph,
    numComponentsB_toGraph_eq_componentCount (es.map (Prod.map φ φ)), ← hraw] at hcount
  rw [hcount, numComponentsB_toGraph]

/-! ## The reader -/

/-- One step of the pass that puts numbers in triples. The state holds the numbers kept, at
most two, and the triples made so far: a first and a second number are kept, a third number
closes the triple. -/
def tripleStep (s : List ℕ × List (ℕ × ℕ × ℕ)) (x : ℕ) : List ℕ × List (ℕ × ℕ × ℕ) :=
  bif s.1.tail.isEmpty then (s.1 ++ [x], s.2)
  else ([], s.2 ++ [(s.1.head?.getD 0, s.1.tail.head?.getD 0, x)])

/-- The pass on the numbers of a list of triples gives the triples. -/
theorem foldl_tripleStep (ts : List (ℕ × ℕ × ℕ)) (acc : List (ℕ × ℕ × ℕ)) :
    (ts.flatMap fun t => [t.1, t.2.1, t.2.2]).foldl tripleStep ([], acc) = ([], acc ++ ts) := by
  induction ts generalizing acc with
  | nil => rw [List.flatMap_nil, List.foldl_nil, List.append_nil]
  | cons t ts ih =>
    rw [List.flatMap_cons, List.cons_append, List.cons_append, List.cons_append,
      List.nil_append, List.foldl_cons, List.foldl_cons, List.foldl_cons]
    have h : tripleStep (tripleStep (tripleStep ([], acc) t.1) t.2.1) t.2.2 =
        ([], acc ++ [t]) := rfl
    rw [h, ih, List.append_assoc]
    rfl

/-- A step of the pass adds at most the size of the number read, and four letters, to the
code of the state. -/
theorem size_tripleStep_le (s : List ℕ × List (ℕ × ℕ × ℕ)) (x : ℕ) :
    size (tripleStep s x) ≤ size s + (size x + 4) := by
  obtain ⟨keep, acc⟩ := s
  rcases keep with _ | ⟨u, _ | ⟨v, keep⟩⟩
  · change size (([x], acc) : List ℕ × List (ℕ × ℕ × ℕ)) ≤ _
    simp only [size_prod, size_cons, size_nil]
    omega
  · change size (([u, x], acc) : List ℕ × List (ℕ × ℕ × ℕ)) ≤ _
    simp only [size_prod, size_cons, size_nil]
    omega
  · change size (([], acc ++ [(u, v, x)]) : List ℕ × List (ℕ × ℕ × ℕ)) ≤ _
    simp only [size_prod, size_cons, size_nil, size_append]
    omega

/-- The pass that puts numbers in triples is computed in polynomial time. -/
theorem polyTime_foldl_tripleStep :
    PolyTime fun l : List ℕ => l.foldl tripleStep ([], []) := by
  have hkeep : PolyTime fun p : List ℕ × (List ℕ × List (ℕ × ℕ × ℕ)) × ℕ => p.2.1.1 :=
    PolyTime.fst'.comp (PolyTime.fst'.comp PolyTime.snd')
  have hacc : PolyTime fun p : List ℕ × (List ℕ × List (ℕ × ℕ × ℕ)) × ℕ => p.2.1.2 :=
    PolyTime.snd'.comp (PolyTime.fst'.comp PolyTime.snd')
  have hx : PolyTime fun p : List ℕ × (List ℕ × List (ℕ × ℕ × ℕ)) × ℕ => p.2.2 :=
    PolyTime.snd'.comp PolyTime.snd'
  have htriple : PolyTime fun p : List ℕ × (List ℕ × List (ℕ × ℕ × ℕ)) × ℕ =>
      (p.2.1.1.head?.getD 0, p.2.1.1.tail.head?.getD 0, p.2.2) :=
    (hkeep.head?.getD (polyTime_const 0)).prodMk
      ((hkeep.tail.head?.getD (polyTime_const 0)).prodMk hx)
  have hstep : PolyTime fun p : List ℕ × (List ℕ × List (ℕ × ℕ × ℕ)) × ℕ =>
      tripleStep p.2.1 p.2.2 :=
    PolyTime.bif hkeep.tail.isEmpty ((hkeep.append (hx.cons (polyTime_const []))).prodMk hacc)
      ((polyTime_const []).prodMk (hacc.append (htriple.cons (polyTime_const []))))
  exact PolyTime.foldl_of_size_le_add (f := fun _ : List ℕ => tripleStep)
    (init := fun _ => ([], [])) (l := fun l => l) hstep (polyTime_const _) polyTime_id
    (Polynomial.X + Polynomial.C 4) fun c b a ha => by
      rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      have h₁ := size_tripleStep_le b a
      have h₂ : size a ≤ size c := size_le_of_mem ha
      omega

namespace Classed

variable {r : ℕ}

/-- The reader of the words of multigraphs with classes, defined on every word: the first
number written, and the numbers after it in triples. -/
def read (w : List Γ') : ℕ × List (ℕ × ℕ × ℕ) :=
  ((readNatsBits w).1.head?.getD 0, ((readNatsBits w).1.tail.foldl tripleStep ([], [])).2)

/-- On the word of a multigraph with classes the reader returns the number of vertices and,
for every edge, the numbers of its two ends and of its class. -/
theorem read_code (G : Classed r) :
    read G.code = (G.1, G.2.map fun e => ((e.1.1 : ℕ), (e.1.2 : ℕ), (e.2 : ℕ))) := by
  have e : (G.2.flatMap fun e => [(e.1.1 : ℕ), (e.1.2 : ℕ), (e.2 : ℕ)]) =
      (G.2.map fun e => ((e.1.1 : ℕ), (e.1.2 : ℕ), (e.2 : ℕ))).flatMap
        fun t => [t.1, t.2.1, t.2.2] := by
    rw [List.flatMap_map]
  rw [read, code, readNatsBits_natListCode, e]
  simp only [List.head?_cons, Option.getD_some, List.tail_cons]
  rw [foldl_tripleStep, List.nil_append]

/-- The reader of the words of multigraphs with classes is computed in polynomial time. -/
theorem polyTime_read : PolyTime read := by
  have hnums : PolyTime fun w : List Γ' => (readNatsBits w).1 := polyTime_readNatsBits.fst
  exact (hnums.head?.getD (polyTime_const 0)).prodMk
    (polyTime_foldl_tripleStep.comp hnums.tail).snd

/-- The word of a multigraph with classes is read in polynomial time: the list of the classes
of its edges. -/
theorem exists_polyTime_classes (r : ℕ) :
    ∃ cl : List Γ' → List ℕ, PolyTime cl ∧
      ∀ G : Classed r, cl G.code = G.2.map fun e => (e.2 : ℕ) := by
  refine ⟨fun w => (read w).2.map fun t => t.2.2,
    PolyTime.map (g := fun (_ : List Γ') (t : ℕ × ℕ × ℕ) => t.2.2)
      (PolyTime.snd'.comp (PolyTime.snd'.comp PolyTime.snd')) polyTime_read.snd, fun G => ?_⟩
  dsimp only
  rw [read_code, List.map_map]
  rfl

/-- The rank of a multigraph with classes, the number of its vertices minus the number of its
components, is computed in polynomial time from its word, in unary. -/
theorem exists_polyTime_rank (r : ℕ) :
    ∃ rk : List Γ' → List Unit, PolyTime rk ∧ ∀ G : Classed r,
      rk G.code = List.replicate (G.1 - edgeListComponents G.edges Finset.univ) () := by
  -- the pairs of the ends, and twice their number plus one, in unary
  have hps : PolyTime fun w : List Γ' => (read w).2.map fun t => (t.1, t.2.1) :=
    PolyTime.map (g := fun (_ : List Γ') (t : ℕ × ℕ × ℕ) => (t.1, t.2.1))
      ((PolyTime.fst'.comp PolyTime.snd').prodMk
        (PolyTime.fst'.comp (PolyTime.snd'.comp PolyTime.snd'))) polyTime_read.snd
  have hN : PolyTime fun w : List Γ' =>
      List.replicate (2 * ((read w).2.map fun t => (t.1, t.2.1)).length + 1) () :=
    ((hps.length.append hps.length).append (polyTime_const [()])).congr fun w => by
      rw [List.replicate_succ', two_mul, List.replicate_add]
  have hk : PolyTime fun w : List Γ' =>
      componentCount (2 * ((read w).2.map fun t => (t.1, t.2.1)).length + 1)
        (compressPairs ((read w).2.map fun t => (t.1, t.2.1))) :=
    (polyTime_componentCount.comp (hN.prodMk (polyTime_compressPairs.comp hps))).congr
      fun w => by
        dsimp only
        rw [List.length_replicate]
  refine ⟨fun w => List.replicate
      (2 * ((read w).2.map fun t => (t.1, t.2.1)).length + 1 -
        componentCount (2 * ((read w).2.map fun t => (t.1, t.2.1)).length + 1)
          (compressPairs ((read w).2.map fun t => (t.1, t.2.1)))) (),
    PolyTime.unary_of_le ((PolyTime.of_unary hN).natSub hk) hN fun w => Nat.sub_le _ _,
    fun G => ?_⟩
  have e : ((read G.code).2.map fun t => (t.1, t.2.1)) =
      G.edges.map fun p => ((p.1 : ℕ), (p.2 : ℕ)) := by
    rw [read_code, edges, List.map_map, List.map_map]
    rfl
  dsimp only
  rw [e, List.length_map, ← sub_edgeListComponents_eq_sub_componentCount_compressPairs]

/-- The word of a multigraph with classes determines it. -/
theorem code_injective (r : ℕ) : Function.Injective (Classed.code (r := r)) := by
  rintro ⟨n, l⟩ ⟨n', l'⟩ h
  have hr := congrArg read h
  rw [read_code, read_code, Prod.mk.injEq] at hr
  obtain ⟨hn, hl⟩ := hr
  dsimp only at hn hl
  subst hn
  have hinj : Function.Injective fun e : (Fin n × Fin n) × Fin r =>
      ((e.1.1 : ℕ), (e.1.2 : ℕ), (e.2 : ℕ)) := by
    intro e e' he
    simp only [Prod.mk.injEq] at he
    exact Prod.ext (Prod.ext (Fin.ext he.1) (Fin.ext he.2.1)) (Fin.ext he.2.2)
  rw [List.map_injective_iff.2 hinj hl]

end Classed

end Graph
