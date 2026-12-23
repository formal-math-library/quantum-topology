/-
The ends of an edge list renamed by their first occurrence.
-/
import Canon.Lemmas.Complexity.PolyTime.Nat
import Canon.Lemmas.Complexity.PolyTime.TakeWhile
import Canon.Lemmas.Graph.EdgeListRelabel

/-!
# Compressing an edge list

A multigraph on `n` vertices given by a list of `m` pairs of vertices has at most `2 m` vertices
that are ends of edges, while `n`, written in binary in a code of the graph, may be exponential
in the length of the code.  This file renames every end by the place of its first occurrence in
the list of all ends.

## Main definitions

* `Graph.compressPairs l`: the pairs of `l` with both entries replaced by the place of their
  first occurrence in the list of all entries.

## Main statements

* `Complexity.PolyTime.natIdxOf`: the place of the first occurrence of a number in a list of
  numbers is computed in polynomial time.
* `Graph.polyTime_compressPairs`: the compressed pairs are computed in polynomial time.
* `Graph.exists_compressPairs_eq`: the compressed pairs are the pairs of an edge list on
  `2 m + 1` vertices with the same Tutte polynomial.
-/

namespace Complexity

variable {γ : Type} [PCode γ]

/-- The place of the first occurrence of `a` in a list is the number of members before the first
one equal to `a`. -/
theorem idxOf_eq_length_takeWhile {α : Type*} [DecidableEq α] (a : α) (l : List α) :
    l.idxOf a = (l.takeWhile fun y => !decide (y = a)).length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases h : b = a
    · rw [List.idxOf_cons_eq l h, List.takeWhile_cons_of_neg (by simp [h])]
      rfl
    · rw [List.idxOf_cons_ne l h, List.takeWhile_cons_of_pos (by simp [h]), ih]
      rfl

/-- The place of the first occurrence of a number in a list of numbers, both computed in
polynomial time. -/
@[fun_prop]
theorem PolyTime.natIdxOf {l : γ → List ℕ} {x : γ → ℕ} (hl : PolyTime l) (hx : PolyTime x) :
    PolyTime fun c => (l c).idxOf (x c) := by
  have h : PolyTime fun c => ((l c).takeWhile fun y => !decide (y = x c)).length :=
    PolyTime.natLength (PolyTime.takeWhile (p := fun c y => !decide (y = x c))
      (PolyTime.bnot (PolyTime.natEq PolyTime.snd' (hx.comp PolyTime.fst'))) hl)
  exact h.congr fun c => (idxOf_eq_length_takeWhile (x c) (l c)).symm

end Complexity

namespace Graph

open Complexity

/-- The pairs of an edge list with every end replaced by the place of its first occurrence in
the list of all ends. -/
def compressPairs (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  l.map fun p => ((l.flatMap fun q => [q.1, q.2]).idxOf p.1,
    (l.flatMap fun q => [q.1, q.2]).idxOf p.2)

/-- The compressed pairs are computed in polynomial time. -/
theorem polyTime_compressPairs : PolyTime compressPairs := by
  have hends : PolyTime fun x : List (ℕ × ℕ) × ℕ × ℕ => x.1.flatMap fun q => [q.1, q.2] :=
    PolyTime.flatMap (g := fun (_ : List (ℕ × ℕ) × ℕ × ℕ) (q : ℕ × ℕ) => [q.1, q.2])
      (by fun_prop) PolyTime.fst'
  exact PolyTime.map (g := fun (l : List (ℕ × ℕ)) (p : ℕ × ℕ) =>
    ((l.flatMap fun q => [q.1, q.2]).idxOf p.1, (l.flatMap fun q => [q.1, q.2]).idxOf p.2))
    ((PolyTime.natIdxOf hends (by fun_prop)).prodMk (PolyTime.natIdxOf hends (by fun_prop)))
    polyTime_id

/-- The compressed pairs are the pairs of an edge list on `2 m + 1` vertices, `m` the number of
edges, with the same Tutte polynomial: the renaming is injective on the ends of the edges. -/
theorem exists_compressPairs_eq {n : ℕ} (es : List (Fin n × Fin n)) :
    ∃ es' : List (Fin (2 * es.length + 1) × Fin (2 * es.length + 1)),
      compressPairs (es.map fun p => ((p.1 : ℕ), (p.2 : ℕ))) =
        es'.map (fun p => ((p.1 : ℕ), (p.2 : ℕ))) ∧
      (Code.toGraph es').tuttePolynomialB = (Code.toGraph es).tuttePolynomialB := by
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
  have hmem : ∀ p ∈ es, ∀ x ∈ [p.1, p.2], (x : ℕ) ∈ ends := by
    intro p hp x hx
    rw [hends, List.mem_flatMap]
    refine ⟨((p.1 : ℕ), (p.2 : ℕ)), List.mem_map.2 ⟨p, hp, rfl⟩, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hlt : ∀ v : Fin n, ends.idxOf (v : ℕ) < 2 * es.length + 1 := fun v =>
    Nat.lt_succ_of_le (hlen ▸ List.idxOf_le_length)
  refine ⟨es.map fun p => (⟨ends.idxOf (p.1 : ℕ), hlt p.1⟩, ⟨ends.idxOf (p.2 : ℕ), hlt p.2⟩),
    ?_, tuttePolynomialB_toGraph_map es (fun v => ⟨ends.idxOf (v : ℕ), hlt v⟩) ?_⟩
  · rw [compressPairs, ← hends, List.map_map, List.map_map]
    rfl
  · intro p hp q hq x hx y hy hxy
    exact Fin.ext ((List.idxOf_inj (hmem p hp x hx)).1 (Fin.mk.inj hxy))

end Graph
