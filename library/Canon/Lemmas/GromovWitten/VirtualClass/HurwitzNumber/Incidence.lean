/-
The graph of two words of transpositions.
-/
import Canon.AlgebraicGeometry.GromovWitten.TorusKnotBrane
import Canon.Lemmas.GromovWitten.Hurwitz.Count.Genus
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The graph of two words of transpositions

A bipartite graph with an edge for each cycle of a permutation, whose vertices are the orbits of two
words of transpositions, is connected when the letters of both generate a transitive group.

## Main definitions

* `GromovWitten.edgeDegrees`: the degrees of the edges at a vertex.

## Main results

* `GromovWitten.connected_incidenceGraph_iff`: the words that have a connected graph.
* `GromovWitten.card_vertices_le_of_connected`: a connected graph has at most one vertex more than
  edges.
-/

open Equiv Finset Function GromovWitten.TorusKnotBrane

namespace GromovWitten

variable {a b e : ℕ} {ends : Fin e → Fin a × Fin b}

/-- The degrees of the edges at a vertex. -/
def edgeDegrees (f : Fin e → Fin a × Fin b) (D : Fin e → ℕ) (v : Fin a ⊕ Fin b) : List ℕ :=
  ((List.finRange e).filter fun i => .inl (f i).1 = v ∨ .inr (f i).2 = v).map D

theorem edgeDegrees_inl (D : Fin e → ℕ) (u : Fin a) :
    edgeDegrees ends D (.inl u) = ((List.finRange e).filter fun i => (ends i).1 = u).map D := by
  simp [edgeDegrees]

theorem edgeDegrees_inr (D : Fin e → ℕ) (u : Fin b) :
    edgeDegrees ends D (.inr u) = ((List.finRange e).filter fun i => (ends i).2 = u).map D := by
  simp [edgeDegrees]

/-- The sum of the degrees at a vertex and the number of edges there. -/
theorem sum_edgeDegrees_add_length (D : Fin e → ℕ) (v : Fin a ⊕ Fin b) :
    (edgeDegrees ends D v).sum + (edgeDegrees ends D v).length =
      ∑ k with .inl (ends k).1 = v ∨ .inr (ends k).2 = v, (D k + 1) := by
  have h : ({k | .inl (ends k).1 = v ∨ .inr (ends k).2 = v} : Finset _) =
      ((List.finRange e).filter fun k => .inl (ends k).1 = v ∨ .inr (ends k).2 = v).toFinset := by
    ext k
    simp
  rw [h, List.sum_toFinset _ ((List.nodup_finRange e).filter _), List.sum_map_add]
  simp [edgeDegrees]

/-- Each vertex of a connected graph with an edge lies on an edge. -/
theorem surjective_of_connected (h : (incidenceGraph ends).Connected) (he : 0 < e) :
    Surjective (fun i => (ends i).1) ∧ Surjective fun i => (ends i).2 := by
  have : Nontrivial (Fin a ⊕ Fin b) :=
    ⟨.inl (ends ⟨0, he⟩).1, .inr (ends ⟨0, he⟩).2, Sum.inl_ne_inr⟩
  constructor
  · intro u
    obtain ⟨v, hv⟩ := h.preconnected.exists_adj_of_nontrivial (.inl u)
    obtain ⟨-, ⟨i, hi, -⟩ | ⟨i, -, hi⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hv
    · exact ⟨i, (Sum.inl.inj hi).symm⟩
    · cases hi
  · intro u
    obtain ⟨v, hv⟩ := h.preconnected.exists_adj_of_nontrivial (.inr u)
    obtain ⟨-, ⟨i, hi, -⟩ | ⟨i, -, hi⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hv
    · cases hi
    · exact ⟨i, (Sum.inr.inj hi).symm⟩

theorem edgeDegrees_ne_nil (h : (incidenceGraph ends).Connected) (he : 0 < e) (D : Fin e → ℕ)
    (v : Fin a ⊕ Fin b) : edgeDegrees ends D v ≠ [] := by
  obtain ⟨i, h⟩ : ∃ i, .inl (ends i).1 = v ∨ .inr (ends i).2 = v := by
    obtain u | u := v
    · obtain ⟨i, rfl⟩ := (surjective_of_connected h he).1 u
      exact ⟨i, .inl rfl⟩
    · obtain ⟨i, rfl⟩ := (surjective_of_connected h he).2 u
      exact ⟨i, .inr rfl⟩
  exact List.ne_nil_of_mem (List.mem_map_of_mem
    (List.mem_filter.2 ⟨List.mem_finRange i, decide_eq_true h⟩))

/-- A connected graph has at most one vertex more than edges. -/
theorem card_vertices_le_of_connected (h : (incidenceGraph ends).Connected) : a + b ≤ e + 1 := by
  have hs : (incidenceGraph ends).edgeSet ⊆
      Set.range fun i => s(Sum.inl (ends i).1, Sum.inr (ends i).2) := fun x hx => by
    induction x using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨-, ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩⟩ :=
        (SimpleGraph.fromRel_adj _ _ _).1 ((SimpleGraph.mem_edgeSet _).1 hx)
      exacts [⟨i, rfl⟩, ⟨i, Sym2.eq_swap⟩]
  have h1 := h.card_vert_le_card_edgeSet_add_one
  have h2 := (Nat.card_mono (Set.finite_range _) hs).trans (Finite.card_range_le _)
  simp only [Nat.card_sum, Nat.card_fin] at h1 h2
  omega

/-- **The graph of two words of transpositions** is connected when their letters generate a
transitive group. -/
theorem connected_incidenceGraph_iff {α : Type*} [Nonempty α] {v w : List (Perm α)}
    {c : α → Fin e} (hc : Surjective c)
    (h₁ : Surjective fun i => (ends i).1) (h₂ : Surjective fun i => (ends i).2)
    (hv : ∀ x y, (ends (c x)).1 = (ends (c y)).1 ↔ wordSetoid v x y)
    (hw : ∀ x y, (ends (c x)).2 = (ends (c y)).2 ↔ wordSetoid w x y) :
    (incidenceGraph ends).Connected ↔ wordSetoid (v ++ w) = ⊤ := by
  have hvw : wordSetoid v ≤ wordSetoid (v ++ w) := wordSetoid_le fun τ h _ =>
    ⟨⟨τ, Subgroup.subset_closure (List.mem_append_left _ h)⟩, rfl⟩
  have hwv : wordSetoid w ≤ wordSetoid (v ++ w) := wordSetoid_le fun τ h _ =>
    ⟨⟨τ, Subgroup.subset_closure (List.mem_append_right _ h)⟩, rfl⟩
  constructor
  · intro h
    let P : Fin a ⊕ Fin b → α → Prop := fun u x => .inl (ends (c x)).1 = u ∨ .inr (ends (c x)).2 = u
    have h0 : ∀ u x y, P u x → P u y → wordSetoid (v ++ w) x y := by
      rintro (u | u) x y (h | h) (h' | h') <;> cases h
      · exact hvw ((hv x y).1 (Sum.inl.inj h').symm)
      · cases h'
      · cases h'
      · exact hwv ((hw x y).1 (Sum.inr.inj h').symm)
    have h1 : ∀ u u', (incidenceGraph ends).Reachable u u' → ∀ x y, P u x → P u' y →
        wordSetoid (v ++ w) x y := fun u u' h => by
      rw [SimpleGraph.reachable_iff_reflTransGen] at h
      induction h with
      | refl => exact h0 u
      | tail _ h ih =>
        intro x y hx hy
        obtain ⟨-, ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).1 h
        all_goals obtain ⟨z, rfl⟩ := hc i
        · exact (wordSetoid _).trans (ih x z hx (.inl rfl)) (h0 _ z y (.inr rfl) hy)
        · exact (wordSetoid _).trans (ih x z hx (.inr rfl)) (h0 _ z y (.inl rfl) hy)
    exact eq_top_iff.2 fun x y _ => h1 _ _ (h.preconnected _ _) x y (.inl rfl) (.inl rfl)
  · intro h
    have hadj (i) : (incidenceGraph ends).Reachable (.inl (ends i).1) (.inr (ends i).2) :=
      ((SimpleGraph.fromRel_adj _ _ _).2 ⟨Sum.inl_ne_inr, .inl ⟨i, rfl, rfl⟩⟩ :
        (incidenceGraph ends).Adj _ _).reachable
    let s : Setoid α := (incidenceGraph ends).reachableSetoid.comap fun x => .inl (ends (c x)).1
    have hs : wordSetoid (v ++ w) ≤ s := wordSetoid_le fun τ hτ x => by
      change (incidenceGraph ends).Reachable (.inl _) (.inl _)
      obtain hτ | hτ := List.mem_append.1 hτ
      · have h := (hv (τ x) x).2 ⟨⟨τ, Subgroup.subset_closure hτ⟩, rfl⟩
        rw [h]
      · have h := (hw (τ x) x).2 ⟨⟨τ, Subgroup.subset_closure hτ⟩, rfl⟩
        exact (hadj _).trans (h ▸ (hadj _).symm)
    have h1 : ∀ u, ∃ x, (incidenceGraph ends).Reachable u (.inl (ends (c x)).1) := by
      rintro (u | u)
      · obtain ⟨i, rfl⟩ := h₁ u
        obtain ⟨x, rfl⟩ := hc i
        exact ⟨x, .refl _⟩
      · obtain ⟨i, rfl⟩ := h₂ u
        obtain ⟨x, rfl⟩ := hc i
        exact ⟨x, (hadj _).symm⟩
    obtain ⟨x₀⟩ := ‹Nonempty α›
    have : Nonempty (Fin a ⊕ Fin b) := ⟨.inl (ends (c x₀)).1⟩
    refine ⟨fun u u' => ?_⟩
    obtain ⟨x, hx⟩ := h1 u
    obtain ⟨y, hy⟩ := h1 u'
    exact hx.trans ((hs (h.symm ▸ trivial : wordSetoid (v ++ w) x y)).trans hy.symm)

end GromovWitten
