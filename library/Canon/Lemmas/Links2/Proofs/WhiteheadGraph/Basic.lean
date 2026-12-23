/-
The Whitehead graph as a simple graph and as a graph with multiple edges.
-/
import Canon.Lemmas.GroupTheory.FreeGroup.CutVertex
import Canon.Published2.GroupTheory.WhiteheadGraph

/-!
# The Whitehead graph as a simple graph

The proof of Whitehead's cut vertex lemma uses a simple graph.  It has an edge between two different
letters exactly when they are joined by an edge of the published graph, which counts the places of
the words.

## Main result

* `Published2.Links.WhiteheadGraph.whiteheadGraph_adj_iff`
-/

namespace Published2.Links.WhiteheadGraph

variable {α ι : Type*}

/-- Two letters follow each other in a list that is written twice exactly when they do so in the
cyclic list. -/
theorem pair_isInfix_append_self_iff {γ : Type*} {L : List γ} {x y : γ} :
    [x, y] <:+: L ++ L ↔ ∃ i : Fin L.length,
      L[i] = x ∧ L[((i : ℕ) + 1) % L.length]'(Nat.mod_lt _ i.pos) = y := by
  have hget (j : ℕ) (hj : j < 2 * L.length) (hL : 0 < L.length) :
      (L ++ L)[j]? = some (L[j % L.length]'(Nat.mod_lt _ hL)) := by
    rcases lt_or_ge j L.length with h | h
    · simp [List.getElem?_append_left h, Nat.mod_eq_of_lt h, h]
    · simp [List.getElem?_append_right h, Nat.mod_eq_sub_mod h,
        Nat.mod_eq_of_lt (show j - L.length < L.length by omega),
        show j - L.length < L.length by omega]
  rw [List.infix_iff_getElem?]
  constructor
  · rintro ⟨k, hk, h⟩
    simp only [List.length_cons, List.length_nil, List.length_append] at hk
    have h₀ := h 0 (by simp)
    have h₁ := h 1 (by simp)
    rw [hget _ (by omega) (by omega), Option.some_inj] at h₀ h₁
    refine ⟨⟨k % L.length, Nat.mod_lt _ (by omega)⟩, by simpa using h₀, ?_⟩
    simpa [add_comm] using h₁
  · rintro ⟨i, rfl, rfl⟩
    refine ⟨i, by simp; omega, fun j hj => ?_⟩
    rw [hget _ (by simp at hj; omega) i.pos]
    rcases j with _ | _ | j
    · simp [Nat.mod_eq_of_lt i.isLt]
    · simp [add_comm]
    · exact absurd hj (by simp)

/-- Two letters are neighbours in the simple graph exactly when they are different and joined by an
edge of the Whitehead graph. -/
theorem whiteheadGraph_adj_iff (w : ι → List (α × Bool)) (u v : α × Bool) :
    (FreeGroup.whiteheadGraph (Set.range w)).Adj u v ↔
      u ≠ v ∧ (Published2.WhiteheadGraph.whiteheadGraph w).Adj u v := by
  have key (u v : α × Bool) : (∃ L ∈ Set.range w, [u, (v.1, !v.2)] <:+: L ++ L) ↔
      ∃ (i : ι) (k : Fin (w i).length), (w i)[k] = u ∧
        (w i)[((k : ℕ) + 1) % (w i).length]'(Nat.mod_lt _ k.pos) = (v.1, !v.2) := by
    simp only [Set.exists_range_iff, pair_isInfix_append_self_iff]
  have hinv (x y : α × Bool) : x = (y.1, !y.2) ↔ y = (x.1, !x.2) := by
    constructor <;> rintro rfl <;> simp
  rw [FreeGroup.whiteheadGraph, SimpleGraph.fromRel_adj, key, key]
  refine and_congr_right fun _ => ⟨?_, fun ⟨⟨i, k⟩, h⟩ => ?_⟩
  · rintro (⟨i, k, h₁, h₂⟩ | ⟨i, k, h₁, h₂⟩)
    · exact ⟨⟨i, k⟩, Sym2.eq_iff.2 (.inl ⟨h₁.symm, (hinv _ _).1 h₂⟩)⟩
    · exact ⟨⟨i, k⟩, Sym2.eq_iff.2 (.inr ⟨(hinv _ _).1 h₂, h₁.symm⟩)⟩
  · rcases Sym2.eq_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact .inl ⟨i, k, h₁.symm, (hinv _ _).1 h₂⟩
    · exact .inr ⟨i, k, h₂.symm, (hinv _ _).1 h₁⟩

end Published2.Links.WhiteheadGraph
