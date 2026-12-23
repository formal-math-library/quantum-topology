/-
Contracting an edge of a graph given by the ends of its edges.
-/
import Canon.Lemmas.Links2.Proofs.Graph.Tutte
import Canon.Other.Proofs.Lemmas.Combinatorics.EdgeContraction
import Canon.Published2.Multigraph.Contract

/-!
# Contracting an edge of a graph given by the ends of its edges

The proofs give a graph by the map that sends the two ends of each edge to their vertices, and
contract an edge that is no loop by renaming its second end to the first one
(`Canon.EdgeContraction.contract`).  This is the official contraction of the edge in a multigraph,
whose vertices are the classes of vertices for the identification of the two ends.

## Main definitions and results

* `Published2.Links.EdgeContraction.graph`: the multigraph with given ends of edges.
* `Published2.Links.EdgeContraction.vertexEquiv`: the vertices of the two contracted graphs.
* `Published2.Links.EdgeContraction.contract_graph`: the two contracted graphs agree.
-/

open scoped Graph

namespace Published2.Links.EdgeContraction

variable {V E : Type*}

/-- The multigraph with the vertices `V` and the edges `E`, where the ends of the edge `e` are
`endPoint (e, false)` and `endPoint (e, true)`. -/
abbrev graph (endPoint : E × Bool → V) : Graph V E :=
  Tutte.endsGraph (fun e => endPoint (e, false)) fun e => endPoint (e, true)

variable [DecidableEq V] {endPoint : E × Bool → V} {e₀ : E}
  (hne : endPoint (e₀, false) ≠ endPoint (e₀, true))

/-- When `e₀` is no loop, each class of vertices for the identification of the two ends of `e₀` has
exactly one member that is not the second end of `e₀`. -/
def vertexEquiv : {v // v ≠ endPoint (e₀, true)} ≃ Quot ((graph endPoint).IsLink e₀) where
  toFun v := Quot.mk _ v
  invFun := Quot.lift (fun v => if h : v = endPoint (e₀, true) then ⟨endPoint (e₀, false), hne⟩
    else ⟨v, h⟩) (by rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [hne])
  left_inv v := by simp [v.2]
  right_inv q := by
    induction q using Quot.ind with | mk v => ?_
    by_cases h : v = endPoint (e₀, true)
    · subst h
      simp only [dite_true]
      exact Quot.sound (Or.inl ⟨rfl, rfl⟩)
    · simp [h]

/-- An end of an edge in the contracted graph lies in the class of the same end in the graph. -/
theorem vertexEquiv_contract (e : {e // e ≠ e₀}) (s : Bool) :
    vertexEquiv hne (Canon.EdgeContraction.contract endPoint e₀ hne (e, s)) =
      Quot.mk _ (endPoint (e, s)) := by
  refine (vertexEquiv hne).symm.injective ?_
  rw [Equiv.symm_apply_apply]
  rfl

/-- **The contracted graphs agree**, for every graph given by the ends of its edges and every edge
`e₀` that is no loop: the official contraction has all classes as vertices and all edges but `e₀`,
and an edge joins two vertices in the contraction `Canon.EdgeContraction.contract` of the proofs
exactly when it joins their classes in the official one. -/
theorem contract_graph :
    V(Multigraph.contract (graph endPoint) e₀) = Set.univ ∧
      E(Multigraph.contract (graph endPoint) e₀) = {e₀}ᶜ ∧
      ∀ (e : {e // e ≠ e₀}) (v w : {v // v ≠ endPoint (e₀, true)}),
        (graph (Canon.EdgeContraction.contract endPoint e₀ hne)).IsLink e v w ↔
          (Multigraph.contract (graph endPoint) e₀).IsLink e (vertexEquiv hne v)
            (vertexEquiv hne w) := by
  refine ⟨?_, ?_, fun e v w => ?_⟩
  · exact Set.image_univ_of_surjective Quot.mk_surjective
  · exact (Set.compl_eq_univ_sdiff _).symm
  · have key : ∀ (u : {v // v ≠ endPoint (e₀, true)}) (s : Bool),
        u = Canon.EdgeContraction.contract endPoint e₀ hne (e, s) ↔
          Quot.mk _ (endPoint (e, s)) = vertexEquiv hne u := fun u s => by
      rw [← vertexEquiv_contract hne, eq_comm, (vertexEquiv hne).apply_eq_iff_eq]
    change (_ ∧ _ ∨ _ ∧ _) ↔ Relation.Map _ _ _ _ _ ∧ e.1 ∉ ({e₀} : Set E)
    rw [and_iff_left (show e.1 ∉ ({e₀} : Set E) from e.2), key, key, key, key]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, h1, h2⟩
      · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, h1, h2⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩

end Published2.Links.EdgeContraction
