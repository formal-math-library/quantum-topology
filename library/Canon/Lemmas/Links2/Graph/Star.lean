import Canon.Published2.Graph.Tree

/-!
# Stars

A star consists of a centre and of edges from the centre to any number of other vertices.  It is a
tree.

## Main definitions

* `Published2.Graph.star X`: the star with the ends `X`.
-/

namespace Published2.Graph

/-- The star with the ends `X`: an edge `inl x` runs from the centre `none` to each end `some x`,
and `inr x` is its reverse. -/
def star (X : Type*) : LinkGraph (Option X) (X ⊕ X) where
  reverse := Sum.swap
  reverse_reverse := Sum.swap_swap
  reverse_ne e := by cases e <;> simp
  target := Sum.elim some fun _ => none

/-- A star is a tree. -/
theorem isTree_star (X : Type*) : IsTree (star X) where
  nonempty := inferInstance
  exists_isEdgePath := by
    rintro (_ | x) (_ | y)
    exacts [⟨[], rfl⟩, ⟨[.inl y], rfl, rfl⟩, ⟨[.inr x], rfl, rfl⟩, ⟨[.inr x, .inl y], rfl, rfl, rfl⟩]
  eq_nil {x p} hp hr := by
    have key : ∀ (y : X) (q : List (X ⊕ X)) (z : Option X), IsEdgePath (star X) (some y) q z →
        IsReduced (star X) (.inl y :: q) → q = [] := by
      rintro y (_ | ⟨e, q⟩) z h1 h2
      · rfl
      · have h3 := (List.isChain_cons_cons.1 h2).1
        obtain e | e := e <;> simp_all [star, LinkGraph.source, IsEdgePath]
    obtain _ | ⟨e, q⟩ := p
    · rfl
    obtain e | e := e
    · obtain ⟨rfl, h⟩ := hp
      obtain rfl := key e q _ h hr
      simp [star, LinkGraph.source, IsEdgePath] at h
    · obtain ⟨rfl, h⟩ := hp
      obtain _ | ⟨f, q⟩ := q
      · simp [star, LinkGraph.source, IsEdgePath] at h
      obtain ⟨h1, hr⟩ := List.isChain_cons_cons.1 hr
      obtain ⟨h2, h⟩ := h
      obtain f | f := f
      · obtain rfl := key f q _ h hr
        simp_all [star, LinkGraph.source, IsEdgePath]
      · simp [star, LinkGraph.source] at h2

end Published2.Graph
