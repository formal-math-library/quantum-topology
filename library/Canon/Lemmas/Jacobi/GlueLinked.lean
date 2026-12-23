import Canon.Lemmas.Jacobi.GlueInto
import Canon.Lemmas.Jacobi.Sum

/-!
# Vertices joined to a leg, before and after a graph is glued in

If every trivalent vertex of the graph obtained by gluing a graph `G` into a graph `E` is joined
to a leg that is left, then every trivalent vertex of `E` is joined to a leg of `E`.
-/

namespace Jacobi

namespace Diagram

variable {V W L N : Type*} [DecidableEq V] [DecidableEq W] [DecidableEq L] [DecidableEq N]
  [Fintype L] [Fintype N]

/-- If, after a graph `G` is glued into a graph `E`, every trivalent vertex is joined to a leg
that is left, then already in `E` every trivalent vertex is joined to a leg. -/
theorem exists_linked_of_glue_sum (G : Diagram V L) (E : Diagram W N) (φ : L ↪ N)
    (h : (G.sum E).GlueValid (matching φ))
    (hl : ∀ v : V ⊕ W, ∃ l, ((G.sum E).glue (matching φ) h).Linked (Sum.inl v) (Sum.inr l)) :
    ∀ w : W, ∃ n : N, E.Linked (Sum.inl w) (Sum.inr n) := by
  intro w
  obtain ⟨l, hwl⟩ := hl (Sum.inr w)
  -- along a chain of edges of the glued graph that starts at `w`, either a leg of `E` has
  -- been reached inside `E`, or the chain is still at a vertex of `E` reached inside `E`
  have key : ∀ b, ((G.sum E).glue (matching φ) h).Linked (Sum.inl (Sum.inr w)) b →
      (∃ n : N, E.Linked (Sum.inl w) (Sum.inr n)) ∨
        ∃ w' : W, b = Sum.inl (Sum.inr w') ∧ E.Linked (Sum.inl w) (Sum.inl w') := by
    intro b hb
    induction hb with
    | refl => exact Or.inr ⟨w, rfl, Linked.refl E _⟩
    | tail _ hbc ih =>
      rcases ih with ih | ⟨w', rfl, hw'⟩
      · exact Or.inl ih
      · obtain ⟨x, hx, rfl⟩ := hbc
        rcases x with ⟨v, i⟩ | l'
        · obtain rfl : v = Sum.inr w' := Sum.inl_injective hx
          have hpair := glueIncl_glue_pair (G.sum E) h (Sum.inl (Sum.inr w', i))
          have hp : (G.sum E).pair (Sum.inl (Sum.inr w', i)) =
              sumEquiv V W L N (Sum.inr (E.pair (Sum.inl (w', i)))) :=
            sum_pair_inr G E (Sum.inl (w', i))
          have hlink := E.linked_pair (Sum.inl (w', i))
          rcases hq : E.pair (Sum.inl (w', i)) with ⟨w'', i'⟩ | n
          · -- the edge ends at a vertex of `E`: the chain of glued edges stops there
            rw [hq] at hp hlink
            have hend : (G.sum E).glueEnd (matching φ)
                (glueIncl (matching φ) (Sum.inl (Sum.inr w', i))) = Sum.inl (Sum.inr w'', i') := by
              show (G.sum E).chase (matching φ) _ ((G.sum E).pair (Sum.inl (Sum.inr w', i))) = _
              rw [hp]
              exact chase_of_fixed _ _ _ rfl
            rw [hend] at hpair
            have hx' : ((G.sum E).glue (matching φ) h).pair (Sum.inl (Sum.inr w', i)) =
                Sum.inl (Sum.inr w'', i') := glueIncl_injective (matching φ) hpair
            rw [hx']
            exact Or.inr ⟨w'', rfl, hw'.trans hlink⟩
          · -- the edge ends at a leg of `E`
            rw [hq] at hlink
            exact Or.inl ⟨n, hw'.trans hlink⟩
        · exact absurd hx (by simp [vertexOf])
  rcases key _ hwl with h1 | ⟨w', hw', -⟩
  · exact h1
  · exact absurd hw' (by simp)

end Diagram

end Jacobi
