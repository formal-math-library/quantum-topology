import Canon.Published2.GraphMap.Edge

/-!
# Edges and oriented edges

Every edge carries two oriented edges, which are each other's reverse.
-/

namespace Published2.Graph

variable {V L : Type*} (Γ : LinkGraph V L)

/-- Two oriented edges lie on one edge exactly if they are equal or each other's reverse. -/
theorem edge_eq_edge_iff {e e' : L} : edge Γ e = edge Γ e' ↔ e' = e ∨ e' = Γ.reverse e := by
  refine ⟨fun h => ?_, ?_⟩
  · let P : Edge Γ → Prop := Quot.lift (fun a => e' = a ∨ e' = Γ.reverse a) fun a b hab => by
      rw [hab, Γ.reverse_reverse, or_comm]
    have hP : P (edge Γ e') := .inl rfl
    rwa [← h] at hP
  · rintro (rfl | rfl)
    · rfl
    · exact Quot.sound rfl

/-- The reverse of an oriented edge lies on the same edge. -/
theorem edge_reverse (e : L) : edge Γ (Γ.reverse e) = edge Γ e :=
  (edge_eq_edge_iff Γ).2 (.inr (Γ.reverse_reverse e).symm)

/-- Every edge carries an oriented edge. -/
theorem edge_surjective : Function.Surjective (edge Γ) := Quot.mk_surjective

end Published2.Graph
