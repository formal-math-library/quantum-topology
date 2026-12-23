import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit
import Canon.Published2.Braid.WordMove

/-!
# Elementary moves between braid words

The moves of the proofs, written with existential quantifiers, are those of the inductive relation.

## Main results

* `Published2.Links.WordMove.isWordMove_iff`
-/

namespace Published2.Links.WordMove

variable {n : ℕ}

/-- **The two relations of elementary moves between braid words agree**, for every number of strands
and every two words. -/
theorem isWordMove_iff (w w' : List (Fin (n - 1) × Bool)) :
    Canon.BraidGroup.IsWordMove w w' ↔ Published2.Braid.IsWordMove w w' := by
  constructor
  · rintro (⟨u, v, i, b, rfl, rfl⟩ | ⟨u, v, i, j, h, rfl, rfl⟩ | ⟨u, v, i, j, h, rfl, rfl⟩) <;>
      rw [← List.append_assoc]
    · exact .cancel u v i b
    · rw [← List.append_assoc]
      exact .exchange u v h
    · rw [← List.append_assoc]
      exact .braid u v h
  · rintro (⟨u, v, i, b⟩ | ⟨u, v, h⟩ | ⟨u, v, h⟩)
    · exact .inl ⟨u, v, i, b, List.append_assoc _ _ _, rfl⟩
    · exact .inr (.inl ⟨u, v, _, _, h, List.append_assoc _ _ _, List.append_assoc _ _ _⟩)
    · exact .inr (.inr ⟨u, v, _, _, h, List.append_assoc _ _ _, List.append_assoc _ _ _⟩)

end Published2.Links.WordMove
