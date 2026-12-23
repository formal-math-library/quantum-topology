/-
The arcs between the boundary curves of a pair of pants: the numbers of the proofs and the official
ones.
-/
import Canon.Lemmas.Surface.PantsPattern.SlideOffset
import Canon.Published2.PantsDiagram

/-!
# Arcs in the pairs of pants of a pattern

## Main result

* `Published2.Links.PantsDiagram.loopSplit_eq_iff`: the numbers `Surface.PantsPattern.loopSplit` are
  the official numbers of arcs exactly when the triangle inequalities hold.
-/

open Published2.PantsDiagram

namespace Published2.Links.PantsDiagram

/-- **The numbers of arcs agree** for all numbers `n i` of end points on the boundary curves of a
pair of pants with an even sum and the triangle inequalities: the number at the port `j` is that of
the arcs between the boundary curves `j` and `j + 2`.  Without the triangle inequalities some of
the numbers differ. -/
theorem loopSplit_eq_iff {P Γ : Type*} {Q : Surface.PantsPattern P Γ} {k : Γ ⊕ P × Fin 3 × Bool → ℤ}
    {p : P} {n : Fin 3 → ℕ} (hn : ∀ i, k (.inl (Q.curve p i)) = n i)
    (heven : Even (n 0 + n 1 + n 2)) :
    (∀ j, Q.loopSplit k p j = arcCount n j (j + 2)) ↔ ∀ j, n j ≤ n (j + 1) + n (j + 2) := by
  obtain ⟨m, hm⟩ := heven
  have h (j : Fin 3) : Q.loopSplit k p j = (n j + n (j + 2) - n (j + 1)) / 2 := by
    simp only [Surface.PantsPattern.loopSplit, hn]
  simp only [h, Fin.forall_fin_succ, arcCount]
  simp [show (-2 : Fin 3) = 1 from rfl, show (-1 : Fin 3) = 2 from rfl]
  split_ifs <;> omega

end Published2.Links.PantsDiagram
