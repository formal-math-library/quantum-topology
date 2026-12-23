/-
The components of a code across a triangle flip.
-/
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.LinkPoly.MarkingFlip

/-!
# The components of a code across a triangle flip

## Main results

* `LinkPoly.KauffmanDescent.componentOf_trianglePerm`
-/

namespace LinkPoly

namespace KauffmanDescent

open Diagram PD Descent Goeritz

section Flip

variable {D : PD} {a b c : D.Dart}

/-- The exchange of passages at a triangle moves a dart along its strand: the two passages that
are exchanged are joined by a side of the triangle. -/
theorem componentOf_trianglePerm (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a)
    (d : D.Dart) : D.componentOf (D.trianglePerm a b c d) = D.componentOf d := by
  have hτ := triDart_injective hab hbc hac
  have hnext : ∀ u, D.componentOf (nextPass D u) = D.componentOf u := fun u => by
    rw [nextPass_apply, D.componentOf_edge, D.componentOf_opp]
  by_cases hd : d ∈ Set.range (triDart D a b c)
  · obtain ⟨p, rfl⟩ := hd
    have h4 : ∀ m : ZMod 4, (m = 2 ∨ m = 3) ∨ (m = 0 ∨ m = 1) := by decide
    have houter : ∀ p : Fin 3 × ZMod 4, p.2 = 0 ∨ p.2 = 1 →
        (triSwap p).2 = 2 ∨ (triSwap p).2 = 3 := by decide
    rcases h4 p.2 with hp | hp
    · rw [← nextPass_triDart_of_outer hτ h₁ h₂ h₃ p hp, hnext]
    · have hnp := nextPass_triDart_of_outer hτ h₁ h₂ h₃ (triSwap p) (houter p hp)
      rw [← trianglePerm_triDart hτ p, trianglePerm_trianglePerm hτ] at hnp
      have e := hnext (D.trianglePerm a b c (triDart D a b c p))
      rw [hnp] at e
      exact e.symm
  · rw [trianglePerm_of_notMem hd]

end Flip

end KauffmanDescent

end LinkPoly
