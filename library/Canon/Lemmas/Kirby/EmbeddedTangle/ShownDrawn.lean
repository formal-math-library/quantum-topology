/-
Drawn Kirby tangles are in the class of their diagrams.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.ShownClass
import Canon.Lemmas.Kirby.EmbeddedTangle.ShownHalves
import Canon.Lemmas.Kirby.EmbeddedTangle.ShownPieces
import Canon.Lemmas.Kirby.EmbeddedTangle.ShownStack

/-!
# Drawn Kirby tangles in the cube

If a diagram draws a Kirby tangle in the cube, then this tangle is in the class of the diagram.  The
pieces of the diagram are drawn in boxes of their own.  They are shown by Kirby tangles in the cube,
and these are put together in the same way as the pieces.

## Main results

* `Kirby.CubeTangle.hasClass_of_draws`.
-/

open StatementNotions

noncomputable section

namespace Kirby.CubeTangle

variable {X Y : Finset ℝ} {p q a c m : ℕ}

theorem exists_shows_of_isPiece {K : KirbyTangle a c 0} {D : KirbyDiagram p q} (h : IsPiece D K) :
    ∃ (X Y : Finset ℝ) (L : CubeTangle X Y), L.Shows K ∧ HasClass D L := by
  obtain ⟨X, Y, L, hL⟩ := exists_shows K
  exact ⟨X, Y, L, hL, hL.hasClass_of_isPiece h⟩

/-- A drawn Kirby tangle is shown by one in the cube which is in the class of the diagram. -/
theorem exists_shows_of_draws {D : KirbyDiagram p q} {K : KirbyTangle a c m} (h : Draws D K) :
    ∃ (X Y : Finset ℝ) (L : CubeTangle X Y), L.Shows K ∧ HasClass D L := by
  induction h with
  | id v h => exact exists_shows_of_isPiece (isPiece_strands h)
  | crossing o s t h => exact exists_shows_of_isPiece (isPiece_crossing h)
  | cup s h => exact exists_shows_of_isPiece (isPiece_cup h)
  | cap s h => exact exists_shows_of_isPiece (isPiece_cap h)
  | ring v s => exact exists_shows_ring v s
  | bundleCrossing o p q _ ih =>
    obtain ⟨X, Y, L, h, h'⟩ := ih
    exact ⟨X, Y, L, h, h'.of_simpleCrossings⟩
  | comp _ _ h hd _ ih₁ ih₂ =>
    obtain ⟨X₁, Y₁, M₁, s₁, c₁⟩ := ih₁
    obtain ⟨X₂, Y₂, M₂, s₂, c₂⟩ := ih₂
    obtain ⟨X, Y, Z, L₁, L₂, L, h₁, h₂, hL, hs⟩ := exists_shows_isStack h hd
    exact ⟨X, Z, L, hL, (s₁.hasClass h₁ c₁).stack (s₂.hasClass h₂ c₂) hs⟩
  | tensor _ _ h hd _ ih₁ ih₂ =>
    obtain ⟨X₁, Y₁, M₁, s₁, c₁⟩ := ih₁
    obtain ⟨X₂, Y₂, M₂, s₂, c₂⟩ := ih₂
    obtain ⟨L, hL⟩ := exists_isHalves M₁ M₂ (fun _ => mem_endHalves) fun _ => mem_endHalves
    exact ⟨_, _, L, s₁.isHalves s₂ hL h hd, c₁.halves c₂ hL⟩
  | planarIsotopy _ h ih =>
    obtain ⟨X, Y, L, hL, h'⟩ := ih
    exact ⟨X, Y, L, hL.of_freeEndIsotopic (.of_isPlanarIsotopic h), h'⟩

/-- **Drawn Kirby tangles are in the class of their diagram.** -/
theorem hasClass_of_draws {L : CubeTangle X Y} {D : KirbyDiagram p q}
    (h : Draws D L.toKirbyTangle) : HasClass D L := by
  obtain ⟨X', Y', L', hL, h'⟩ := exists_shows_of_draws h
  exact hL.hasClass L.shows_self h'

end Kirby.CubeTangle

end
