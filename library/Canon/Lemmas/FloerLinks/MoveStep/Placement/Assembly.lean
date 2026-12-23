/-
Maps of moves in arbitrary position from the models.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.BigonMove
import Canon.Lemmas.FloerLinks.MoveStep.Placement.KinkMove
import Canon.Lemmas.FloerLinks.MoveStep.Placement.TriangleRedrawn

/-!
# Moves placed over their models

When every type of move has a model, the two sides of a positive move in a round disc have
redrawings with a map of the move.

## Main results

* `FloerLinks.MovePlacement.hasMoveMaps_of_models`: models give maps of moves in arbitrary
  position.
-/

noncomputable section

open GlFoam FoamCat

namespace FloerLinks.MovePlacement

/-- **Models give maps of moves in arbitrary position.** -/
theorem hasMoveMaps_of_models {N : ℕ} (h : HasMoveModels N) : HasMoveMaps N := by
  intro D D' c r m hr hag hap hap' hclean ht ht' hshape
  obtain ⟨a, k, k', hkind, hk, hk', hj, h₂, h₃⟩ := hshape
  rcases hkind with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩
  · exact exists_moveMaps_kink h hr hag hap hap' hclean ht ht' (.inl ⟨rfl, rfl⟩) hk hk' hj
  · exact exists_moveMaps_kink h hr hag hap hap' hclean ht ht' (.inr ⟨rfl, rfl⟩) hk hk' hj
  · exact exists_moveMaps_bigon h hr hag hap hap' hclean ht ht' (.inl ⟨rfl, rfl⟩) hk hk' hj
      (h₂ rfl).1 (h₂ rfl).2
  · exact exists_moveMaps_bigon h hr hag hap hap' hclean ht ht' (.inr ⟨rfl, rfl⟩) hk hk' hj
      (h₂ rfl).1 (h₂ rfl).2
  · obtain ⟨x, y, z, x', y', z', hl, hl', s₁, s₂, s₃, hpos, hrev, -, -⟩ := h₃ rfl
    exact exists_moveMaps_triangle h hr hag hap hap' hclean ht ht' hk hk' hj hl hl' s₁ s₂ s₃ hpos
      hrev

end FloerLinks.MovePlacement

end
