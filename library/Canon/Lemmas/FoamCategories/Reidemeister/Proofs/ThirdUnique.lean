/-
The maps of a third Reidemeister move of a link are the source's up to homotopy.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.Proofs.ThirdMoveUnique
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.ThirdMatrixMap

/-!
# The maps of third moves are the source's

The chain maps that the source draws for a third move form a line of homotopic maps.  So a map of
the move is the source's if it is homotopic to one of them.

* `KhovanovStudies.LasagnaBraid.HasThirdMatrix.isHomotopic`: **every map of a third move of a link
  diagram is homotopic to the one with the source's matrix.**
* `KhovanovStudies.LasagnaBraid.HasThirdMatrix.isHomotopyInverse`: every map of the move undone is
  inverse to it.
-/

open GlFoam FoamCat FloerLinks FloerLinks.ThirdMove

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ}

/-- In the disc the strands after the move reach the rim only in their ends. -/
theorem HasThirdMatrix.touchesRimAtEnds {D D' : DrawnDiagram} {f : GradedChainMap N D D' 0}
    (h : HasThirdMatrix f) : TouchesRimAtEnds D' disc := by
  obtain ⟨-, -, -, -, hs, -, -, -⟩ | ⟨-, -, hs, -, -, -, -, -⟩ := h
  all_goals
    have h := MovePlacement.touchesRimAtEnds_of_sameInside (touchesRimAtEnds_side _) hs
    exact h

variable {X : DrawnLink} {D : DrawnDiagram} {f f' : GradedChainMap N X.diagram D 0}
  {g : GradedChainMap N D X.diagram 0}

/-- **Every map of a third move of a link diagram is homotopic to the one with the source's
matrix.** -/
theorem HasThirdMatrix.isHomotopic (hN : 2 ≤ N) (h : HasThirdMatrix f)
    (h' : IsReidemeisterMap disc f') : FoamKom.IsHomotopic f' f :=
  FurtherTheory.isHomotopic_of_drawnLink hN h' h.isReidemeisterMap h.touchesRimAtEnds

/-- **Every map of such a move undone is inverse to it** up to homotopy. -/
theorem HasThirdMatrix.isHomotopyInverse (hN : 2 ≤ N) (h : HasThirdMatrix f)
    (hg : IsReidemeisterMap disc g) : f.IsHomotopyInverse g := by
  obtain ⟨f', hf', hinv⟩ := hg.exists_inverse
  obtain ⟨e₁, e₂⟩ := FoamKom.homMk_comp_of_isHomotopyInverse (X := ⟨D⟩) (Y := ⟨X.diagram⟩) hinv
  have e := (FoamKom.homMk_eq_iff (X := ⟨X.diagram⟩) (Y := ⟨D⟩)).2 (h.isHomotopic hN hf')
  exact TangleMaps.isHomotopyInverse_of_homMk (e ▸ e₂) (e ▸ e₁)

end KhovanovStudies.LasagnaBraid
