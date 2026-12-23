/-
The maps of Reidemeister moves are the matrices that the source draws.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.ExactFirst
import Canon.Lemmas.FoamCategories.Reidemeister.SecondExact
import Canon.Lemmas.FoamCategories.Reidemeister.ThirdExact

/-!
# The maps of Reidemeister moves are the source's matrices

* `FoamCat.IsSourceMatrix`: a chain map with the matrix that the source draws for such a move.
* `FoamCat.isReidemeisterMap_iff_of_isSourceMatrix`: **it is the only map of the move.**
-/

open GlFoam KhovanovStudies.LasagnaBraid

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {U : Set (ℝ × ℝ)} {D D' : DrawnDiagram} {f f' : GradedChainMap N D D' 0}

/-- The chain map has the matrix that the source draws for a first move in the disc `U`, for a
second one of strands that run the same way, or for a third one, there at `y = 0`, made or
undone. -/
def IsSourceMatrix (U : Set (ℝ × ℝ)) (f : GradedChainMap N D D' 0) : Prop :=
  (∃ g : GradedChainMap N D' D 0,
    U = StandardCurl.disc ∧ (HasFirstMatrix f g ∨ HasFirstMatrix g f) ∨
    U = StandardBigon.disc ∧ ∃ m, HasSecondMatrix m f g ∨ HasSecondMatrix m g f) ∨
  U = FloerLinks.ThirdMove.disc ∧ HasThirdMatrix f

/-- **The only map of a Reidemeister move is the source's matrix.** -/
theorem isReidemeisterMap_iff_of_isSourceMatrix (hN : 2 ≤ N) (h : IsSourceMatrix U f) :
    IsReidemeisterMap U f' ↔ f' = f := by
  obtain ⟨g, ⟨rfl, h | h⟩ | ⟨rfl, m, h | h⟩⟩ | ⟨rfl, h⟩ := h
  exacts [(h.isReidemeisterMap_iff (g' := g) hN).1, (h.isReidemeisterMap_iff (f' := g) hN).2,
    (h.isReidemeisterMap_iff (g' := g) hN).1, (h.isReidemeisterMap_iff (f' := g) hN).2,
    h.isReidemeisterMap_iff hN]

end FoamCat
