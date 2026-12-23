/-
Turnbacks in the words of sides.
-/
import Canon.Lemmas.FoamCategories.Kirby.Planar.LayerSquares

/-!
# Turnbacks in the words of sides

The word of a side splits at one of its members, and a row of turnbacks closes no circle.

## Main results

* `FoamCat.sideWord_middle`: the word around one member.
* `FoamCat.isCapsCups_slotWord`: turnbacks close no circle.
-/

open BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece

variable {r : ℕ}

/-- The word of a side around one of its members. -/
theorem sideWord_middle (M₁ M₃ : List (ℕ × List PlanarPiece)) (N : ℕ) (X : List PlanarPiece) :
    sideWord (M₁ ++ (N, X) :: M₃) = sideWord M₁ ++ X.map (PlanarPiece.move (sideTops M₁).sum) ++
      ((sideWord M₃).map (PlanarPiece.move (wordAfter N X))).map
        (PlanarPiece.move (sideTops M₁).sum) := by
  rw [sideWord_append]
  simp [sideWord, List.append_assoc]

/-- A turnback closes no circle. -/
theorem isCapsCups_slotWord {a A B : ℕ} (h : IsTurnback a A B) (x : TangleStrand r) :
    IsCapsCups A (slotWord a x A B) := by
  obtain ⟨f, -⟩ := h.fits_slotWord x
  simp only [slotWord, turnback] at f ⊢
  split_ifs at f ⊢
  · exact ⟨rfl, [], [.cup _], by simp, by simp, f, .refl _ _⟩
  · exact ⟨rfl, [.cap _], [], by simp, by simp, f, .refl _ _⟩
  · exact isCapsCups_nil A

end FoamCat

end
