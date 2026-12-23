/-
The word of four crossings in the ambient diagram of the braid-like third move.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdFrame
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelPieces

/-!
# The word in the ambient diagram

In the ambient diagram of a braid-like third move the three corners and the nearer new crossing
form the word `1212` of the model.

* `GlFoam.DrawnDiagram.BigonInsertion.isBraidWord`: the word.
* `GlFoam.DrawnDiagram.isPositive_three`: the signs of its two triangles.
-/

namespace GlFoam

namespace DrawnDiagram

/-- Both triples of the word are positive. -/
theorem isPositive_three {D : DrawnDiagram} {p : ℕ} {g : Fin p ⊕ Fin 5 ≃ Fin D.numCrossings}
    (hlo : ∀ i, D.IsPositive (g (.inr (lowerThree i))))
    (hup : ∀ i, D.IsPositive (g (.inr (upperThree i)))) (l : Bool) (i : Fin 3) :
    D.IsPositive (g (.inr ((if l then lowerThree else upperThree) i))) := by
  cases l
  exacts [hup i, hlo i]

namespace BigonInsertion

variable {D D' Dp : DrawnDiagram} {m : ThirdMatch D D' true}
  (b : BigonInsertion D Dp (m.corner 2, true) (m.corner 1, true)) {p : ℕ}
  {g : Fin p ⊕ Fin 5 ≃ Fin Dp.numCrossings}
  (hga : ∀ a, g (.inr a) =
    ![b.crossing (m.corner 0), b.crossing (m.corner 1), b.crossing (m.corner 2), b.near, b.far] a)

include hga

/-- **The word.**  Four of the five local crossings are crossings of a word `1212`. -/
theorem isBraidWord : Dp.IsBraidWord fun i : Fin 4 => g (.inr i.castSucc) := by
  refine ⟨fun i j h => Fin.castSucc_injective _ (Sum.inr_injective (g.injective h)), ?_, ?_⟩
  · rw [show ![g (.inr (Fin.castSucc 0)), g (.inr (Fin.castSucc 1)), g (.inr (Fin.castSucc 2))] =
      b.crossing ∘ m.corner from funext fun i => by fin_cases i <;> exact hga _]
    exact b.triangle_lower m.triangle
  · rw [show ![g (.inr (Fin.castSucc 1)), g (.inr (Fin.castSucc 2)), g (.inr (Fin.castSucc 3))] =
      ![b.crossing (m.corner 1), b.crossing (m.corner 2), b.near] from
        funext fun i => by fin_cases i <;> exact hga _]
    exact b.triangle_upper m.triangle

end BigonInsertion

end DrawnDiagram

end GlFoam
