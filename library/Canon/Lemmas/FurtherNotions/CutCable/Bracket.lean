/-
The bracket of a cut cable with Jones–Wenzl idempotents in its boxes.
-/
import Canon.Khovanov.ColouredHomology.KauffmanLins
import Canon.Lemmas.FurtherNotions.CutCable.StateCircles

/-!
# The bracket of a cut cable

The picture of a coloured link diagram has a bracket: each crossing is replaced by its smoothings,
each box by the Jones–Wenzl idempotent on its strands, and each closed curve by `q + q⁻¹`.  The
coloured Jones polynomial in the normalisation of Kauffman and Lins is this bracket up to a power of
`q` and a sign.

## Main definitions

* `FurtherNotions.CutCable.pictureBracket`: the bracket of the picture.

## Main results

* `FurtherNotions.CutCable.kauffmanLins_eq_pictureBracket`: the coloured Jones polynomial.
-/

namespace FurtherNotions.CutCable

open BarNatan Diagram Diagram.PD

variable {P : PD} {o : P.Orientation} {k : ℕ} {e : P.Component ≃ Fin k} {n : Fin k → ℕ}

/-- The bracket of a picture: a crossing is its `0`-smoothing minus `q` times its `1`-smoothing, a
box with `l` strands holds their Jones–Wenzl idempotent, and a closed curve counts `q + q⁻¹`. -/
noncomputable def pictureBracket (D : BoxedDiagram o e n) {r : ℕ} {l : Fin r → ℕ}
    (Ω : MarkedPoints o (colourMult e n) l) : RatFunc ℚ :=
  ∑ s : (P.cable (colourMult e n)).State, ∑ E : ∀ j, TemperleyLiebB.Diagram (l j) (l j),
    (-RatFunc.X) ^ (Finset.univ.filter fun c => s c = true).card *
      (∏ j, (TemperleyLiebB.TL.basis (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) (l j)).repr
        (TemperleyLiebB.jonesWenzl (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) (l j)) (E j)) *
      (RatFunc.X + RatFunc.X⁻¹) ^ ((D.1 Ω).smoothing (stateHoles D s E)).loopCount

variable (e n) in
/-- **The coloured Jones polynomial** is the bracket of the cut cable, rescaled. -/
theorem kauffmanLins_eq_pictureBracket (hn : ∀ i, 0 < n i) (cut : P.CutPoints o) :
    kauffmanLins e n hn cut = (-1) ^ cableNumNegative P o (colourMult e n) *
      RatFunc.X ^ ((cableNumPositive P o (colourMult e n) : ℤ) -
        2 * cableNumNegative P o (colourMult e n)) *
      pictureBracket (cutCable (o := o) e n) (cutMarks e n hn cut) := by
  have h : ∀ s (E : ∀ j, TemperleyLiebB.Diagram (n j) (n j)),
      stateSlots (P.cable (colourMult e n)) s E = stateHoles (cutCable (o := o) e n) s E :=
    fun s E => funext fun
      | Sum.inl _ => rfl
      | Sum.inr _ => rfl
  simp only [kauffmanLins, pictureBracket, stateLoops, h]

end FurtherNotions.CutCable
