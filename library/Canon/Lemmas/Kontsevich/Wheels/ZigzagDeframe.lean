/-
The deframing section gives back the closure of the zigzag of the Knizhnik–Zamolodchikov
associator.
-/
import Canon.Kontsevich.Framed
import Canon.Lemmas.StrandChord.CircleClosure
import Canon.Lemmas.StrandChord.ZigzagDeframe

/-!
# The closure of the zigzag as a series of framed chord diagrams

The closure of the zigzag of the Knizhnik–Zamolodchikov associator, a series of chord diagrams on
a circle, is the lift of its own class among the unframed chord diagrams: the deframing operator
fixes each of its terms (`StrandChord.deframe_closure_component_zigzag_kzAssociator`).
-/

namespace Kontsevich

open StrandChord ChordDiagram

/-- The closure of the zigzag of the Knizhnik–Zamolodchikov associator has no isolated-chord
part: the section induced by the deframing operator sends its class among the unframed chord
diagrams back to it. -/
theorem toFramed_toReduced_circleClosure_zigzag :
    framedIntegral.toFramed
        (Space.Completed.toReduced ℂ 1 (circleClosure ℂ (zigzag ℂ kzAssociator)))
      = circleClosure ℂ (zigzag ℂ kzAssociator) := by
  funext d
  apply Subtype.ext
  show unframedSection ℂ 1 (Space.toReduced ℂ 1 (circleClosure ℂ (zigzag ℂ kzAssociator) d)) = _
  rw [unframedSection_toReduced, circleClosure_apply,
    deframe_closure_component_zigzag_kzAssociator]

end Kontsevich
