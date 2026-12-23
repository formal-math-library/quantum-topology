/-
Cancelling pairs and slides of diagrams.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.StripRealize
import Canon.Lemmas.Kirby.EmbeddedTangle.StripSlide

/-!
# Cancelling pairs and slides of diagrams

The 2-deformations of diagrams that involve the closure of a distinguished strand are
2-deformations of the Kirby tangles in their classes.

## Main results

* `Kirby.CubeTangle.related_cancel_pair`: cancelling pairs.
* `Kirby.CubeTangle.related_slide`: slides.
-/

namespace Kirby.CubeTangle

variable {l l' : ℕ}

open KirbyDiagram

/-- A distinguished strand that stands at the right edge has a strip. -/
theorem exists_isStripOf_left (T : MarkedStrand l 0 l' 0) : ∃ A A' q η S 𝒟,
    AreEnds l 0 A ∅ ∧ AreEnds l' 0 A' ∅ ∧ IsStripOf (fun n => T.realize n) A ∅ A' ∅ q η S 𝒟 := by
  obtain ⟨A, B, h⟩ := exists_areEnds l 0
  obtain ⟨A', B', h'⟩ := exists_areEnds l' 0
  obtain rfl := Finset.card_eq_zero.1 h.card_right
  obtain rfl := Finset.card_eq_zero.1 h'.card_right
  obtain ⟨q, η, S, 𝒟, k⟩ := exists_isStripOf T h h'
  exact ⟨A, A', q, η, S, 𝒟, h, h', k⟩

/-- **Cancelling pairs**: the closure of a distinguished strand, with a dotted unknot round its
return strand, may be erased. -/
theorem related_cancel_pair (T : MarkedStrand l 0 l' 0) :
    Related T.ringedClosure (T.realize 0) := by
  obtain ⟨A, A', q, η, S, 𝒟, h, h', k⟩ := exists_isStripOf_left T
  exact related_cancel_pair_of_strip k h h'

/-- **Slides**: a strand slides over the closure of a distinguished strand. -/
theorem related_slide (T : MarkedStrand l 0 l' 0) :
    Related (T.closure.tensor (KirbyDiagram.id 1)) T.slid := by
  obtain ⟨A, A', q, η, S, 𝒟, h, h', k⟩ := exists_isStripOf_left T
  exact related_slide_of_strip k h h'

end Kirby.CubeTangle
