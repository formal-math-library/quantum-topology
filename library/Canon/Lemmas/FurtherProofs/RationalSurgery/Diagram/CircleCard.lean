/-
The type of circles of a state has `numCircles` elements.
-/
import Canon.Lemmas.Diagram.CircleCount

/-!
# The type of circles of a state has `numCircles` elements

`Canon.Diagram.Basic` counts the circles of a state through the cycles of a permutation, and
`Canon.Diagram.Circle` provides them as a finite type.  The two agree.

* `Diagram.PD.numComponents_eq_zero_iff`: a diagram has no component exactly when it has neither
  crossings nor loops.
-/

namespace FurtherProofs.RationalSurgery.Diagram

open _root_.Diagram

namespace PD

open _root_.Diagram.PD

/-- A diagram without crossings has as many components as loops. -/
theorem numComponents_of_numCrossings_eq_zero (D : PD) (h : D.numCrossings = 0) :
    D.numComponentsB = D.loops := by
  have hempty : IsEmpty D.Dart := by
    have : IsEmpty D.Crossing := by
      unfold Crossing
      rw [h]
      infer_instance
    infer_instance
  rw [numComponents_eq, StateCircles.numCircles]
  have : IsEmpty (Quotient (StateCircles.circleSetoid D.edge D.opp)) :=
    ⟨fun q => Quotient.inductionOn q fun d => hempty.false d⟩
  simp

/-- A diagram has no component exactly when it has neither crossings nor loops. -/
theorem numComponents_eq_zero_iff (D : PD) :
    D.numComponentsB = 0 ↔ D.numCrossings = 0 ∧ D.loops = 0 := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos D.numCrossings with h0 | hpos
    · exact ⟨h0, by rw [← numComponents_of_numCrossings_eq_zero D h0]; exact h⟩
    · exfalso
      rw [numComponents_eq, StateCircles.numCircles] at h
      have hne : Nonempty (Quotient (StateCircles.circleSetoid D.edge D.opp)) :=
        ⟨Quotient.mk _ ((⟨0, hpos⟩ : D.Crossing), 0)⟩
      have := Nat.card_pos (α := Quotient (StateCircles.circleSetoid D.edge D.opp))
      omega
  · rintro ⟨h0, hl⟩
    rw [numComponents_of_numCrossings_eq_zero D h0, hl]

end PD

end FurtherProofs.RationalSurgery.Diagram
