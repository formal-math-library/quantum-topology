/-
The idempotents of the pieces of a glued diagram read on their codes.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.UnitCycle
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.CodeGenerators

/-!
# Idempotents of the pieces on their codes

A generator of one of the pieces of a glued diagram and a generator of a code of the piece that
occupy the same arc have idempotents with exchanged names, on the right piece when the first
loop runs on the arc `0` and on the left piece when it runs on the arc `1`.

## Main results

* `FloerTheory.BorderedUniqueness.rightIdem_eq_add_one`,
  `FloerTheory.BorderedUniqueness.leftIdem_eq_add_one`: the idempotents.
-/

open Set BorderedFloer BorderedFloer.CodeGluing

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- One of the two arcs of a diagram of genus one boundary is occupied, and not the other. -/
theorem mem_occupied_iff_notMem {Z : PointedMatchedCircle 1} {D : AnalyticBorderedDiagram Z}
    (y : D.Generator) {i j : Fin (2 * 1)} (h : i ≠ j) : i ∈ D.occupied y ↔ j ∉ D.occupied y := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (CurveArcs.card_occupied y)
  rw [ha, Finset.mem_singleton, Finset.mem_singleton]
  fin_cases i <;> fin_cases j <;> fin_cases a <;> first | exact absurd rfl h | simp

variable {W : PointedMatchedCircle 1} {m g : ℕ} {low : Fin m → Fin g ⊕ Fin 2} {x : Finset (Fin m)}

/-- **The idempotent of a code generator in the right piece.** -/
theorem rightIdem_eq_add_one {H : AnalyticBorderedDiagram W} {y : H.Generator}
    (h : (0 : Fin (2 * 1)) ∈ H.occupied y ↔ ∃ p ∈ x, low p = Sum.inr 0) :
    rightIdem H y = generatorIdem low x + 1 := by
  have h1 := mem_occupied_iff_notMem y (i := 1) (j := 0) (by decide)
  unfold rightIdem generatorIdem
  by_cases hx : ∃ p ∈ x, low p = Sum.inr 0
  · rw [if_pos hx, if_neg fun e => h1.1 e (h.2 hx), zero_add]
  · rw [if_neg hx, if_pos (h1.2 fun e => hx (h.1 e)), CharTwo.add_self_eq_zero]

/-- **The idempotent of a code generator in the left piece.** -/
theorem leftIdem_eq_add_one {L : AnalyticBorderedDiagram W.reverse} {y : L.Generator}
    (h : (1 : Fin (2 * 1)) ∈ L.occupied y ↔ ∃ p ∈ x, low p = Sum.inr 0) :
    leftIdem L y = generatorIdem low x + 1 := by
  have h1 := mem_occupied_iff_notMem y (i := 0) (j := 1) (by decide)
  unfold leftIdem generatorIdem
  by_cases hx : ∃ p ∈ x, low p = Sum.inr 0
  · rw [if_pos hx, if_neg fun e => h1.1 e (h.2 hx), zero_add]
  · rw [if_neg hx, if_pos (h1.2 fun e => hx (h.1 e)), CharTwo.add_self_eq_zero]

end FloerTheory.BorderedUniqueness

end
