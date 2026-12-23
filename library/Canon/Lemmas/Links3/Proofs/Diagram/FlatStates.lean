import Canon.Diagram.CrossingSign
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Knot.CrowellMurasugi.Code
import Canon.Lemmas.Knot.CrowellMurasugi.Crowell

/-!
# States of flat diagrams: signs and alternation

The proof of the theorem of Crowell and Murasugi records an oriented diagram as a state: a
permutation of the visits of its crossings, each of which heads east or north, and a choice `o` of
the crossings at which the visit that heads north is the upper one.

## Main results

* `Published3.Links.FlatStates.crossingSign_agreement`: the signs of a plane diagram.
* `Published3.Links.FlatStates.isAlternatingState_agreement`: alternating diagrams.
-/

open Diagram Knot.CrowellMurasugi LinkPoly.Descent

namespace Published3.Links.FlatStates

/-- **Signs of crossings.**  In a plane diagram let `o c` say whether the upper branch at the
crossing `c` is the one that points to the left of the other, as north does of east.  Then the sign
of `c` for the choice `o` is the official sign of `c`. -/
theorem crossingSign_agreement {n : ℕ} (D : PlaneDiagram n) :
    ∃ o : D.crossings → Bool,
      (∀ (c : D.crossings) (i j : Fin n) (s t : ℝ), D i s = c → D j t = c →
        0 < planeDet (deriv (D i) s) (deriv (D j) t) → (o c = true ↔ D.IsOver j t)) ∧
      ∀ c, crossingSign o c = D.crossingSign c := by
  refine ⟨fun c => decide (D.crossingSign c = -1), fun c i j s t hi hj hpos => ?_, fun c => ?_⟩
  · have hne : ¬SameParam i j s t := fun h => by
      rw [D.deriv_eq_of_sameParam h] at hpos
      simp [planeDet, mul_comm] at hpos
    rw [decide_eq_true_iff]
    by_cases ho : D.IsOver j t
    · refine iff_of_true ?_ ho
      unfold PlaneDiagram.crossingSign
      rw [if_neg]
      rintro ⟨i', j', s', t', h1, h2, ho', hu', hpos'⟩
      rw [D.planeDet_eq_of_over (hj.trans hi.symm) (fun h => hne h.symm) ho (h1.trans hj.symm)
        (h2.trans hj.symm) ho' hu', planeDet_swap] at hpos'
      linarith
    · refine iff_of_false ?_ ho
      unfold PlaneDiagram.crossingSign
      rw [if_pos ⟨i, j, s, t, hi, hj, (D.isOver_xor (hi.trans hj.symm) hne).2 ho, ho, hpos⟩]
      norm_num
  · have h : D.crossingSign c = 1 ∨ D.crossingSign c = -1 := by
      unfold PlaneDiagram.crossingSign
      split_ifs <;> simp
    rcases h with h | h <;> simp [crossingSign, h]

variable {D : PD}

/-- **Alternating diagrams.**  The state of an oriented diagram code is alternating exactly when the
code is. -/
theorem isAlternatingState_agreement (o : D.Orientation) :
    IsAlternatingState (succPerm o) (upperNorth o) ↔ D.IsAlternating := by
  refine ⟨fun h => ?_, fun h => upper_succPerm_iff o h⟩
  -- the arcs that leave a crossing
  have hout : ∀ d : D.Dart, o.out d = true → D.isOver (D.edge d) = !D.isOver d := fun d hd => by
    have ha := arrival_toVisit o (d := D.opp d) (by rw [o.out_opp, hd]; rfl)
    have h1 := isOver_arrival o (succPerm o (toVisit o (D.opp d)))
    have h2 := isOver_arrival o (toVisit o (D.opp d))
    have h3 := h (toVisit o (D.opp d))
    rw [arrival_succPerm, ha, nextPass_apply, D.opp_opp] at h1
    rw [ha, isOver_opp] at h2
    rw [h1, h2]
    simp [h3]
  intro d
  cases hd : o.out d
  · have h1 := hout (D.edge d) (by rw [o.out_edge, hd]; rfl)
    rw [D.edge_edge] at h1
    rw [h1, Bool.not_not]
  · exact hout d hd

end Published3.Links.FlatStates
