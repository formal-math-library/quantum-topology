import Canon.Lemmas.Diagram.CircleCount
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.ClassesSum
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TangleStateSum.BoxSum

/-!
# Circles of a resolved picture and circles of a state

A link diagram is a picture without a box and without further ends. When its crossings are
smoothed as in a state, the picture has the circles of the state, up to the components without
crossings.

## Main results

* `Published3.Links.BoxCircles.numCircles_eq_circles`
-/

open Canon

namespace Published3.Links.BoxCircles

/-- The circles of a state of a link diagram are those of the picture that consists of its
crossings, smoothed in this way, and the components without crossings. -/
theorem numCircles_eq_circles (D : Diagram.PD) (s : D.State) :
    D.numCircles s = BoxSum.circles (Q := Empty) (P := Empty) (Sum.map (Sum.map D.edge id) id)
      (fun c => if s c = D.oddOver c then 1 else 0) id id + D.loops := by
  let σ : D.Crossing → Fin 3 := fun c => if s c = D.oddOver c then 1 else 0
  have hs : D.smooth s = BoxSum.slotPairing σ := funext fun ⟨c, i⟩ => by
    rw [D.smooth_apply]
    have h : ∀ (b b' : Bool) (i : Fin 4),
        (if (decide (i = 1 ∨ i = 3) == b') = b then i + 1 else i - 1) =
          UnorientedDiagram.pairing (if b = b' then 1 else 0) i := by decide
    exact Prod.ext rfl (h _ _ i)
  have e : StateCircles.circleSetoid D.edge (D.smooth s) =
      generatedSetoid D.edge (BoxSum.slotPairing σ) :=
    congrArg Relation.EqvGen.setoid (funext₂ fun _ _ => propext (or_congr eq_comm (hs ▸ eq_comm)))
  rw [D.numCircles_eq, StateCircles.numCircles, e]
  refine congrArg (· + D.loops) (Nat.card_congr ?_)
  exact ((quotientSumMapEquiv.trans (Equiv.sumEmpty _ _)).trans
    (quotientSumMapEquiv.trans (Equiv.sumEmpty _ _))).symm

end Published3.Links.BoxCircles
