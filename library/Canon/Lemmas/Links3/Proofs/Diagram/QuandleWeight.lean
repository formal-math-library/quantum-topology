import Canon.Lemmas.Diagram.QuandleStateSumCount

/-!
# The weight of a crossing in a quandle colouring

The weight of a crossing for a 2-cocycle is read from the colours of the under arc on the right of
the over strand and of the over strand, with the sign of the crossing, or from the colours and the
directions at the first three darts of the crossing. The two weights are equal.

## Main results

* `Published3.Links.cocycleWeight_dart`
-/

namespace Published3.Links

open Diagram Diagram.PD Quandle

variable {X G : Type*} [Quandle X] [CommGroup G] {D : PD} {o : D.Orientation}

/-- The weight read from the first three darts of a crossing is the weight of the crossing. -/
theorem cocycleWeight_dart (φ : X → X → G) (C : D.QuandleColouring o X) (c : D.Crossing) :
    D.cocycleWeight φ o C.dart c = C.weight φ c := by
  have ov := D.isOver_eq c
  have h2 : o.out (c, 2) = !o.out (c, 0) := o.out_opp (c, 0)
  have h3 : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
  have e : (3 : ZMod 4) + 1 = 0 ∧ (1 : ZMod 4) + 1 = 2 ∧ (2 : ZMod 4) + 1 = 3 ∧
      ¬(2 : ZMod 4) = 1 ∧ ¬(2 : ZMod 4) = 3 ∧ ¬(0 : ZMod 4) = 1 ∧ ¬(0 : ZMod 4) = 3 := by decide
  rw [D.cocycleWeight_eq o C.dart c (fun _ => (quandleColouringEquiv D o C).1.2.2 _)
    (if D.oddOver c then if o.out (c, 1) then 0 else 2 else if o.out (c, 0) then 3 else 1)]
  simp only [Signed.crossingWeight, Signed.weight, signedColour]
  cases hb : D.oddOver c <;> cases h0 : o.out (c, 0) <;> cases h1 : o.out (c, 1) <;>
    simp [QuandleColouring.weight, rot, sign, rightUnderDart, ov, hb, h0, h1, h2, h3, e]

end Published3.Links
