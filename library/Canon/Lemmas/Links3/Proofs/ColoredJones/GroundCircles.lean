import Canon.Lemmas.ColoredJones.Tail.VertexMinimal

/-!
# Circles of the all-`A` state

The relation `Diagram.PD.groundCircleRel` on the darts of a diagram says that two darts lie on one
circle of the state in which every crossing has its `A`-smoothing.  The circles of a state are the
official `Diagram.PD.Circle`, and `Diagram.PD.dartCircle` is the circle through a dart.

## Main results

* `Published3.Links.groundCircleRel_iff_dartCircle_eq`: two darts are related exactly when the
  circles through them are equal.
-/

namespace Published3.Links

/-- **Circles of the all-`A` state.**  Two darts of a diagram are related by
`Diagram.PD.groundCircleRel` exactly when the official circle of the all-`A` state through the first
dart is that through the second. -/
theorem groundCircleRel_iff_dartCircle_eq (D : Diagram.PD) (d d' : D.Dart) :
    D.groundCircleRel d d' ↔ D.dartCircle (fun _ => false) d = D.dartCircle (fun _ => false) d' :=
  (D.dartCircle_eq_iff_circleSetoid _ d d').symm

end Published3.Links
