import Canon.Lemmas.Topology.CubeComplex.Combinatorial
import Canon.Published2.CubeComplex.Carrier

/-!
# Centres of cubes and carriers of points of a cube complex

## Main results

* `Published2.Links.CubeCarrier.cubeCentre_eq`: `CubeComplex.cubeCentre` is the official centre.
* `Published2.Links.CubeCarrier.openCell_eq`: `CubeComplex.openCell` is the official carrier.
-/

universe u

namespace Published2.Links.CubeCarrier

variable {X : Type u} [TopologicalSpace X] (K : _root_.CubeComplex X)

/-- The two centres of a cube are equal. -/
theorem cubeCentre_eq (p : Σ n, K.cell n) : K.cubeCentre p = CubeComplex.centre K p.2 :=
  congrArg (K.map p.2) (funext fun _ => Subtype.ext rfl)

/-- The two carriers of a point are equal. -/
theorem openCell_eq (x : X) : K.openCell x = CubeComplex.carrier K x := rfl

end Published2.Links.CubeCarrier
