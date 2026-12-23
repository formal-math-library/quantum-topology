import Canon.Lemmas.Links3.Proofs.Diagram.SmallCodes
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.TorusKnotThreeFour

/-!
# The code of the torus knot `T(3, 4)`

The closure of the braid `(σ₁σ₂)⁴`, written out as a table, is the standard diagram of `T(3, 4)`.

## Main results

* `toLinkDiagram_torusLinkDiagram_three_four`: the two diagrams have the same code.
-/

open Diagram

namespace Published3.Links.TorusThreeFour

/-- **The standard diagram of `T(3, 4)`** has the code given by the table. -/
theorem toLinkDiagram_torusLinkDiagram_three_four :
    (torusLinkDiagram 3 4).1.toLinkDiagram (torusLinkDiagram 3 4).2 =
      Canon.LinkDiagram.torusThreeFour := by
  refine code_ext (n := 8) ?_ ?_ fun c => ?_
  · decide +kernel
  · decide +kernel
  · fin_cases c <;> rfl

end Published3.Links.TorusThreeFour
