import Canon.Bridge.Proofs.Knot.BridgeNumber
import Canon.Bridge.Proofs.Knot.Unoriented

/-!
# The bridge number of knots of period one and of period `2π`

Some proofs take the bridge number of knots `Canon.Knot` of period one; the official bridge number
is that of knots of period `2π`. The change of parameter `t ↦ 2πt` is a bijection between the two
kinds of knots, and it keeps the bridge number.

## Main results

* `Published3.Links.bridgeNumber_toPeriodOneKnot`
* `Published3.Links.bridgeNumber_eq`
-/

noncomputable section

open scoped Manifold

namespace Published3.Links

/-- The bridge number of a knot of period `2π` is the bridge number of the same curve run with
period one. -/
theorem bridgeNumber_toPeriodOneKnot
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    K.toPeriodOneKnot.bridgeNumber = Knot.bridgeNumber K :=
  Knot.Link.bridgeNumber_toPeriodOneKnot K

/-- The bridge number of a knot of period one is the official bridge number of the same curve run
with period `2π`. -/
theorem bridgeNumber_eq (K : Canon.Knot) :
    K.bridgeNumber = Knot.bridgeNumber (Knot.Link.ofPeriodOne K.1 (finCongr K.2.symm)) := by
  obtain ⟨⟨m, c, h₁, h₂, h₃, h₄⟩, rfl : m = 1⟩ := K
  rw [← Knot.Link.bridgeNumber_toPeriodOneKnot]
  exact congrArg _ (Subtype.ext (Knot.Link.toPeriodOne_ofPeriodOne ⟨1, c, h₁, h₂, h₃, h₄⟩).symm)

end Published3.Links
