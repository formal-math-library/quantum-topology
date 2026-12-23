import Canon.Bridge.Proofs.Knot.BridgeNumber
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Published3.Knot.HeightMaxima

/-!
# The number of maxima of the height

Some proofs count the maxima of the height on a knot of period one by their parameters in one turn,
`Canon.Knot.numMaxima`. The official number `Published3.numHeightMaxima` counts the points of a knot
of period `2π`, and is infinite where there are infinitely many. The two agree under the change of
parameter `t ↦ 2πt` whenever there are finitely many maxima; otherwise the first number is `0`.

## Main results

* `Published3.Links.HeightMaxima.numMaxima_toPeriodOneKnot`
* `Published3.Links.HeightMaxima.numMaxima_eq`
-/

open scoped Manifold

namespace Published3.Links.HeightMaxima

/-- The number of maxima on a knot run with period one is the official number of maxima, or `0` if
that is infinite. -/
theorem numMaxima_toPeriodOneKnot (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    K.toPeriodOneKnot.numMaxima = (numHeightMaxima K).toNat :=
  (congrArg ENat.toNat K.encard_heightMaxima_eq).symm

/-- The number of maxima on a knot of period one is the official number of maxima on the same curve
run with period `2π`, or `0` if that is infinite. -/
theorem numMaxima_eq (K : Canon.Knot) : K.numMaxima =
    (numHeightMaxima (Knot.Link.ofPeriodOne K.1 (finCongr K.2.symm))).toNat := by
  obtain ⟨⟨m, c, h₁, h₂, h₃, h₄⟩, rfl : m = 1⟩ := K
  rw [← numMaxima_toPeriodOneKnot]
  exact congrArg _ (Subtype.ext (Knot.Link.toPeriodOne_ofPeriodOne ⟨1, c, h₁, h₂, h₃, h₄⟩).symm)

end Published3.Links.HeightMaxima
