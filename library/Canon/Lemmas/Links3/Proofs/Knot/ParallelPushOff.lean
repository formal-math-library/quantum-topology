import Canon.Bridge.Proofs.Surgery.VectorFramed
import Canon.Other.Proofs.Lemmas.Knot.Framing.Parallels
import Canon.Published3.Knot.PushOff

/-!
# Parallels of a framed link as push-offs

The proofs about cablings of framed links number the parallels `0, 1, 2, …` of a component. The
official push-offs of a framed link have a real number instead, by which the field is multiplied.
The parallel with the number `k` at the distance `ε` is the official push-off by `-k ε`.

## Main results

* `Published3.Links.FramedPushOff.parallelCurve_eq`
-/

noncomputable section

open Real

namespace Published3.Links.FramedPushOff

/-- **Parallels are push-offs.** For a framed link, read with the period one of the proofs, the
parallel with the number `p.2` of the component `p.1` is the official push-off of this component by
`-p.2 * ε`. -/
theorem parallelCurve_eq {n : ℕ} (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) {j : Fin n → ℕ}
    (ε : ℝ) (p : Σ i, Fin (j i)) (t : ℝ) :
    Canon.parallelCurve L.toPeriodOneFramed.curve L.toPeriodOneFramed.framing ε p t =
      FramedLink.pushOff L p.1 (-(p.2 : ℕ) * ε) (2 * π * t) :=
  rfl

end Published3.Links.FramedPushOff
