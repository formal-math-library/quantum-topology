/-
The number of critical points of the height on a component, in the two parameters.
-/
import Canon.Bridge.Proofs.Kontsevich.Integral
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Invariance.CriticalCount

/-!
# Critical points of the height on a component

`Canon.Kontsevich.criticalCount γ i` counts the critical points of the height on the `i`-th curve
of a family of curves of period one.  The official `Kontsevich.numCritical L i` counts those on the
`i`-th component of a link of period `2π`.  The change of parameter `t ↦ 2πt` keeps the number.

## Main results

* `Published3.Links.criticalCount_periodOneCurve`: the agreement, for every link.
-/

open scoped Manifold

namespace Published3.Links

/-- **The number of critical points in one turn is the official number of critical points.**  For
every link of period `2π` and each of its components, the curves of period one of the link have as
many critical points of the height in one turn as the official count of the link. -/
theorem criticalCount_periodOneCurve {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) :
    Canon.Kontsevich.criticalCount (Kontsevich.periodOneCurve L) i = Kontsevich.numCritical L i :=
  L.numCriticalPoints_toPeriodOne i

end Published3.Links
