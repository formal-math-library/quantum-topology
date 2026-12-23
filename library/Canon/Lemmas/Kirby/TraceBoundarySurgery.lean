/-
The oriented boundary of a knot trace is the result of surgery on the framed knot.
-/
import Canon.Kirby.TwoHandlebody
import Canon.Lemmas.Kirby.TraceGluingBoundary

/-!
# The boundary of a knot trace

The boundary of the trace of a framed knot, with the boundary orientation, outward normal first,
is the result of surgery on the framed knot: off the handle it is the image of the
boundary sphere of the ball, on which the map of the ball preserves orientation, as it does so
on the open ball and is a local diffeomorphism up to the boundary there.

## Main result

* `Kirby.IsTwoHandlebody.exists_isBoundary_isSurgery`
-/

open scoped Manifold ContDiff
open Metric Set Function Topology Module Manifold.BoundaryStatement

noncomputable section

namespace Kirby

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]

/-- **The boundary of a trace.**  The boundary of the trace of a framed knot, with its
restricted charts, has an orientation for which it is the oriented boundary, and it is then the
result of surgery on the framed knot. -/
theorem IsTwoHandlebody.exists_isBoundary_isSurgery [IsManifold (𝓡∂ 4) ∞ W]
    [cs : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ((𝓡∂ 4).boundary W)]
    [IsManifold (𝓡 3) ∞ ((𝓡∂ 4).boundary W)] (hcs : ChartsRestrict (n := 4) cs)
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {o : Manifold.Orientation (𝓡∂ 4) W} (h : IsTwoHandlebody L W o) :
    ∃ oM : Manifold.Orientation (𝓡 3) ((𝓡∂ 4).boundary W),
      oM.IsBoundary Subtype.val o ∧ IsSurgery L ((𝓡∂ 4).boundary W) oM := by
  obtain ⟨-, T, hT, φ, g, η, hg, hη, hgd, hηd, hor⟩ := h
  exact TraceGluing.exists_isBoundary_isSurgery hcs hT
    ⟨φ, g, η 0, hg, hη 0,
      fun p hp => hgd p (by simpa [Set.mem_iUnion, Fin.exists_fin_one] using hp), hηd 0⟩ hor

end Kirby

end
