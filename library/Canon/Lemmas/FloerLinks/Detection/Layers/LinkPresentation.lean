/-
Layered presentations of links give twisted non-vanishing.
-/
import Canon.Lemmas.FloerLinks.Detection.Layers.LayeredChain
import Canon.Lemmas.FloerLinks.Detection.Layers.Presentation

/-!
# Twisted non-vanishing from layered presentations

A link that has a layered presentation, when it has at least two components and is not split, has
twisted non-vanishing (`FloerLinks.Detection.twistedNonvanishing_of_layeredPresentation`).
-/

open scoped Manifold
open Metric

namespace FloerLinks.Detection

/-- **Twisted non-vanishing from a layered presentation.** -/
theorem twistedNonvanishing_of_layeredPresentation {k : Type} [Field k] {l : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : 2 ≤ l → ¬ IsSplit L → Nonempty (LayeredPresentation L)) : TwistedNonvanishing k L :=
  twistedNonvanishing_of_isExactSide fun hl hs =>
    let ⟨P⟩ := h hl hs
    ⟨_, P.diagram, P.cols, P.rows, P.curve, P.next, P.numSquares, P.square, P.sign, P.weight,
      P.level, P.lo, P.hi, P.presents, P.records, P.isCurve, P.chain, P.injective, P.solid,
      P.mem_box, P.inner, P.used, P.exact_neg⟩

end FloerLinks.Detection
