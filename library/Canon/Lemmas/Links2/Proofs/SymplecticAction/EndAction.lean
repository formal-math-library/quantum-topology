import Canon.Lemmas.FloerAnalysis.REG.EndAction
import Canon.Published2.SymplecticAction

/-!
# The action at an end of a half strip

The proof that holomorphic strips decay at their ends uses the action of the segments `t = const` of
a map of the half strip `[0, 1] × [R, ∞)`, with the derivative taken up to the edges of the half
strip.  For a differentiable map it is the official symplectic action of the path which the map
makes of the segment.

## Main results

* `endAction_eq_linearAction`: the two actions agree.
-/

open Set FloerAnalysis

namespace Published2.Links.SymplecticAction

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- For a map that is differentiable on the half strip `[0, 1] × [R, ∞)`, up to the edges, and for
each time `t ≥ R`, the action at the end is the official symplectic action of the path
`s ↦ u (s, t)`. -/
theorem endAction_eq_linearAction (ω : V →L[ℝ] V →L[ℝ] ℝ) {u : ℝ × ℝ → V} {R t : ℝ}
    (hu : DifferentiableOn ℝ u (halfStrip R)) (ht : R ≤ t) :
    endAction ω u R t =
      Published2.SymplecticAction.linearAction ω.toBilinForm fun s => u (s, t) := by
  rw [endAction, Published2.SymplecticAction.linearAction, div_eq_inv_mul]
  congr 1
  refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun s hs => ?_
  exact congrArg (ω (u (s, t))) (hasDerivAt_segment hu hs ht).deriv.symm

end Published2.Links.SymplecticAction
