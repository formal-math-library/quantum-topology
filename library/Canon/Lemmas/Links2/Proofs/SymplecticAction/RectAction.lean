import Canon.Lemmas.FloerAnalysis.REG.Removal.Movement
import Canon.Published2.SymplecticAction

/-!
# The action in a rectangle

The removal of singularities of holomorphic strips uses the action of the segments `t = const` of a
map of the rectangle `[0, 1] × [a, b]`, without the factor `½` and with the derivative taken up to
the edges, `FloerAnalysis.rectAction`.  For a differentiable map it is twice the official symplectic
action of the path which the map makes of the segment.

## Main results

* `rectAction_eq_two_mul_linearAction`: the comparison of the two actions.
-/

open Set FloerAnalysis

namespace Published2.Links.SymplecticAction

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- For a map that is differentiable on the rectangle `[0, 1] × [a, b]`, up to the edges, and for
each time `t` in `[a, b]`, the doubled action in the rectangle is twice the official symplectic
action of the path `s ↦ u (s, t)`. -/
theorem rectAction_eq_two_mul_linearAction (ω : V →L[ℝ] V →L[ℝ] ℝ) {u : ℝ × ℝ → V} {a b t : ℝ}
    (hu : DifferentiableOn ℝ u (timeRect a b)) (ht : t ∈ Icc a b) :
    rectAction ω u a b t =
      2 * Published2.SymplecticAction.linearAction ω.toBilinForm fun s => u (s, t) := by
  rw [rectAction, Published2.SymplecticAction.linearAction, mul_inv_cancel_left₀ two_ne_zero]
  refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun s hs => ?_
  have hl : HasDerivAt (fun r : ℝ => (r, t)) ((1, 0) : ℝ × ℝ) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s t)
  have hd := HasFDerivWithinAt.comp_hasDerivAt s
    (hu (s, t) ⟨Ioo_subset_Icc_self hs, ht⟩).hasFDerivWithinAt hl
    (Filter.eventually_of_mem (Icc_mem_nhds hs.1 hs.2) fun r (hr : r ∈ Icc (0 : ℝ) 1) =>
      (⟨hr, ht⟩ : (r, t) ∈ timeRect a b))
  exact congrArg (ω (u (s, t))) hd.deriv.symm

end Published2.Links.SymplecticAction
