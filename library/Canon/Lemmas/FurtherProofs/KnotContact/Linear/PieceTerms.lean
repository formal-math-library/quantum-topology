/-
The linearised equation of a disc in the charts along it is the official one.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Identities

/-!
# The linearised equation in charts

Gluing linearises the equation of holomorphic maps in charts along a map, for a structure that is
given off the zero section alone.  Along a disc this is the official linearised equation in the
complex frame.

## Main results

* `KnotContact.linearTerm_eq_linearPotential`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness (punctured)

variable {J J' : Phase → Phase →L[ℝ] Phase} {N : Phase → Phase} {u : ℂ → Phase} {z : ℂ}

/-- The complex frame at a point depends on the structure at this point alone. -/
theorem complexFrame_congr {x : Phase} (h : J' x = J x) : complexFrame J' x = complexFrame J x := by
  rw [complexFrame, complexFrame, h]

/-- The term of order zero depends on the structure off the zero section alone. -/
theorem linearPotential_congr (h : EqOn J' J punctured) (hu : ContinuousWithinAt u upperHalf z)
    (h0 : (u z).2 ≠ 0) : linearPotential J' u upperHalf z = linearPotential J u upperHalf z := by
  have h1 : (fun w => complexFrame J' (u w)) =ᶠ[𝓝[upperHalf] z] fun w => complexFrame J (u w) := by
    filter_upwards [hu.snd.eventually_ne h0] with w hw using complexFrame_congr (h hw)
  have h2 : J' =ᶠ[𝓝 (u z)] J := by
    filter_upwards [(isOpen_fibre_ne_zero.mem_nhds h0 : {x : Phase | x.2 ≠ 0} ∈ 𝓝 (u z))] with y hy
      using h hy
  have h3 := complexFrame_congr (h h0)
  rw [linearPotential, linearPotential, h1.fderivWithin_eq h3, h2.fderiv_eq, h3, h h0]

/-- **The linearised equation of a disc** in the charts along it is the official one in the complex
frame. -/
theorem linearTerm_eq_linearPotential (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0})
    (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0}) (h : EqOn J' J punctured) (hz : z ∈ upperHalf)
    (hu : DifferentiableWithinAt ℝ u upperHalf z) (h0 : (u z).2 ≠ 0)
    (hi : (complexFrame J (u z)).IsInvertible)
    (hhol : fderivWithin ℝ u upperHalf z 1 + J (u z) (fderivWithin ℝ u upperHalf z Complex.I) = 0) :
    linearTerm N J' u z = linearPotential J u upperHalf z := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [linearTerm_eq hN (hJ.congr h) hz hu h0 (by rwa [complexFrame_congr (h h0)]), h h0, hhol,
    map_zero, map_zero, sub_zero, linearPotential_congr h hu.continuousWithinAt h0]

end KnotContact

end
