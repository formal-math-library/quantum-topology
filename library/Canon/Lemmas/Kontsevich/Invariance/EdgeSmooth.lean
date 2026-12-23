/-
The point of an edge of a picture that presents a knot depends smoothly on the height.
-/
import Canon.Lemmas.Kontsevich.Invariance.EdgeArcs
import Canon.Lemmas.Kontsevich.Invariance.PictureFamilyOfKnots
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# The point of an edge depends smoothly on the height

Let the picture `M` present the knot `K` with the critical parameters `s`. On the open arc of an
edge the height of the knot has no critical point, and the parameter `edgeParam K s e` of the
point of the edge is a left inverse of the height there. By the inverse function theorem it is a
smooth function of the height on the open interval of heights of the edge, with the inverse of
the derivative of the height as derivative. The position of the edge, the complex coordinate of
its point, is then a smooth function of the height as well.

## Main statements

* `Picture.PresentsBy.hasStrictDerivAt_edgeParam`, `Picture.PresentsBy.contDiffAt_edgeParam`: the
  parameter of the point of an edge at one height of the edge.
* `Picture.PresentsBy.hasDerivAt_edgeParam`: the derivative of the parameter of the point of an
  edge with respect to the height.
* `Picture.PresentsBy.contDiffOn_edgeParam`: the parameter of the point of an edge is a smooth
  function of the height.
* `Picture.PresentsBy.contDiffOn_pos`: the position of an edge is a smooth function of the
  height.
-/

open scoped Manifold ContDiff
open MeasureTheory ChordDiagram Set

noncomputable section

namespace Kontsevich

namespace Invariance

/-- The height along a knot has a strict derivative at every parameter. -/
theorem hasStrictDerivAt_height (K : Knot3) (x : ℝ) :
    HasStrictDerivAt (K.height 0) (deriv (K.height 0) x) x :=
  (K.contDiff_height 0).contDiffAt.hasStrictDerivAt (by simp)

namespace Picture.PresentsBy

variable {K : Knot3} {M : Picture} {s : Fin (M.c + 1) → ℝ}

/-- Near the point of an edge at one of its heights, the parameter of the point of the edge is a
left inverse of the height. -/
theorem eventually_edgeParam_height (hP : M.PresentsBy K s) {e : Fin M.c} {t : ℝ}
    (ht : M.Alive e t) :
    ∀ᶠ x in nhds (edgeParam K s e t), edgeParam K s e (K.height 0 x) = x := by
  have hx : edgeParam K s e t ∈ Ioo (s e.castSucc) (s e.succ) := hP.edgeParam_mem ht
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using hP.edgeParam_height hy

/-- The parameter of the point of an edge has a strict derivative in the height, the inverse of
the derivative of the height. -/
theorem hasStrictDerivAt_edgeParam (hP : M.PresentsBy K s) {e : Fin M.c} {t : ℝ}
    (ht : M.Alive e t) :
    HasStrictDerivAt (edgeParam K s e) (deriv (K.height 0) (edgeParam K s e t))⁻¹ t := by
  have h0 : deriv (K.height 0) (edgeParam K s e t) ≠ 0 :=
    hP.deriv_height_ne_zero (hP.edgeParam_mem ht)
  have h := (hasStrictDerivAt_height K (edgeParam K s e t)).to_local_left_inverse h0
    (hP.eventually_edgeParam_height ht)
  rwa [hP.height_edgeParam ht] at h

/-- The parameter of the point of an edge is a smooth function of the height at every height of
the edge. -/
theorem contDiffAt_edgeParam (hP : M.PresentsBy K s) {e : Fin M.c} {t : ℝ}
    (ht : M.Alive e t) : ContDiffAt ℝ ∞ (edgeParam K s e) t := by
  have h0 : deriv (K.height 0) (edgeParam K s e t) ≠ 0 :=
    hP.deriv_height_ne_zero (hP.edgeParam_mem ht)
  have hcd : ContDiffAt ℝ ∞ (K.height 0) (edgeParam K s e t) := (K.contDiff_height 0).contDiffAt
  have hfd : HasFDerivAt (K.height 0)
      ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ h0) : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ)
      (edgeParam K s e t) :=
    ((hasStrictDerivAt_height K (edgeParam K s e t)).hasStrictFDerivAt_equiv
      h0).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h := (hcd.to_localInverse hfd hn).congr_of_eventuallyEq
    ((hcd.hasStrictFDerivAt' hfd hn).localInverse_unique (hP.eventually_edgeParam_height ht))
  rwa [hP.height_edgeParam ht] at h

/-- The parameter of the point of an edge is differentiable in the height, with the
inverse of the derivative of the height as derivative. -/
theorem hasDerivAt_edgeParam (hP : M.PresentsBy K s) {e : Fin M.c} {t : ℝ} (ht : M.Alive e t) :
    HasDerivAt (edgeParam K s e) (deriv (K.height 0) (edgeParam K s e t))⁻¹ t :=
  (hP.hasStrictDerivAt_edgeParam ht).hasDerivAt

/-- The parameter of the point of an edge is a smooth function of the height. -/
theorem contDiffOn_edgeParam (hP : M.PresentsBy K s) (e : Fin M.c) :
    ContDiffOn ℝ ∞ (edgeParam K s e) (Ioo (M.lo e) (M.hi e)) :=
  fun _ ht => (hP.contDiffAt_edgeParam ⟨ht.1, ht.2⟩).contDiffWithinAt

/-- The position of an edge of a picture that presents a knot is a smooth function
of the height. -/
theorem contDiffOn_pos (hP : M.PresentsBy K s) (e : Fin M.c) :
    ContDiffOn ℝ ∞ (M.pos e) (Ioo (M.lo e) (M.hi e)) := by
  refine ((contDiff_planar_knot K).comp_contDiffOn (hP.contDiffOn_edgeParam e)).congr fun t ht => ?_
  have hta : M.Alive e t := ⟨ht.1, ht.2⟩
  have h := hP.pos e _ (hP.edgeParam_mem hta)
  rwa [hP.height_edgeParam hta] at h

end Picture.PresentsBy

end Invariance

end Kontsevich

end
