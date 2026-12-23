/-
A smooth radial cut-off function of a tube in Euclidean 3-space.
-/
import Canon.Lemmas.Knot.TubeCoordinates
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Radial cut-off functions of a tube

For a tube `T` around a knot of `ℝ³` and a radius `a > 0`, `Knot.Tube.radialCutoff T a` is a
smooth function on `ℝ³` which at the point `T 0 (t, w)` is a function of `‖w‖` alone, equal to `1`
for `‖w‖ ≤ a / 2` and to `0` for `‖w‖ ≥ a`, and which vanishes off the tube of radius `a`.

## Main results

* `Knot.Tube.radialCutoff_apply`, `Knot.Tube.radialCutoff_eq_one`,
  `Knot.Tube.radialCutoff_eq_zero`: the values.
* `Knot.Tube.contDiff_radialCutoff`: the smoothness.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Knot.Tube

variable {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The smooth function on `ℝ³` that is `1` on the tube of radius `a / 2` and `0` off the tube of
radius `a`, and depends only on the norm of the disc coordinate on the tube. -/
def radialCutoff (T : Tube K) (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  open Classical in
  if x ∈ T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) a) then
    Real.smoothTransition (4 * (a ^ 2 - ‖T.discCoordE 0 x‖ ^ 2) / (3 * a ^ 2)) else 0

/-- On the tube the cut-off is the given function of the norm of the disc coordinate. -/
theorem radialCutoff_apply (T : Tube K) {a : ℝ} (ha : 0 < a) (t : ℝ) (w : ℂ) :
    T.radialCutoff a (T 0 (t, w)) =
      Real.smoothTransition (4 * (a ^ 2 - ‖w‖ ^ 2) / (3 * a ^ 2)) := by
  by_cases h : T 0 (t, w) ∈ T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) a)
  · rw [radialCutoff, if_pos h, T.discCoordE_apply]
  · rw [radialCutoff, if_neg h]
    have hw : a < ‖w‖ := by
      by_contra hle
      exact h ⟨(t, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 (not_lt.1 hle)⟩, rfl⟩
    refine (Real.smoothTransition.zero_of_nonpos ?_).symm
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    nlinarith

/-- The cut-off is `1` on the tube of half the radius. -/
theorem radialCutoff_eq_one (T : Tube K) {a : ℝ} (ha : 0 < a) (t : ℝ) {w : ℂ}
    (hw : ‖w‖ ≤ a / 2) : T.radialCutoff a (T 0 (t, w)) = 1 := by
  rw [T.radialCutoff_apply ha]
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg w]

/-- The cut-off vanishes off the tube. -/
theorem radialCutoff_eq_zero (T : Tube K) {a : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) a)) : T.radialCutoff a x = 0 :=
  if_neg hx

/-- The cut-off is smooth. -/
theorem contDiff_radialCutoff (T : Tube K) {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ ∞ (T.radialCutoff a) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ range (T 0)
  · have h1 : ContDiffAt ℝ ∞ (fun y => ‖T.discCoordE 0 y‖ ^ 2) x :=
      (contDiff_norm_sq ℝ).contDiffAt.comp x
        ((T.contDiffOn_discCoordE 0).contDiffAt ((T.isOpen_range 0).mem_nhds hx))
    have h2 : ContDiffAt ℝ ∞
        (fun y => Real.smoothTransition
          (4 * (a ^ 2 - ‖T.discCoordE 0 y‖ ^ 2) / (3 * a ^ 2))) x :=
      Real.smoothTransition.contDiff.contDiffAt.comp x
        ((contDiffAt_const.mul (contDiffAt_const.sub h1)).div_const _)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [(T.isOpen_range 0).mem_nhds hx] with y hy
    obtain ⟨⟨t, w⟩, rfl⟩ := hy
    rw [T.radialCutoff_apply ha, T.discCoordE_apply]
  · have hC : IsClosed (T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) a)) :=
      (T.isCompact_image_prod 0 (isCompact_closedBall _ _)).isClosed
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hC.isOpen_compl.mem_nhds fun h => hx (image_subset_range _ _ h)] with y hy
    exact T.radialCutoff_eq_zero hy

end Knot.Tube
