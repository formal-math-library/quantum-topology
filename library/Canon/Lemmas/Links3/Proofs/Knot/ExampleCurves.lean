import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Lemmas.Knot.AmbientEquivalence
import Canon.Lemmas.Knot.Rotation
import Canon.Other.Proofs.Lemmas.Knot.ExampleCurves
import Canon.Published3.Knot.OneCrossingUnknot

/-!
# The explicit unknot with one crossing and the explicit Hopf link

The proofs on projections of links use two explicit links of period one. The unknot over a figure
eight is the official unknot with one negative crossing, turned about the vertical axis. The Hopf
link of an ellipse and a circle is the official Hopf link with its second circle reversed.

## Main results

* `Published3.Links.ExampleCurves.curve_curlKnot`, `curlKnot_isIsotopic`
* `Published3.Links.ExampleCurves.hopfLink_isIsotopic`, `hopfLink_isIsotopicUnoriented`
-/

open Real

namespace Published3.Links.ExampleCurves

/-- **The unknot over a figure eight** is the official unknot with one negative crossing after a
quarter turn about the vertical axis, with the parameter moved by a quarter of the period. -/
theorem curve_curlKnot (t : ℝ) :
    Canon.KnotExample.curlKnot.curve (0 : Fin 1) t =
      Knot.rotZ (π / 2) ((oneCrossingUnknot false).toPeriodOne.curve (0 : Fin 1) (t - 1 / 4)) := by
  change Canon.KnotExample.curlCurve t =
    Knot.rotZ (π / 2) (Knot.mirrorMap (Knot.curlCurve (2 * π * (t - 1 / 4))))
  rw [show 2 * π * (t - 1 / 4) = 2 * π * t - π / 2 by ring]
  have h : 2 * (2 * π * t - π / 2) = 2 * (2 * π * t) - π := by ring
  ext j
  fin_cases j <;> simp [Canon.KnotExample.curlCurve, Knot.rotZ_apply, Knot.mirrorMap_apply,
    Knot.curlCurve, h, sin_sub_pi, cos_sub_pi_div_two, sin_sub_pi_div_two]

/-- The unknot over a figure eight is isotopic to the official one. -/
theorem curlKnot_isIsotopic :
    (oneCrossingUnknot false).toPeriodOne.IsIsotopic Canon.KnotExample.curlKnot := by
  refine (Knot.Link.isIsotopic_toPeriodOne (Knot.Link.isotopic_rotZ _ (π / 2))).trans
    ⟨Equiv.refl (Fin 1), .refl, fun _ => .shift (1 / 4), fun (i : Fin 1) t => ?_⟩
  obtain rfl := Subsingleton.elim 0 i
  refine Eq.trans ?_ (curve_curlKnot (t + 1 / 4)).symm
  rw [add_sub_cancel_right]
  rfl

/-- **The Hopf link** of an ellipse and a circle is isotopic to the official Hopf link with its
second circle reversed: a linear map of determinant one carries the one onto the other. -/
theorem hopfLink_isIsotopic :
    (Knot.hopfLink.reorient ![false, true]).toPeriodOne.IsIsotopic Canon.KnotExample.hopfLink := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, -1; 0, 1, 0]
  let f := (A.toLpLin 2 2).toContinuousLinearMap
  have hf : f.det = 1 := by
    change LinearMap.det (A.toLpLin 2 2) = 1
    rw [Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, Matrix.det_fin_three]
    simp [A]
  have hpos : 0 < f.det := hf ▸ one_pos
  refine (Knot.Link.isIsotopic_toPeriodOne (Knot.Link.isotopic_mapEquiv_of_det_pos _
    (f.toContinuousLinearEquivOfDetNeZero hpos.ne') hpos).symm).trans
    (Canon.Link.isIsotopic_of_curve_eq (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2)) fun i =>
      funext fun t => ?_)
  change A.toLpLin 2 2 (Knot.hopfCurve i (Knot.Link.flip (![false, true] i) (2 * π * t))) =
    Canon.KnotExample.hopfLink.curve i t
  ext j
  fin_cases i <;> fin_cases j <;> simp [A, Knot.hopfCurve, Knot.Link.flip,
    Canon.KnotExample.hopfLink, Canon.KnotExample.circlesLink, Canon.KnotExample.overCircle,
    Matrix.vecHead, Matrix.vecTail]

/-- As unoriented links the two Hopf links are isotopic. -/
theorem hopfLink_isIsotopicUnoriented :
    Knot.hopfLink.toPeriodOne.IsIsotopicUnoriented Canon.KnotExample.hopfLink :=
  ⟨![false, true], Knot.Link.toPeriodOne_reorient _ _ ▸ hopfLink_isIsotopic⟩

end Published3.Links.ExampleCurves
