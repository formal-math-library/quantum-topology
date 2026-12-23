/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Algebra.QuadraticForm.GaussSum
import Canon.Lemmas.MetricGroup.Examples
import Canon.Published.MetricGroup.SmallGroups

/-!
# The hyperbolic plane and the semion, by tables of values

The functions of `MetricGroupExamples` are given by the tables of their values in the complex units
or in the units of the Gaussian integers. They are the quadratic forms of the metric groups
`Published.MetricGroup.hyperbolicPlane` for `n = 2` and `Published.MetricGroup.semion`, and of the
orthogonal sum of the two.

## Main results

* `Published.Links.SmallMetricGroups.hypFun_eq`, `Published.Links.SmallMetricGroups.hypG_eq`: the
  hyperbolic plane.
* `Published.Links.SmallMetricGroups.semFun_eq`, `Published.Links.SmallMetricGroups.semG_eq`: the
  semion.
* `Published.Links.SmallMetricGroups.hypSemFun_eq`: their orthogonal sum.
-/

namespace Published.Links.SmallMetricGroups

open MetricGroupExamples

/-- In a domain with `2 ≠ 0` the unit `-1` is a primitive second root of unity. -/
theorem isPrimitiveRoot_neg_one {R : Type*} [CommRing R] [IsDomain R] [NeZero (2 : R)] :
    IsPrimitiveRoot (-1 : Rˣ) 2 :=
  IsPrimitiveRoot.iff_orderOf.2 <| orderOf_eq_prime neg_one_sq fun h => NeZero.ne (2 : R) <| by
    rw [← one_add_one_eq_two, ← neg_eq_iff_add_eq_zero]
    exact congrArg Units.val h

/-- The square of the Gaussian unit `i` is `-1`. -/
theorem iG_sq : iG ^ 2 = -1 := by decide

/-- The square of the imaginary unit among the complex units is `-1`. -/
theorem mk0_I_sq : Units.mk0 Complex.I Complex.I_ne_zero ^ 2 = -1 :=
  Units.ext (by simp)

/-- The function `MetricGroupExamples.hypG` is the quadratic form of the hyperbolic plane
`Published.MetricGroup.hyperbolicPlane` on `(ℤ/2)²` with values in the Gaussian units. -/
theorem hypG_eq : QuadraticMap.ofMul hypG hypG_neg hypG_bimul =
    (MetricGroup.hyperbolicPlane 2 (isPrimitiveRoot_neg_one (R := GaussianInt))).form :=
  QuadraticMap.ext fun x => congrArg Additive.ofMul (by revert x; decide)

/-- The function `MetricGroupExamples.hypFun` is the quadratic form of the hyperbolic plane
`Published.MetricGroup.hyperbolicPlane` on `(ℤ/2)²` with values in the complex units. -/
theorem hypFun_eq : QuadraticMap.ofMul hypFun hypFun_neg hypFun_bimul =
    (MetricGroup.hyperbolicPlane 2 (isPrimitiveRoot_neg_one (R := ℂ))).form :=
  QuadraticMap.ext fun x => congrArg Additive.ofMul <| by
    have h : hypG x = (-1) ^ (x.1 * x.2).val := by revert x; decide
    rw [hypFun, h, map_pow, gaussUnit_neg_one]
    rfl

/-- The function `MetricGroupExamples.semG` is the quadratic form of the semion
`Published.MetricGroup.semion` with values in the Gaussian units. -/
theorem semG_eq : QuadraticMap.ofMul semG semG_neg semG_bimul = (MetricGroup.semion iG_sq).form :=
  QuadraticMap.ext fun x => congrArg Additive.ofMul (by revert x; decide)

/-- The function `MetricGroupExamples.semFun` is the quadratic form of the semion
`Published.MetricGroup.semion` with values in the complex units. -/
theorem semFun_eq : QuadraticMap.ofMul semFun semFun_neg semFun_bimul =
    (MetricGroup.semion mk0_I_sq).form :=
  QuadraticMap.ext fun x => congrArg Additive.ofMul <| by
    have h : semG x = iG ^ x.val ^ 2 := by revert x; decide
    rw [semFun, h, map_pow, show gaussUnit iG = Units.mk0 _ Complex.I_ne_zero from
      Units.ext gaussUnit_iG]

/-- The function `MetricGroupExamples.hypSemFun` is the quadratic form of the orthogonal sum of the
hyperbolic plane `Published.MetricGroup.hyperbolicPlane` on `(ℤ/2)²` and the semion
`Published.MetricGroup.semion`, with values in the complex units. -/
theorem hypSemFun_eq : QuadraticMap.ofMul hypSemFun hypSemFun_neg hypSemFun_bimul =
    ((MetricGroup.hyperbolicPlane 2 (isPrimitiveRoot_neg_one (R := ℂ))).prod
      (MetricGroup.semion mk0_I_sq)).form :=
  QuadraticMap.ext fun x => (congrArg Additive.ofMul (map_mul gaussUnit _ _)).trans <|
    congrArg₂ (· + ·) (QuadraticMap.congr_fun hypFun_eq x.1) (QuadraticMap.congr_fun semFun_eq x.2)

end Published.Links.SmallMetricGroups
