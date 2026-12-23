/-
Paths of pairs over the 3-sphere and their classes up to equality almost everywhere.
-/
import Canon.InstantonFloer.Orientation.SobolevSections
import Canon.Lemmas.InstantonFloer.SphereIntegral

/-!
# Classes of measurable sections

The class of a measurable path of pairs has the values of the path almost everywhere, and passing to
the class is linear on measurable paths.

## Main results

* `SingularInstanton.toClass_ofClass`: a class is that of its representative.
* `SingularInstanton.coeFn_toClass`: the values of the class of a measurable path.
* `SingularInstanton.toClass_add_smul`: passing to the class is linear.
-/

open scoped Quaternion RealInnerProductSpace
open MeasureTheory

noncomputable section

namespace SingularInstanton

/-- The representative of a class has its values. -/
@[simp]
theorem valueAt_ofClass (u : SectionClass) (p : ℝ × EuclideanSpace ℝ (Fin 4)) :
    valueAt (ofClass u) p = u p := by
  simp only [valueAt, ofClass, toQuaternion_eq_symm, LinearIsometryEquiv.apply_symm_apply]

/-- The values of a sum. -/
theorem valueAt_add (u w : PairPath) : valueAt (u + w) = valueAt u + valueAt w := rfl

/-- The values of a multiple. -/
theorem valueAt_smul (c : ℝ) (u : PairPath) : valueAt (c • u) = c • valueAt u := rfl

/-- The values of the zero path. -/
theorem valueAt_zero : valueAt 0 = 0 := rfl

/-- The class of a measurable path has the values of the path. -/
theorem coeFn_toClass {u : PairPath} (h : AEStronglyMeasurable (valueAt u) cylinderMeasure) :
    toClass u =ᵐ[cylinderMeasure] valueAt u := by
  rw [toClass, dif_pos h]
  exact AEEqFun.coeFn_mk _ h

/-- The representative of the class of a measurable path has the values of the path. -/
theorem valueAt_ofClass_toClass {u : PairPath}
    (h : AEStronglyMeasurable (valueAt u) cylinderMeasure) :
    valueAt (ofClass (toClass u)) =ᵐ[cylinderMeasure] valueAt u :=
  (coeFn_toClass h).mono fun p hp => (valueAt_ofClass _ p).trans hp

/-- Paths that are equal almost everywhere have one class. -/
theorem toClass_congr {u w : PairPath} (h : valueAt u =ᵐ[cylinderMeasure] valueAt w) :
    toClass u = toClass w := by
  by_cases hu : AEStronglyMeasurable (valueAt u) cylinderMeasure
  · exact AEEqFun.ext ((coeFn_toClass hu).trans (h.trans (coeFn_toClass (hu.congr h)).symm))
  · rw [toClass, toClass, dif_neg hu, dif_neg fun hw => hu (hw.congr h.symm)]

/-- A class is the class of its representative. -/
@[simp]
theorem toClass_ofClass (u : SectionClass) : toClass (ofClass u) = u := by
  have h : valueAt (ofClass u) = u := funext (valueAt_ofClass u)
  have hm : AEStronglyMeasurable (valueAt (ofClass u)) cylinderMeasure := by
    rw [h]
    exact u.aestronglyMeasurable
  exact AEEqFun.ext ((coeFn_toClass hm).trans (by rw [h]))

/-- The zero path has the class zero. -/
@[simp]
theorem toClass_zero : toClass 0 = 0 := by
  refine AEEqFun.ext ((coeFn_toClass ?_).trans ?_)
  · exact aestronglyMeasurable_zero
  · exact AEEqFun.coeFn_zero.symm

/-- Passing to the class is linear on measurable paths. -/
theorem toClass_add_smul {u w : PairPath} (hu : AEStronglyMeasurable (valueAt u) cylinderMeasure)
    (hw : AEStronglyMeasurable (valueAt w) cylinderMeasure) (c : ℝ) :
    toClass (u + c • w) = toClass u + c • toClass w := by
  have h : AEStronglyMeasurable (valueAt (u + c • w)) cylinderMeasure := hu.add (hw.const_smul c)
  refine AEEqFun.ext ((coeFn_toClass h).trans ?_)
  filter_upwards [AEEqFun.coeFn_add (toClass u) (c • toClass w), AEEqFun.coeFn_smul c (toClass w),
    coeFn_toClass hu, coeFn_toClass hw] with p h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4]
  rfl

/-- Passing to the class respects sums of measurable paths. -/
theorem toClass_add {u w : PairPath} (hu : AEStronglyMeasurable (valueAt u) cylinderMeasure)
    (hw : AEStronglyMeasurable (valueAt w) cylinderMeasure) :
    toClass (u + w) = toClass u + toClass w := by
  have h := toClass_add_smul hu hw 1
  rwa [one_smul ℝ w, one_smul ℝ (toClass w)] at h

/-- Passing to the class respects multiples of measurable paths. -/
theorem toClass_smul {u : PairPath} (hu : AEStronglyMeasurable (valueAt u) cylinderMeasure)
    (c : ℝ) : toClass (c • u) = c • toClass u := by
  have h := toClass_add_smul (u := 0) aestronglyMeasurable_zero hu c
  rwa [zero_add, toClass_zero, zero_add] at h

/-- The integral against a section depends only on the values almost everywhere. -/
theorem integralAgainst_congr (η : PairPath) {u w : PairPath}
    (h : valueAt u =ᵐ[cylinderMeasure] valueAt w) : integralAgainst η u = integralAgainst η w :=
  integral_congr_ae (h.mono fun p hp => by simp only [hp])

end SingularInstanton
