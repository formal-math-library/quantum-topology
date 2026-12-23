/-
Integrals over the upper half-plane for the area of the complex plane.
-/
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The plane area of the upper half-plane

The hyperbolic area of the upper half-plane is `dx dy / y²`.  So an integral for the area `dx dy` of
the complex plane is the hyperbolic integral of `y²` times the function.

## Main result

* `UpperHalfPlane.setIntegral_comap_coe`: the formula.
-/

open MeasureTheory
open scoped NNReal

namespace UpperHalfPlane

/-- **Integrals for the area of the complex plane** in terms of the hyperbolic area. -/
theorem setIntegral_comap_coe (D : Set ℍ) (f : ℍ → ℂ) :
    ∫ z in D, f z ∂((volume : Measure ℂ).comap UpperHalfPlane.coe) =
      ∫ z in D, f z * z.im ^ 2 := by
  have him : Measurable fun z : ℍ => NNReal.mk z.im z.im_pos.le :=
    continuous_im.measurable.subtype_mk
  have hm : Measurable fun z : ℍ => (1 / NNReal.mk z.im z.im_pos.le) ^ 2 :=
    (him.const_div 1).pow_const 2
  rw [volume_def, restrict_withDensity', integral_withDensity_eq_integral_smul hm]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have hz : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 z.im_ne_zero
  simp only [NNReal.smul_def, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_mk,
    Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one]
  field_simp

end UpperHalfPlane
