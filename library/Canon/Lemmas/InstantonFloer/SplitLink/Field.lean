/-
A vector field without zeros that is tangent to the split link.
-/
import Canon.Lemmas.InstantonFloer.Gauge
import Canon.Lemmas.InstantonFloer.TangentField
import Canon.Lemmas.InstantonFloer.SplitLink.Chart

/-!
# A field of the split link

The field `(- f x₃, - x₂, x₁, f x₀)` with `f = 16/25 - x₁² - x₂²` has no zeros on the sphere and
is the velocity on the circles `x₀ = ± 3/5`, `x₃ = 0`, up to a constant.
-/

open scoped Manifold Quaternion ContDiff
open Metric

noncomputable section

namespace SingularInstanton

/-- The value of the field. -/
def splitVector (x : ℍ[ℝ]) : ℍ[ℝ] :=
  (-((16 / 25 - x.imI ^ 2 - x.imJ ^ 2) * x.imK)) • (1 : ℍ[ℝ]) + (-x.imJ) • imUnit 0 +
    x.imI • imUnit 1 + ((16 / 25 - x.imI ^ 2 - x.imJ ^ 2) * x.re) • imUnit 2

/-- The components of the field in the left-invariant frame. -/
def splitFieldFn (a : Fin 3) (x : ℍ[ℝ]) : ℝ :=
  ![(star x * splitVector x).imI, (star x * splitVector x).imJ, (star x * splitVector x).imK] a

/-- The components give back the field on the sphere. -/
theorem sum_splitFieldFn {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    ∑ a, splitFieldFn a x • (x * imUnit a) = splitVector x := by
  have hre : (star x * splitVector x).re = 0 := by
    simp [splitVector, Quaternion.re_mul, imUnit_coords, re_imUnit]
    ring
  have h := eq_smul_imUnit_of_re_eq_zero hre
  calc ∑ a, splitFieldFn a x • (x * imUnit a) = x * (star x * splitVector x) := by
        conv_rhs => rw [h]
        simp [Fin.sum_univ_three, splitFieldFn, mul_add]
    _ = splitVector x := by rw [← mul_assoc, mul_star_of_norm_eq_one hx, one_mul]

/-- An example: a tangent field of the split link. -/
def splitField : TangentField splitArcLink.link :=
  TangentField.ofComponents splitFieldFn
    (fun a => by
      obtain ⟨h0, h1, h2, h3⟩ := contDiff_coords
      refine SmoothOn.of_contDiff ?_ subset_rfl
      unfold splitFieldFn
      fin_cases a <;>
        simp [splitVector, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
          imUnit_coords, re_imUnit] <;>
        fun_prop)
    (fun x hx => by
      by_contra h
      simp only [not_exists, not_not] at h
      have hV : splitVector x = 0 := by
        rw [← sum_splitFieldFn hx]
        simp [h]
      have e0 := congrArg (fun q : ℍ[ℝ] => q.re) hV
      have e1 := congrArg (fun q : ℍ[ℝ] => q.imI) hV
      have e2 := congrArg (fun q : ℍ[ℝ] => q.imJ) hV
      have e3 := congrArg (fun q : ℍ[ℝ] => q.imK) hV
      simp [splitVector, imUnit_coords, re_imUnit] at e0 e1 e2 e3
      rw [e1, e2] at e0 e3
      norm_num at e0 e3
      have hn : x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 = 1 := by
        rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hx, mul_one]
      rw [e0, e1, e2, e3] at hn
      norm_num at hn)
    (fun i t => ⟨1, by
      rw [sum_splitFieldFn ((norm_toQuaternion _).trans
        (mem_sphere_zero_iff_norm.1 (splitArcLink.link i t).2)), one_smul,
        show deriv (fun u => (splitArcLink.link i u : EuclideanSpace ℝ (Fin 4))) t = _ from
          (hasDerivAt_splitCircle i t).deriv]
      have c0 : (toQuaternion (splitArcLink.link i t)).re = splitHeight i := rfl
      have c1 : (toQuaternion (splitArcLink.link i t)).imI = 4 / 5 * Real.cos t := rfl
      have c2 : (toQuaternion (splitArcLink.link i t)).imJ = 4 / 5 * Real.sin t := rfl
      have c3 : (toQuaternion (splitArcLink.link i t)).imK = 0 := rfl
      have hf : (16 / 25 - (4 / 5 * Real.cos t) ^ 2 - (4 / 5 * Real.sin t) ^ 2 : ℝ) = 0 := by
        linear_combination (-16 / 25 : ℝ) * Real.sin_sq_add_cos_sq t
      simp only [splitVector, c0, c1, c2, c3, hf]
      ext <;> simp [toQuaternion, imUnit_coords, re_imUnit]⟩)

end SingularInstanton
