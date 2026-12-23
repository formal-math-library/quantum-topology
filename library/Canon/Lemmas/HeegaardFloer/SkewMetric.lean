/-
A smooth Riemannian metric on the plane for which multiplication by `i` is not an isometry.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Tactic

/-!
# A Riemannian metric on the plane that is not Hermitian

A Kähler form on a Riemann surface is given by a Hermitian metric: a Riemannian metric for which
multiplication by `i` on the tangent spaces is an isometry.  Not every Riemannian metric is of
this kind.  On the plane, the constant metric `u.re * v.re + 2 * u.im * v.im`, which stretches
the imaginary direction, is smooth and positive definite, but multiplication by `i` sends the
vector `1`, of square length `1`, to the vector `i`, of square length `2`.

## Main definitions and results

* `HeegaardFloer.SkewMetric.skewMetric`: the metric, as a smooth Riemannian metric on the tangent
  bundle of the plane.
* `HeegaardFloer.SkewMetric.skewMetric_inner`: its formula.
* `HeegaardFloer.SkewMetric.not_skewMetric_mul_I`: multiplication by `i` is not an isometry for
  it.
-/

namespace HeegaardFloer
namespace SkewMetric

open scoped Manifold ContDiff

open Bundle

/-- The symmetric bilinear form `u.re * v.re + 2 * u.im * v.im` on the plane. -/
noncomputable def skewForm : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  Complex.reCLM.smulRight Complex.reCLM + (2 : ℝ) • Complex.imCLM.smulRight Complex.imCLM

/-- The formula of the bilinear form. -/
theorem skewForm_apply (u v : ℂ) : skewForm u v = u.re * v.re + 2 * (u.im * v.im) := by
  simp [skewForm]

set_option backward.isDefEq.respectTransparency false in
/-- The constant metric `u.re * v.re + 2 * u.im * v.im` on every tangent space of the plane: a
smooth Riemannian metric that stretches the imaginary direction. -/
noncomputable def skewMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : ℂ => TangentSpace 𝓘(ℝ, ℂ) x where
  inner _ := skewForm
  symm _ v w := by
    change skewForm v w = skewForm w v
    rw [skewForm_apply, skewForm_apply]
    ring
  pos _ v hv := by
    change 0 < skewForm v v
    rw [skewForm_apply]
    have h : v.re ≠ 0 ∨ v.im ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (Complex.ext h.1 h.2)
    rcases h with h | h
    · have := mul_self_pos.2 h
      nlinarith [mul_self_nonneg v.im]
    · have := mul_self_pos.2 h
      nlinarith [mul_self_nonneg v.re]
  isVonNBounded _ := by
    change Bornology.IsVonNBounded ℝ {v : ℂ | skewForm v v < 1}
    refine (NormedSpace.isVonNBounded_ball ℝ ℂ 1).subset fun v hv => ?_
    rw [Set.mem_ofPred_eq, skewForm_apply] at hv
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖v‖ ^ 2 < 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith [mul_self_nonneg v.im]
    by_contra h2
    push Not at h2
    nlinarith [norm_nonneg v]
  contMDiff := by
    intro x
    rw [contMDiffAt_section]
    convert! contMDiffAt_const (c := skewForm)
    ext v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, TangentSpace]

/-- The formula of the metric. -/
theorem skewMetric_inner (x u v : ℂ) :
    skewMetric.inner x u v = u.re * v.re + 2 * (u.im * v.im) :=
  skewForm_apply u v

/-- Multiplication by `i` is not an isometry of the metric: it sends the vector `1`, of square
length `1`, to the vector `i`, of square length `2`. -/
theorem not_skewMetric_mul_I :
    ¬ ∀ (p : ℂ) (v w : ℂ),
      skewMetric.inner p (Complex.I * v) (Complex.I * w) = skewMetric.inner p v w := by
  intro h
  have h1 := h 0 1 1
  rw [skewMetric_inner, skewMetric_inner] at h1
  norm_num at h1

end SkewMetric
end HeegaardFloer
