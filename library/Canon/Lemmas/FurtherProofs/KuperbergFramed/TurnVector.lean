/-
The tangent vectors of a surface seen from the combing of a framing.
-/
import Canon.Kuperberg.FramedDiagram

/-!
# Tangent vectors seen from the combing

The projection of the first vector of a framing to a surface is a field of directions with zeros,
the combing. The rotation of a curve on the surface is the angle of its velocity relative to the
combing. This is the angle of a complex number which depends linearly on the velocity.

## Main definitions

* `turnVector F h p v`: the tangent vector `v` of the surface `h = 0` as a complex number.

## Main results

* `isAngle_turnVector_velocity`: the angle in the definition of the rotation along a circle.
* `im_conj_turnVector_mul`: the orientation of two vectors.
-/

open Set Kuperberg
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.KuperbergFramed

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M]

/-- The tangent vector `v` of the surface `h = 0` at the point `p`, seen from the combing: the angle
of this complex number is the angle from the projection of the first vector of the frame to `v`. -/
noncomputable def turnVector (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p)
    (h : M → ℝ) (p : M) (v : TangentSpace I p) : ℂ :=
  ⟨(F p).symm v 0 * Real.sqrt (∑ i, frameGradient F h p i ^ 2),
    (F p).symm v 1 * frameGradient F h p 2 - (F p).symm v 2 * frameGradient F h p 1⟩

variable {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {h : M → ℝ} {p : M}

/-- It is additive. -/
theorem turnVector_add (v w : TangentSpace I p) :
    turnVector F h p (v + w) = turnVector F h p v + turnVector F h p w := by
  refine Complex.ext ?_ ?_
  · simp only [turnVector, map_add, PiLp.add_apply, Complex.add_re]
    ring
  · simp only [turnVector, map_add, PiLp.add_apply, Complex.add_im]
    ring

/-- It is homogeneous. -/
theorem turnVector_smul (r : ℝ) (v : TangentSpace I p) :
    turnVector F h p (r • v) = r * turnVector F h p v := by
  refine Complex.ext ?_ ?_
  · simp only [turnVector, map_smul, PiLp.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]
    ring
  · simp only [turnVector, map_smul, PiLp.smul_apply, smul_eq_mul, Complex.im_ofReal_mul]
    ring

/-- The angle in the definition of the rotation along a circle. -/
theorem isAngle_turnVector_velocity {c : Circle → M} {τ a : ℝ} :
    IsAngle (turnVector F h (c (Circle.exp τ))
        (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c (Circle.exp s)) τ (1 : ℝ))).re
      (turnVector F h (c (Circle.exp τ))
        (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c (Circle.exp s)) τ (1 : ℝ))).im a ↔
    IsAngle
      (frameVelocity F c τ 0 * Real.sqrt (∑ i, frameGradient F h (c (Circle.exp τ)) i ^ 2))
      (frameVelocity F c τ 1 * frameGradient F h (c (Circle.exp τ)) 2 -
        frameVelocity F c τ 2 * frameGradient F h (c (Circle.exp τ)) 1) a :=
  Iff.rfl

/-- **The orientation of two tangent vectors** of the surface: it is the one of their complex
numbers, off the zeros of the combing. -/
theorem im_conj_turnVector_mul {v w : TangentSpace I p} {V W N : Fin 3 → ℝ}
    (hV : ∀ i, (F p).symm v i = V i) (hW : ∀ i, (F p).symm w i = W i)
    (hN : ∀ i, frameGradient F h p i = N i) (hv : ∑ i, V i * N i = 0) (hw : ∑ i, W i * N i = 0) :
    (conj (turnVector F h p v) * turnVector F h p w).im * Real.sqrt (∑ i, N i ^ 2) =
      (N 1 ^ 2 + N 2 ^ 2) * (N 0 * (V 1 * W 2 - V 2 * W 1) - N 1 * (V 0 * W 2 - V 2 * W 0) +
        N 2 * (V 0 * W 1 - V 1 * W 0)) := by
  have hs : Real.sqrt (∑ i, N i ^ 2) * Real.sqrt (∑ i, N i ^ 2) = N 0 ^ 2 + N 1 ^ 2 + N 2 ^ 2 := by
    rw [Real.mul_self_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), Fin.sum_univ_three]
  rw [Fin.sum_univ_three] at hv hw
  simp only [turnVector, Complex.mul_im, Complex.conj_re, Complex.conj_im, hV, hW, hN]
  linear_combination (V 0 * (W 1 * N 2 - W 2 * N 1) - (V 1 * N 2 - V 2 * N 1) * W 0) * hs +
    N 0 * (W 1 * N 2 - W 2 * N 1) * hv + N 0 * (N 1 * V 2 - N 2 * V 1) * hw

end FurtherProofs.KuperbergFramed
