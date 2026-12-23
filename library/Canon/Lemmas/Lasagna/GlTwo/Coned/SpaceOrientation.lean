/-
The model of space-time in the ball keeps the orientation.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.SpaceModel
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# The orientation of the model of space-time

Below time `0` the model of space-time in the ball, read in the standard coordinates of
space-time, has positive Jacobian: both the mirror of space and the inversion reverse the
orientation.

## Main results

* `Lasagna.GlTwo.det_fderiv_spaceToBall_pos`: the Jacobian is positive.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Function Module Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

theorem inversion_eq_euclidean (p : E4) :
    TopManifold.inversion p = EuclideanGeometry.inversion (-p) √2 := by
  funext x
  simp only [TopManifold.inversion, EuclideanGeometry.inversion, dist_eq_norm, sub_neg_eq_add,
    vsub_eq_sub, vadd_eq_add, div_pow, Real.sq_sqrt zero_le_two]
  abel

/-- The inversion reverses the orientation. -/
theorem det_fderiv_inversion_neg {p x : E4} (hx : x ≠ -p) :
    LinearMap.det (fderiv ℝ (TopManifold.inversion p) x : E4 →ₗ[ℝ] E4) < 0 := by
  rw [inversion_eq_euclidean, (EuclideanGeometry.hasFDerivAt_inversion hx).fderiv,
    ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
  have h : LinearMap.det
      (((ℝ ∙ (x - -p))ᗮ.reflection : E4 →L[ℝ] E4) : E4 →ₗ[ℝ] E4) = -1 := by
    have := Submodule.det_reflection (𝕜 := ℝ) (ℝ ∙ (x - -p))ᗮ
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton (sub_ne_zero.2 hx), pow_one] at this
    exact this
  have h0 : 0 < dist x (-p) := dist_pos.2 hx
  rw [h]
  have : (0 : ℝ) < ((√2 / dist x (-p)) ^ 2) ^ finrank ℝ E4 := by positivity
  linarith

/-- The mirror of space with time stretched by `c`, in the standard coordinates. -/
def mirrorStretch (c : ℝ) : E4 →L[ℝ] E4 :=
  (spaceTime.symm : R3 × ℝ →L[ℝ] E4).comp
    (((Knot.mirrorMap : R3 →L[ℝ] R3).prodMap (c • ContinuousLinearMap.id ℝ ℝ)).comp
      (spaceTime : E4 →L[ℝ] R3 × ℝ))

theorem det_mirrorStretch (c : ℝ) : LinearMap.det (mirrorStretch c : E4 →ₗ[ℝ] E4) = -c := by
  set b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have e : LinearMap.toMatrix b b (mirrorStretch c : E4 →ₗ[ℝ] E4) =
      Matrix.diagonal ![1, 1, -1, c] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [b, mirrorStretch, LinearMap.toMatrix_apply, Matrix.diagonal,
        Knot.mirrorMap_apply, spaceTime]
  rw [← LinearMap.det_toMatrix b, e, Matrix.det_diagonal, Fin.prod_univ_four]
  simp

/-- **The model of space-time keeps the orientation.** -/
theorem det_fderiv_spaceToBall_pos {z : R3 × ℝ} (hz : z.2 < 0) :
    0 < LinearMap.det ((fderiv ℝ spaceToBall z).comp
      (spaceTime : E4 →L[ℝ] R3 × ℝ)).toLinearMap := by
  obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_pressTime hz
  set w : R3 × ℝ := (z.1, pressTime z.2)
  have hw : spaceTime.symm (Knot.mirrorMap w.1, w.2) ≠ -(-(Pole.pole : E4)) := by
    rw [neg_neg]
    exact spaceTime_symm_ne_pole ((pressTime_nonpos z.2).trans_lt one_pos)
  set A : E4 →L[ℝ] E4 := fderiv ℝ (TopManifold.inversion (-(Pole.pole : E4)))
    (spaceTime.symm (Knot.mirrorMap w.1, w.2))
  have hlin : HasFDerivAt (fun u : R3 × ℝ => spaceTime.symm (Knot.mirrorMap u.1, u.2))
      ((spaceTime.symm : R3 × ℝ →L[ℝ] E4).comp
        ((Knot.mirrorMap : R3 →L[ℝ] R3).prodMap (ContinuousLinearMap.id ℝ ℝ))) w :=
    ((spaceTime.symm : R3 × ℝ →L[ℝ] E4).comp
      ((Knot.mirrorMap : R3 →L[ℝ] R3).prodMap (ContinuousLinearMap.id ℝ ℝ))).hasFDerivAt
  have hl : HasFDerivAt lowerToBall (A.comp ((spaceTime.symm : R3 × ℝ →L[ℝ] E4).comp
      ((Knot.mirrorMap : R3 →L[ℝ] R3).prodMap (ContinuousLinearMap.id ℝ ℝ)))) w :=
    HasFDerivAt.comp (g := TopManifold.inversion (-(Pole.pole : E4))) w
      ((((contDiffOn_inversion _).contDiffAt (isOpen_ne.mem_nhds hw)).differentiableAt
        (by simp)).hasFDerivAt) hlin
  have e : (fderiv ℝ spaceToBall z).comp (spaceTime : E4 →L[ℝ] R3 × ℝ) =
      A.comp (mirrorStretch c) := by
    ext1 v
    simp only [ContinuousLinearMap.comp_apply, fderiv_spaceToBall, hd.deriv]
    rw [hl.fderiv]
    simp [mirrorStretch, Prod.map]
  rw [e]
  show 0 < LinearMap.det ((A : E4 →ₗ[ℝ] E4) ∘ₗ (mirrorStretch c : E4 →ₗ[ℝ] E4))
  rw [LinearMap.det_comp, det_mirrorStretch]
  exact mul_pos_of_neg_of_neg (det_fderiv_inversion_neg hw) (neg_neg_of_pos hc)

end Lasagna.GlTwo

end
