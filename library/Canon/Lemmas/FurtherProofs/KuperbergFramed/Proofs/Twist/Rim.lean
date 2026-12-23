/-
Surface charts in a twist chart.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Twist.Chart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Surface charts in a twist chart

In a twist chart the surface is a cylinder. Half of the cylinder is straightened by cylindrical
coordinates.

## Main definitions

* `FurtherProofs.KuperbergFramed.cylinderCoord`: the coordinates.

## Main results

* `FurtherProofs.KuperbergFramed.IsTwistChart.isSurfaceChart`: the chart of the surface.
-/

open Set Filter Module Kuperberg Manifold Manifold3.KKT
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- Cylindrical coordinates of three-space around the half plane with the angle `τ`. -/
def cylinderCoord (τ : ℝ) (u : VecThree) : VecThree :=
  !₂[Real.exp (u 2) * Real.cos (τ + Real.arctan (u 0)),
    Real.exp (u 2) * Real.sin (τ + Real.arctan (u 0)), u 1]

variable {τ : ℝ} {u v : VecThree}

/-- The distance from the axis. -/
theorem norm_planeCoord_cylinderCoord (τ : ℝ) (u : VecThree) :
    ‖planeCoord (cylinderCoord τ u)‖ = Real.exp (u 2) := by
  have h1 : planeCoord (cylinderCoord τ u) =
      (Real.exp (u 2) : ℝ) * Complex.exp ((τ + Real.arctan (u 0) : ℝ) * Complex.I) := by
    apply Complex.ext
    · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      rfl
    · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      rfl
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    Real.abs_exp]

/-- The coordinates are injective. -/
theorem injective_cylinderCoord (τ : ℝ) : Function.Injective (cylinderCoord τ) := fun u v h => by
  have h2 : u 2 = v 2 := by
    rw [← Real.exp_eq_exp, ← norm_planeCoord_cylinderCoord τ, h, norm_planeCoord_cylinderCoord]
  have h1 : u 1 = v 1 := congrArg (· 2) h
  have hc : Real.cos (τ + Real.arctan (u 0)) = Real.cos (τ + Real.arctan (v 0)) := by
    have h3 : Real.exp (u 2) * Real.cos (τ + Real.arctan (u 0)) =
      Real.exp (v 2) * Real.cos (τ + Real.arctan (v 0)) := congrArg (· 0) h
    rw [h2] at h3
    exact mul_left_cancel₀ (Real.exp_pos _).ne' h3
  have hs : Real.sin (τ + Real.arctan (u 0)) = Real.sin (τ + Real.arctan (v 0)) := by
    have h3 : Real.exp (u 2) * Real.sin (τ + Real.arctan (u 0)) =
      Real.exp (v 2) * Real.sin (τ + Real.arctan (v 0)) := congrArg (· 1) h
    rw [h2] at h3
    exact mul_left_cancel₀ (Real.exp_pos _).ne' h3
  have h0 : Real.sin (Real.arctan (u 0) - Real.arctan (v 0)) = 0 := by
    have h3 := Real.sin_sub (τ + Real.arctan (u 0)) (τ + Real.arctan (v 0))
    rw [hc, hs, add_sub_add_left_eq_sub] at h3
    rw [h3]
    ring
  have h4 : Real.arctan (u 0) - Real.arctan (v 0) = 0 := by
    have e1 := Real.neg_pi_div_two_lt_arctan (u 0)
    have e2 := Real.arctan_lt_pi_div_two (u 0)
    have e3 := Real.neg_pi_div_two_lt_arctan (v 0)
    have e4 := Real.arctan_lt_pi_div_two (v 0)
    exact (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 h0
  have h5 : u 0 = v 0 := Real.arctan_injective (sub_eq_zero.1 h4)
  ext i
  fin_cases i
  exacts [h5, h1, h2]

/-- The coordinates are smooth. -/
theorem contDiff_cylinderCoord (τ : ℝ) : ContDiff ℝ ∞ (cylinderCoord τ) := by
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun x : VecThree => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have h0 : ContDiff ℝ ∞ fun x : VecThree => τ + Real.arctan (x 0) :=
    contDiff_const.add (Real.contDiff_arctan.comp (h 0))
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [(h 2).exp.mul h0.cos, (h 2).exp.mul h0.sin, h 1]

/-- The derivative of the coordinates. -/
def cylinderSlope (τ : ℝ) (u : VecThree) : VecThree →L[ℝ] VecThree :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v =>
        !₂[Real.exp (u 2) * (v 2 * Real.cos (τ + Real.arctan (u 0)) -
            v 0 / (1 + u 0 ^ 2) * Real.sin (τ + Real.arctan (u 0))),
          Real.exp (u 2) * (v 2 * Real.sin (τ + Real.arctan (u 0)) +
            v 0 / (1 + u 0 ^ 2) * Real.cos (τ + Real.arctan (u 0))), v 1]
      map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp <;> ring }

/-- Its value. -/
theorem cylinderSlope_apply (τ : ℝ) (u v : VecThree) : cylinderSlope τ u v =
    !₂[Real.exp (u 2) * (v 2 * Real.cos (τ + Real.arctan (u 0)) -
        v 0 / (1 + u 0 ^ 2) * Real.sin (τ + Real.arctan (u 0))),
      Real.exp (u 2) * (v 2 * Real.sin (τ + Real.arctan (u 0)) +
        v 0 / (1 + u 0 ^ 2) * Real.cos (τ + Real.arctan (u 0))), v 1] := rfl

/-- It is the derivative. -/
theorem hasFDerivAt_cylinderCoord (τ : ℝ) (u : VecThree) :
    HasFDerivAt (cylinderCoord τ) (cylinderSlope τ u) u := by
  have hp : ∀ i : Fin 3, HasFDerivAt (fun y : VecThree => y i)
      (EuclideanSpace.proj (𝕜 := ℝ) i : VecThree →L[ℝ] ℝ) u := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have he := (hp 2).exp
  have ha := (hp 0).arctan.const_add τ
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · refine (he.mul ha.cos).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [cylinderSlope_apply]
    ring
  · refine (he.mul ha.sin).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [cylinderSlope_apply]
    ring
  · exact hp 1

/-- The coordinates preserve the orientation. -/
theorem det_cylinderSlope_pos (τ : ℝ) (u : VecThree) : 0 < (cylinderSlope τ u).det := by
  have h1 : (cylinderSlope τ u).det = Real.exp (u 2) ^ 2 / (1 + u 0 ^ 2) := by
    rw [ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    have h2 := Real.sin_sq_add_cos_sq (τ + Real.arctan (u 0))
    simp [LinearMap.toMatrix_apply, cylinderSlope_apply]
    linear_combination Real.exp (u 2) ^ 2 / (1 + u 0 ^ 2) * h2
  rw [h1]
  positivity

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {c : Circle → M}
  {E : VecThree → M}

/-- **The chart of the surface** in a twist chart. -/
theorem IsTwistChart.isSurfaceChart (hE : IsTwistChart o h c E) (τ : ℝ) :
    IsSurfaceChart o h fun u => E (cylinderCoord τ u) := by
  refine ⟨hE.contMDiff.comp (contDiff_cylinderCoord τ).contMDiff,
    hE.injective.comp (injective_cylinderCoord τ), fun u => ?_, fun u => ?_⟩
  · refine Manifold.Orientation.PreservesAt.comp (hE.preserves (cylinderCoord τ u))
      (Manifold.Orientation.euclidean_preservesAt_iff_det_pos.2 ?_)
      (hE.contMDiff.mdifferentiableAt (by simp))
      ((contDiff_cylinderCoord τ).contMDiff.mdifferentiableAt (by simp))
    have h1 := Module.Basis.det_comp (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (fderiv ℝ (cylinderCoord τ) u : VecThree →ₗ[ℝ] VecThree)
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    rw [Module.Basis.det_self, mul_one] at h1
    have h2 := det_cylinderSlope_pos τ u
    rw [← (hasFDerivAt_cylinderCoord τ u).fderiv, ContinuousLinearMap.det, ← h1] at h2
    simpa [Function.comp_def] using h2
  · rw [hE.sign, norm_planeCoord_cylinderCoord]
    rcases lt_trichotomy (u 2) 0 with h1 | h1 | h1
    · rw [sign_neg h1, sign_neg (sub_neg.2 (Real.exp_lt_one_iff.2 h1))]
    · rw [h1, Real.exp_zero, sub_self]
    · rw [sign_pos h1, sign_pos (sub_pos.2 (Real.one_lt_exp_iff.2 h1))]

end FurtherProofs.KuperbergFramed

end
