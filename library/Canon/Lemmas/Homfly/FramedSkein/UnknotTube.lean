/-
The standard unknotted solid torus in space.
-/
import Canon.Lemmas.Skein.LensSpace.Shell
import Canon.Lemmas.Skein.Kink.Chart

/-!
# The standard unknotted solid torus in space

The thickened annulus is carried onto the complement of the third axis of space by
`((z, y), h) ↦ (e ^ (-y) z, h)`: the core goes to the unit circle of the horizontal plane, run
counterclockwise, and the annulus into that plane.

## Main results

* `Homfly.contMDiff_unknotTube`, `Homfly.injective_unknotTube`, `Homfly.preserves_unknotTube`:
  the map is a smooth orientation-preserving embedding.
-/

noncomputable section

namespace Homfly

open scoped Manifold ContDiff
open Skein Skein.Lens

/-- The point `(e ^ (-y) z, h)` of space, `ℂ` being the horizontal plane. -/
def unknotTube (p : (Circle × ℝ) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.exp (-p.1.2) * (p.1.1 : ℂ).re, Real.exp (-p.1.2) * (p.1.1 : ℂ).im, p.2]

/-- The tube over the coordinates of the covering of the solid torus. -/
def unknotTubeChart (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.exp (-q 1) * Real.cos (2 * Real.pi * q 0),
    Real.exp (-q 1) * Real.sin (2 * Real.pi * q 0), q 2]

/-- The tube after the covering of the solid torus. -/
theorem unknotTube_solidCover (q : EuclideanSpace ℝ (Fin 3)) :
    unknotTube (solidCover (2 * Real.pi) q) = unknotTubeChart q := by
  simp only [unknotTube, unknotTubeChart, solidCover_apply, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The tube over the coordinates is smooth. -/
theorem contDiff_unknotTubeChart : ContDiff ℝ ∞ unknotTubeChart := by
  rw [contDiff_piLp]
  intro i
  fin_cases i <;> simp [unknotTubeChart] <;> fun_prop

/-- The tube is smooth. -/
theorem contMDiff_unknotTube :
    ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ unknotTube :=
  (hasSmoothSections_solidCover Real.two_pi_pos.ne').contMDiff_of_comp
    (contDiff_unknotTubeChart.contMDiff.congr unknotTube_solidCover)

/-- The tube is injective. -/
theorem injective_unknotTube : Function.Injective unknotTube := by
  rintro ⟨⟨z, y⟩, h⟩ ⟨⟨z', y'⟩, h'⟩ e
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
  simp [unknotTube] at e0 e1 e2
  have hc : (Real.exp (-y) : ℂ) * z = (Real.exp (-y') : ℂ) * z' :=
    Complex.ext (by rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul]; exact e0)
      (by rw [Complex.im_ofReal_mul, Complex.im_ofReal_mul]; exact e1)
  have hn := congrArg norm hc
  rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)] at hn
  have hy : y = y' := neg_injective (Real.exp_injective hn)
  subst hy e2
  have hz : (z : ℂ) = z' :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') hc
  rw [Circle.coe_injective hz]

/-- The derivative of the tube over the coordinates. -/
theorem det_fderiv_unknotTubeChart_pos (q : EuclideanSpace ℝ (Fin 3)) :
    0 < (fderiv ℝ unknotTubeChart q).det := by
  have h0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q 0)
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q 1)
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q 2)
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have he := h1.neg.exp
  have ha := h0.const_mul (2 * Real.pi)
  set D0 := Real.exp (-q 1) • (-Real.sin (2 * Real.pi * q 0) •
      ((2 * Real.pi) • (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))) +
    Real.cos (2 * Real.pi * q 0) • (Real.exp (-q 1) •
      -(EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) with hD0
  set D1 := Real.exp (-q 1) • (Real.cos (2 * Real.pi * q 0) •
      ((2 * Real.pi) • (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))) +
    Real.sin (2 * Real.pi * q 0) • (Real.exp (-q 1) •
      -(EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) with hD1
  set D2 := (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) with hD2
  have hd0 : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin 3) => Real.exp (-q 1) * Real.cos (2 * Real.pi * q 0)) D0 q :=
    he.mul ha.cos
  have hd1 : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin 3) => Real.exp (-q 1) * Real.sin (2 * Real.pi * q 0)) D1 q :=
    he.mul ha.sin
  set D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![D0, D1, D2]) with hD
  have hd : HasFDerivAt unknotTubeChart D q := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
    intro i
    rw [hasFDerivWithinAt_univ]
    fin_cases i
    · exact hd0.congr_fderiv (by ext w; simp [hD])
    · exact hd1.congr_fderiv (by ext w; simp [hD])
    · exact h2.congr_fderiv (by ext w; simp [hD, hD2])
  rw [hd.fderiv, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, hD, hD0, hD1, hD2]
  nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * q 0), Real.exp_pos (-q 1), Real.pi_pos,
    mul_pos (mul_pos (Real.exp_pos (-q 1)) (Real.exp_pos (-q 1))) Real.pi_pos]

/-- The tube preserves orientation. -/
theorem preserves_unknotTube :
    (thickenedOrientation annulusOrientation).Preserves (Manifold.Orientation.euclidean 3)
      unknotTube := by
  intro p
  obtain ⟨q, rfl⟩ := (hasSmoothSections_solidCover Real.two_pi_pos.ne').surjective p
  refine Manifold.Orientation.PreservesAt.of_comp_right (preserves_solidCover Real.two_pi_pos q)
    ?_ (contMDiff_unknotTube.mdifferentiableAt (by simp))
    ((contMDiff_solidCover _).mdifferentiableAt (by simp))
  rw [show unknotTube ∘ solidCover (2 * Real.pi) = unknotTubeChart from funext unknotTube_solidCover]
  exact Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (det_fderiv_unknotTubeChart_pos q)

end Homfly
