/-
A shear of the 3-torus that is continuously differentiable and not smooth.
-/
import Canon.Lemmas.Manifold.RoughTurn

/-!
# A `C¹` shear of the 3-torus

The bijection `((a, b), z) ↦ ((g z * a, b), z)` of `(S¹ × S¹) × S¹`, where
`g z = exp (i y |y|)` for the imaginary part `y` of `z`, is a diffeomorphism of class `C¹` that
maps each circle of the last factor to a graph over it, and it is not smooth.

* `Knot.roughShear`: the shear, as a `C¹` diffeomorphism.
* `Knot.not_contMDiff_roughShear`: it is not smooth.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The rotation `exp (i y |y|)`, `y` being the imaginary part of `z`, by which the shear turns the
first circle over the point `z` of the last one. -/
def shearAngle (z : Circle) : Circle :=
  Circle.exp ((z : ℂ).im * |(z : ℂ).im|)

/-- Over the point `exp (i t)` the angle of the shear is `Knot.roughHeight t`. -/
theorem shearAngle_exp (t : ℝ) : shearAngle (Circle.exp t) = Circle.exp (roughHeight t) := by
  rw [shearAngle, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, roughHeight]

/-- The angle of the shear is continuously differentiable. -/
theorem contMDiff_one_shearAngle : ContMDiff (𝓡 1) (𝓡 1) 1 shearAngle := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have h : ContDiff ℝ 1 fun y : ℝ => y * |y| := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun y => (hasDerivAt_mul_abs y).differentiableAt, ?_⟩
    rw [show deriv (fun y : ℝ => y * |y|) = fun y => 2 * |y| from
      funext fun y => (hasDerivAt_mul_abs y).deriv]
    fun_prop
  exact contMDiff_circleExp.comp ((h.comp Complex.imCLM.contDiff).contMDiff.comp
    (contMDiff_coe_sphere (E := ℂ) (n := 1)))

/-- The shear `((a, b), z) ↦ ((g z * a, b), z)` of the 3-torus, a diffeomorphism of class `C¹`. -/
def roughShear : Diffeomorph (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) (((𝓡 1).prod (𝓡 1)).prod (𝓡 1))
    ((Circle × Circle) × Circle) ((Circle × Circle) × Circle) 1 where
  toFun p := ((shearAngle p.2 * p.1.1, p.1.2), p.2)
  invFun p := (((shearAngle p.2)⁻¹ * p.1.1, p.1.2), p.2)
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := (((contMDiff_one_shearAngle.comp contMDiff_snd).mul
    (contMDiff_fst.comp contMDiff_fst)).prodMk (contMDiff_snd.comp contMDiff_fst)).prodMk
    contMDiff_snd
  contMDiff_invFun := ((((contMDiff_one_shearAngle.comp contMDiff_snd).inv).mul
    (contMDiff_fst.comp contMDiff_fst)).prodMk (contMDiff_snd.comp contMDiff_fst)).prodMk
    contMDiff_snd

/-- The shear is not smooth. -/
theorem not_contMDiff_roughShear :
    ¬ ContMDiff (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) ∞ roughShear := by
  intro h
  have hz : ContMDiff 𝓘(ℝ, ℝ) (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) ∞
      fun t : ℝ => (((1 : Circle), (1 : Circle)), Circle.exp t) :=
    (contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_circleExp
  have hg : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun t => Circle.exp (roughHeight t) :=
    (contMDiff_fst.comp (contMDiff_fst.comp (h.comp hz))).congr fun t => by
      change Circle.exp (roughHeight t) = shearAngle (Circle.exp t) * 1
      rw [shearAngle_exp, mul_one]
  exact Manifold.not_contMDiff_roughTurn ((hg.comp contMDiff_fst).mul contMDiff_snd)

end Knot
