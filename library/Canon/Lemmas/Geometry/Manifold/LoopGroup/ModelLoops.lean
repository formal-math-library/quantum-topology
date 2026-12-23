/-
Sobolev energies of loops in the circle group and in the line.
-/
import Canon.Lemmas.Analysis.SobolevCircle.Smooth
import Canon.Lemmas.Analysis.SobolevCircle.Tuple
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Loops in the circle group and in the line

## Main results

* `SobolevCircle.energy_comp_toCircle_ne_top`: smooth functions of the winding loop have finite
  energy of every order.
* `SobolevCircle.energy_comp_toFun_ne_top`: smooth functions of a function of class `H^s` are of
  that class.
-/

noncomputable section

namespace SobolevCircle

open scoped Manifold ContDiff

/-- A smooth function of `exp (2π i x)` has finite energy of every order. -/
theorem energy_comp_toCircle_ne_top (s : ℝ) (f : Circle → ℝ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ f) :
    energy s (fun x : AddCircle (1 : ℝ) => ((f (AddCircle.toCircle x) : ℝ) : ℂ)) ≠ ⊤ := by
  refine energy_ne_top_of_contDiff s
    ⟨fun x : AddCircle (1 : ℝ) => ((f (AddCircle.toCircle x) : ℝ) : ℂ),
      Complex.continuous_ofReal.comp (hf.continuous.comp AddCircle.continuous_toCircle)⟩
    (Complex.ofRealCLM.contDiff.comp ?_)
  refine contMDiff_iff_contDiff.1 (((hf.comp contMDiff_circleExp).comp
    ((contDiff_const.mul contDiff_id).contMDiff (f := fun y : ℝ => 2 * Real.pi / 1 * y))).congr
    fun y => ?_)
  simp [AddCircle.toCircle_apply_mk]

/-- The winding loop at a half is `-1`. -/
theorem coe_toCircle_half :
    ((AddCircle.toCircle ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) : Circle) : ℂ) = -1 := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  convert Complex.exp_pi_mul_I using 2
  push_cast
  ring

/-- The winding loop at a quarter is `i`. -/
theorem coe_toCircle_quarter :
    ((AddCircle.toCircle ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) : Circle) : ℂ) = Complex.I := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  convert Complex.exp_pi_div_two_mul_I using 2
  push_cast
  ring

/-- A smooth function of a real function of class `H^s` is of that class. -/
theorem energy_comp_toFun_ne_top {s : ℝ} (hs : 1 / 2 < s) (a : Space s) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) :
    energy s (fun x : AddCircle (1 : ℝ) => ((f (Space.toFun hs a x) : ℝ) : ℂ)) ≠ ⊤ := by
  let g : (Fin 1 → ℝ) → Fin 1 → ℝ := fun v _ => f (v 0)
  have hg : ContDiff ℝ ∞ g := contDiff_pi.2 fun _ => hf.comp (contDiff_apply ℝ ℝ 0)
  have h := Space.energy_component_tupleFun (T := 1) hs (Space.compVec 1 hs hg fun _ => a) 0
  rw [show (fun x : AddCircle (1 : ℝ) => ((f (Space.toFun hs a x) : ℝ) : ℂ)) =
      ⇑(component (Space.tupleFun hs (Space.compVec 1 hs hg fun _ => a)) (0 : Fin 1)) from
    funext fun x => by
      rw [component_apply, Space.tupleFun_compVec]
      simp [g, Space.tupleFun], h]
  exact ENNReal.pow_ne_top enorm_ne_top

end SobolevCircle
