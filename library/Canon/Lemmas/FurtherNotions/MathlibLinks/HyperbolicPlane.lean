import Canon.Hyperbolic.UpperHalfSpace
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-!
# The hyperbolic plane of Mathlib in hyperbolic 3-space

The half-plane of the upper half-space over the real line is Mathlib's upper half-plane.

## Main results

* `FurtherNotions.MathlibLinks.isometry_halfPlane`: the distances agree.
* `FurtherNotions.MathlibLinks.moebius_halfPlane`: the matrices of `SL(2, ℝ)` act as they do on the
  upper half-plane.
-/

open Hyperbolic UpperHalfPlane

namespace FurtherNotions.MathlibLinks

/-- Mathlib's upper half-plane lies isometrically in hyperbolic 3-space, as the half-plane over
the real line. -/
theorem isometry_halfPlane :
    Isometry fun w : ℍ => UpperHalfSpace.mk (w.re : ℂ) w.im w.im_pos := by
  refine Isometry.of_dist_eq fun v w => ?_
  rw [UpperHalfPlane.dist_eq, Complex.dist_eq_re_im]
  change 2 * Real.arsinh (√(Complex.normSq ((v.re : ℂ) - w.re) + (v.im - w.im) ^ 2) / _) = _
  rw [← Complex.ofReal_sub, Complex.normSq_ofReal, ← sq]
  rfl

/-- A real matrix acts on the half-plane over the real line as on Mathlib's upper half-plane. -/
theorem moebius_halfPlane (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (w : ℍ) :
    moebius (g.map Complex.ofRealHom) (UpperHalfSpace.mk (w.re : ℂ) w.im w.im_pos) =
      UpperHalfSpace.mk ((g • w).re : ℂ) (g • w).im (g • w).im_pos := by
  have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.2
  have hn : Complex.normSq ((g 1 0 : ℂ) * w + g 1 1) =
      Complex.normSq ((g 1 0 : ℂ) * w.re + g 1 1) + Complex.normSq (g 1 0 : ℂ) * w.im ^ 2 := by
    simp only [Complex.normSq_apply]
    simp
    ring
  have h : ((g • w : ℍ) : ℂ) = ((g 0 0 : ℂ) * w + g 0 1) / ((g 1 0 : ℂ) * w + g 1 1) :=
    coe_specialLinearGroup_apply g w
  refine UpperHalfSpace.ext ?_ ?_
  · have hre : (g • w).re = _ := (congrArg Complex.re h).trans (Complex.div_re _ _)
    rw [UpperHalfSpace.mk_z, hre, hn, ← add_div]
    change (_ : ℂ) / ((_ : ℝ) : ℂ) = _
    rw [Complex.ofReal_div]
    congr 1
    simp
    ring
  · have him : (g • w).im = _ := (congrArg Complex.im h).trans (Complex.div_im _ _)
    rw [UpperHalfSpace.mk_t, him, hn, ← sub_div]
    change w.im / (_ : ℝ) = _
    congr 1
    simp
    linear_combination (-w.im) * hd

end FurtherNotions.MathlibLinks
