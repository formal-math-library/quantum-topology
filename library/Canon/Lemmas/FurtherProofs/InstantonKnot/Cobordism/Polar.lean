/-
Polar coordinates on the product of two planes.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Polar coordinates on a two-handle

Off the plane `z = 0` the product of two planes is the line times a solid torus, by
`(z, w) ↦ (log |z|, z / |z|, z w)`.

## Main definitions

* `FurtherProofs.InstantonKnot.direction`: the direction of a complex number.
* `FurtherProofs.InstantonKnot.polar`: these coordinates.
-/

open scoped Manifold ContDiff
open Set Module

noncomputable section

namespace FurtherProofs.InstantonKnot

private instance : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩

/-- The direction of a complex number, for `z ≠ 0` the number `z / |z|`. -/
def direction (z : ℂ) : Circle := Circle.exp z.arg

theorem norm_mul_direction (z : ℂ) : (‖z‖ : ℂ) * direction z = z := by
  rw [direction, Circle.coe_exp]
  exact Complex.norm_mul_exp_arg_mul_I z

theorem direction_real_mul {r : ℝ} (hr : 0 < r) (a : Circle) : direction ((r : ℂ) * a) = a := by
  refine Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') ?_)
  have h := norm_mul_direction ((r : ℂ) * a)
  rwa [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le] at h

theorem contMDiffAt_direction {z : ℂ} (hz : z ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ direction z := by
  let U : TopologicalSpace.Opens ℂ := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have h1 (u : U) : ((‖(u : ℂ)‖⁻¹ : ℝ) : ℂ) * u = direction u := by
    conv_lhs => rw [← norm_mul_direction (u : ℂ)]
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm, ← mul_assoc,
      ← Complex.ofReal_mul, inv_mul_cancel₀ (norm_ne_zero_iff.2 u.2), Complex.ofReal_one, one_mul]
  have h2 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun u : U => ((‖(u : ℂ)‖⁻¹ : ℝ) : ℂ) * u := fun u =>
    contMDiffAt_subtype_iff.2 (((Complex.ofRealCLM.contDiff.contDiffAt.comp (u : ℂ)
      ((contDiffAt_norm ℝ u.2).inv (norm_ne_zero_iff.2 u.2))).mul contDiffAt_id).contMDiffAt)
  refine (contMDiffAt_subtype_iff (U := U) (x := ⟨z, hz⟩)).1 (ContMDiff.contMDiffAt ?_)
  exact (h2.codRestrict_sphere fun u => by rw [h1]; exact (direction u).2).congr
    fun u => Subtype.ext (h1 u).symm

/-- Polar coordinates on the product of two planes. -/
def polar : PartialDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) (ℂ × ℂ)
    (ℝ × (Circle × ℂ)) ∞ where
  toFun p := (Real.log ‖p.1‖, (direction p.1, p.1 * p.2))
  invFun q := ((Real.exp q.1 : ℂ) * q.2.1, ((Real.exp q.1 : ℂ) * q.2.1)⁻¹ * q.2.2)
  source := {p | p.1 ≠ 0}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' q _ := mul_ne_zero (by simp) q.2.1.coe_ne_zero
  left_inv' p hp := by
    have h : (Real.exp (Real.log ‖p.1‖) : ℂ) * direction p.1 = p.1 := by
      rw [Real.exp_log (norm_pos_iff.2 hp), norm_mul_direction]
    exact Prod.ext h (by simp only [h]; exact inv_mul_cancel_left₀ hp _)
  right_inv' q _ := by
    have h : ‖(Real.exp q.1 : ℂ) * (q.2.1 : ℂ)‖ = Real.exp q.1 := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Prod.ext (by rw [h, Real.log_exp]) (Prod.ext (direction_real_mul (Real.exp_pos _) _)
      (mul_inv_cancel_left₀ (mul_ne_zero (by simp) q.2.1.coe_ne_zero) _))
  open_source := isOpen_ne.preimage continuous_fst
  open_target := isOpen_univ
  contMDiffOn_toFun p hp := by
    have h1 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => ‖p.1‖) p := contDiffAt_fst.norm ℝ hp
    exact ((h1.log (norm_ne_zero_iff.2 hp)).contMDiffAt.prodMk
      (((contMDiffAt_direction hp).comp p contDiffAt_fst.contMDiffAt).prodMk
        (contDiffAt_fst.mul contDiffAt_snd).contMDiffAt)).contMDiffWithinAt
  contMDiffOn_invFun := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℂ) ∞
        fun q : ℝ × (Circle × ℂ) => (q.2.1 : ℂ) :=
      contMDiff_coe_sphere.comp (contMDiff_fst.comp contMDiff_snd)
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℂ) ∞
        fun q : ℝ × (Circle × ℂ) => (Real.exp q.1 : ℂ) :=
      (Complex.ofRealCLM.contDiff.comp Real.contDiff_exp).contMDiff.comp contMDiff_fst
    have h3 : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ fun p : ℂ × ℂ => p.1 * p.2 := contDiff_mul.contMDiff
    have h4 := h3.comp (h2.prodMk_space h1)
    have h5 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℂ) ∞
        fun q : ℝ × (Circle × ℂ) => ((Real.exp q.1 : ℂ) * q.2.1)⁻¹ := fun q =>
      (contDiffAt_inv ℝ (mul_ne_zero (by simp) q.2.1.coe_ne_zero)).contMDiffAt.comp q (h4 q)
    exact (h4.prodMk_space (h3.comp (h5.prodMk_space
      (contMDiff_snd.comp contMDiff_snd)))).contMDiffOn

end FurtherProofs.InstantonKnot
