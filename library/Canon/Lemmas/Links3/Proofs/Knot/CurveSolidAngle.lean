import Canon.Lemmas.Links3.Knot.SolidAngle
import Canon.Other.Proofs.Lemmas.KnotPolynomial.LinkingHom

/-!
# The solid angle of a closed curve, by a potential and by a cone

`Canon.GaussIntegral.solidAngle` integrates a potential along a closed curve of period one.  The
official solid angle `Published3.solidAngle` integrates the solid angle form over a cone on a closed
curve of period `2π`.  For a continuously differentiable closed curve they are the same number
modulo `1`, at every point of space.

## Main result

* `Published3.Links.gaussSolidAngle_eq_solidAngle`: the two solid angles agree.
-/

open Real
open scoped RealInnerProductSpace

namespace Published3.Links

open Canon.GaussIntegral (IsPole potential polePotential poleDirection)

/-- The potential of the proofs in the coordinates of the monopole potential. -/
theorem polePotential_neg_neg (v r q : EuclideanSpace ℝ (Fin 3)) :
    polePotential (-v) (-r) q =
      GaussLinking.monopole (Knot.coords3 v) (Knot.coords3 r) (Knot.coords3 q) := by
  rw [polePotential, GaussLinking.monopole, Knot.sqrt_dot3_coords3_eq_norm,
    SolidAngle.dot3_coords3, norm_neg, inner_neg_neg, Canon.GaussIntegral.triple_def]
  congr 1
  simp [GaussLinking.det3, Knot.coords3_apply]
  ring

/-- **The solid angles agree**: the solid angle `Canon.GaussIntegral.solidAngle` of a closed curve
of period one is the official solid angle `Published3.solidAngle` of the same curve run with period
`2π`, at every point of space. -/
theorem gaussSolidAngle_eq_solidAngle {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ 1 γ)
    (hp : Function.Periodic γ 1) (x : EuclideanSpace ℝ (Fin 3)) :
    Canon.GaussIntegral.solidAngle γ x = solidAngle (fun t => γ ((2 * π)⁻¹ * t)) x := by
  have h2 : (2 * π) ≠ 0 := by positivity
  have hK : ContDiff ℝ 1 fun t => γ ((2 * π)⁻¹ * t) := hγ.comp (contDiff_const.mul contDiff_id)
  have hKp : Function.Periodic (fun t => γ ((2 * π)⁻¹ * t)) (2 * π) := fun t => by
    simp only [mul_add, inv_mul_cancel₀ h2]
    exact hp _
  by_cases hx : ∀ s, γ s ≠ x
  · obtain ⟨p, h⟩ := SolidAngle.exists_apex hK (x := x) fun t => hx _
    have h' : ∀ s, x ∉ segment ℝ p (γ s) := fun s => by
      have := h (2 * π * s)
      rwa [inv_mul_cancel_left₀ h2] at this
    have hpx : ‖p - x‖ ≠ 0 := norm_ne_zero_iff.2 fun e => h 0 (by
      rw [sub_eq_zero.1 e]
      exact left_mem_segment ℝ _ _)
    set v := ‖p - x‖⁻¹ • (p - x) with hv
    have hv1 : ‖-v‖ = 1 := by
      rw [norm_neg, hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpx]
    have hpole : IsPole γ (fun _ => x) (-v) 0 := fun s => by
      have h1 := SolidAngle.notMem_segment_iff.1 (h' s)
      have h3 : ‖x - γ s‖ + ⟪-v, x - γ s⟫ =
          ‖p - x‖⁻¹ * (‖p - x‖ * ‖γ s - x‖ + ⟪p - x, γ s - x⟫) := by
        rw [← neg_sub (γ s) x, norm_neg, inner_neg_neg, hv, real_inner_smul_left]
        field_simp
      rw [h3]
      exact (mul_pos (by positivity) h1).ne'
    rw [SolidAngle.solidAngle_eq_cone hK hKp h, SolidAngle.cone_eq_monopole h,
      Canon.GaussIntegral.solidAngle_eq hγ hp hx hv1 hpole, div_eq_inv_mul, potential]
    congr 2
    have h3 := intervalIntegral.integral_comp_mul_left (a := 0) (b := 2 * π)
      (fun s => polePotential (-v) (x - γ s) (deriv γ s)) (inv_ne_zero h2)
    rw [mul_zero, inv_mul_cancel₀ h2, inv_inv, smul_eq_mul] at h3
    rw [← inv_mul_cancel_left₀ h2 (∫ s in (0 : ℝ)..1, _), ← h3,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [← map_smul, ← hv, ← polePotential_neg_neg, neg_sub, deriv_comp_mul_left, polePotential,
      polePotential, ← mul_div_assoc, Canon.GaussIntegral.triple_def,
      Canon.GaussIntegral.triple_def]
    congr 1
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  · push Not at hx
    obtain ⟨s, rfl⟩ := hx
    have h1 : ¬∃ p, ∀ t, γ s ∉ segment ℝ p (γ ((2 * π)⁻¹ * t)) := by
      rintro ⟨p, h⟩
      have := h (2 * π * s)
      rw [inv_mul_cancel_left₀ h2] at this
      exact this (right_mem_segment ℝ _ _)
    have h3 : poleDirection γ (γ s) = 0 := dif_neg fun ⟨a, _, h⟩ => h s (by simp)
    rw [solidAngle, dif_neg h1, Canon.GaussIntegral.solidAngle, h3, potential]
    simp [polePotential, Canon.GaussIntegral.triple_def]

end Published3.Links
