/-
The velocity of a path of a planar surface at its ends.
-/
import Canon.GoldmanTuraev.Expansion.BasedCrossings
import Canon.Lemmas.GoldmanTuraev.RotationNumber
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The velocity of a path at its ends

A path of a planar surface that starts on the outer circle does not start outwards, and one that
ends there does not arrive inwards.  A plane vector field that ends with the reverse of its first
direction makes a half-integral number of turns.

## Main results

* `FurtherTheory.inner_velocity_zero_nonneg`, `FurtherTheory.inner_velocity_one_nonpos`
* `FurtherTheory.exists_rotationNumber_eq_add_half`
-/

open GoldmanTuraev Set
open scoped RealInnerProductSpace ContDiff unitInterval Real

noncomputable section

namespace FurtherTheory

variable {n : ℕ} {P : PlanarSurface n} {p q : P.carrier} {c : Path p q}

/-- At a time at which an immersed path is on the outer circle, the part of its velocity towards the
centre is a derivative of a function that is largest at this time. -/
theorem inner_velocity_nonpos (hc : IsImmersedPath c) {t y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hy : segment ℝ t (t + y) ⊆ Icc 0 1)
    (h : dist (c.extend t : EuclideanSpace ℝ (Fin 2)) P.centre = P.radius) :
    y * ⟪(c.extend t : EuclideanSpace ℝ (Fin 2)) - P.centre, velocity c t⟫ ≤ 0 := by
  have hd : HasDerivWithinAt (fun u => (c.extend u : EuclideanSpace ℝ (Fin 2))) (velocity c t)
      (Icc 0 1) t := (hc.1.differentiableOn (by simp) t ht).hasDerivWithinAt
  have hmax : IsLocalMaxOn (fun u => ⟪(c.extend t : EuclideanSpace ℝ (Fin 2)) - P.centre,
      c.extend u⟫) (Icc 0 1) t := Filter.Eventually.of_forall fun u => by
    have h1 : dist (c.extend u : EuclideanSpace ℝ (Fin 2)) P.centre ≤ P.radius :=
      Metric.mem_closedBall.1 (c.extend u).2.1
    have h2 := real_inner_le_norm ((c.extend t : EuclideanSpace ℝ (Fin 2)) - P.centre)
      (c.extend u - P.centre)
    have h3 := real_inner_self_eq_norm_sq ((c.extend t : EuclideanSpace ℝ (Fin 2)) - P.centre)
    rw [← dist_eq_norm, h] at h2 h3
    rw [← dist_eq_norm, inner_sub_right] at h2
    rw [inner_sub_right] at h3
    nlinarith [P.radius_pos]
  have hi := (innerSL ℝ ((c.extend t : EuclideanSpace ℝ (Fin 2)) - P.centre)).hasFDerivAt
    (x := (c.extend t : EuclideanSpace ℝ (Fin 2)))
  have key := hmax.hasFDerivWithinAt_nonpos (hi.comp_hasFDerivWithinAt t hd.hasFDerivWithinAt)
    (mem_posTangentConeAt_of_segment_subset hy)
  rwa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    map_smul, innerSL_apply_apply, smul_eq_mul] at key

/-- **The start of a path**: on the outer circle it does not point outwards. -/
theorem inner_velocity_zero_nonneg (hc : IsImmersedPath c)
    (hp : dist (p : EuclideanSpace ℝ (Fin 2)) P.centre = P.radius) :
    0 ≤ ⟪P.centre - p, velocity c 0⟫ := by
  have h := inner_velocity_nonpos (y := 1) hc (left_mem_Icc.2 zero_le_one)
    (by rw [zero_add, segment_eq_Icc zero_le_one]) (by rwa [c.extend_zero])
  rw [c.extend_zero, one_mul] at h
  rwa [← neg_sub, inner_neg_left, neg_nonneg]

/-- **The end of a path**: on the outer circle it does not point inwards. -/
theorem inner_velocity_one_nonpos (hc : IsImmersedPath c)
    (hq : dist (q : EuclideanSpace ℝ (Fin 2)) P.centre = P.radius) :
    ⟪P.centre - q, velocity c 1⟫ ≤ 0 := by
  have h := inner_velocity_nonpos (y := -1) hc (right_mem_Icc.2 zero_le_one)
    (by rw [add_neg_cancel, segment_symm, segment_eq_Icc zero_le_one]) (by rwa [c.extend_one])
  rw [c.extend_one, neg_one_mul, ← inner_neg_left, neg_sub] at h
  exact h

/-- The radii from the centre to the side point and to the base point enclose the angle `δ`. -/
theorem inner_sub_sidePoint_sub_basePoint (δ : ℝ) :
    ⟪P.centre - (P.sidePoint δ : EuclideanSpace ℝ (Fin 2)), P.centre - P.basePoint⟫ =
      P.radius ^ 2 * Real.cos δ := by
  have h := Real.cos_sub P.baseAngle (P.baseAngle - δ)
  rw [sub_sub_cancel] at h
  simp [PiLp.inner_apply, Fin.sum_univ_two, PlanarSurface.sidePoint, PlanarSurface.basePoint,
    PlanarSurface.circlePoint, h]
  ring

/-- **Half-integral rotation numbers**: a plane vector field that ends with a negative multiple of
its first value makes `k + 1/2` turns. -/
theorem exists_rotationNumber_eq_add_half {v : ℝ → EuclideanSpace ℝ (Fin 2)} {a b r : ℝ}
    (hab : a ≤ b) (hv : ContinuousOn v (Icc a b)) (hne : ∀ t ∈ Icc a b, v t ≠ 0) (hr : 0 < r)
    (h : v b = -(r • v a)) : ∃ k : ℤ, rotationNumber v a b = k + 1 / 2 := by
  obtain ⟨φ, hφ⟩ := exists_isAngleOn hab hv hne
  have ha := hφ.2 a (left_mem_Icc.2 hab)
  have hb := hφ.2 b (right_mem_Icc.2 hab)
  have hpos := norm_pos_iff.2 (hne a (left_mem_Icc.2 hab))
  have e : v b = (r * ‖v a‖) •
      (!₂[Real.cos (φ a + π), Real.sin (φ a + π)] : EuclideanSpace ℝ (Fin 2)) := by
    rw [h]
    conv_lhs => rw [ha, smul_smul, ← smul_neg]
    congr 1
    ext i
    fin_cases i <;> simp
  have hd := smul_right_injective (EuclideanSpace ℝ (Fin 2))
    (norm_pos_iff.2 (hne b (right_mem_Icc.2 hab))).ne'
      (hb.symm.trans (eq_norm_smul_of_pos (mul_pos hr hpos) e).1)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj
    (θ := φ b) (ψ := φ a + π) (congrArg (fun w => w 0) hd) (congrArg (fun w => w 1) hd))
  refine ⟨k, ?_⟩
  rw [rotationNumber_eq hab hne hφ, show φ b = φ a + π + 2 * π * k by linarith]
  field_simp
  ring

end FurtherTheory

end
