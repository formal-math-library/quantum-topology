/-
Developing a triangulated sphere with given angles into the plane.
-/
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Canon.Lemmas.Geometry.CirclePattern.Corner
import Canon.Lemmas.Geometry.CirclePattern.Sphere
import Canon.Lemmas.Geometry.CirclePattern.Tiling

/-!
# The developing map

Angles at the corners of a triangulated sphere whose sum is `π` in every face and `0` at every
vertex, both modulo `2π`, give every dart a direction, reversed darts having opposite directions
and consecutive darts of a face turning by the exterior angle.

## Main results

* `CirclePattern.Sphere.exists_direction`: the directions of the darts.
* `CirclePattern.triangle_closes`: the centres of three circles close up.
-/

noncomputable section

open Real Set Complex
open scoped Real

namespace CirclePattern

/-- The complex unit of direction `t`. -/
def unitVec (t : Real.Angle) : ℂ := (t.toCircle : ℂ)

/-- Directions add as units multiply. -/
theorem unitVec_add (s t : Real.Angle) : unitVec (s + t) = unitVec s * unitVec t := by
  simp [unitVec]

/-- The unit of a real direction. -/
theorem unitVec_coe (x : ℝ) : unitVec x = Real.cos x + Real.sin x * I := by
  rw [unitVec, Real.Angle.toCircle_coe, Circle.coe_exp, exp_mul_I, ofReal_cos, ofReal_sin]

/-- Turning by `π` negates. -/
theorem unitVec_add_pi (t : Real.Angle) : unitVec (t + (π : ℝ)) = -unitVec t := by
  simp [unitVec_add, unitVec_coe]

/-- The sides of the triangle of centres, turning by the exterior angles, close up. -/
theorem triangle_closes {a b c x y z : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (√(sideSq c x y) : ℂ) + √(sideSq a y z) * unitVec ((π - corner b c a y z x : ℝ) : Real.Angle) +
      √(sideSq b z x) * unitVec ((π + corner a b c x y z : ℝ) : Real.Angle) = 0 := by
  set P := cornerNum a b c x y z with hP
  set Q := cornerNum b c a y z x with hQ
  have hD := sideSq_pos hc.1 hx hy.le
  have hF := sideSq_pos ha.1 hy hz.le
  have hE := sideSq_pos hb.1 hz hx.le
  have e1 : sideSq b x z = sideSq b z x := by simp only [sideSq]; ring
  have e2 : sideSq c y x = sideSq c x y := by simp only [sideSq]; ring
  have hPQ : P + Q = sideSq c x y := cornerNum_add_next a b c x y z
  have hcosP : Real.cos (corner a b c x y z) = P / (√(sideSq c x y) * √(sideSq b z x)) := by
    rw [corner, Real.cos_arccos (cornerCos_mem_Ioo ha hb hc hx hy hz).1.le
      (cornerCos_mem_Ioo ha hb hc hx hy hz).2.le, cornerCos, e1, Real.sqrt_mul hD.le]
  have hcosQ : Real.cos (corner b c a y z x) = Q / (√(sideSq a y z) * √(sideSq c x y)) := by
    rw [corner, Real.cos_arccos (cornerCos_mem_Ioo hb hc ha hy hz hx).1.le
      (cornerCos_mem_Ioo hb hc ha hy hz hx).2.le, cornerCos, e2, Real.sqrt_mul hF.le]
  have harea : sideSq c x y * sideSq b z x - P ^ 2 = sideSq a y z * sideSq c x y - Q ^ 2 := by
    simp only [hP, hQ, cornerNum, sideSq]; ring
  have hsinP : Real.sin (corner a b c x y z) =
      √(sideSq c x y * sideSq b z x - P ^ 2) / (√(sideSq c x y) * √(sideSq b z x)) := by
    rw [sin_corner hb.1 hc.1 hx hy.le hz.le, e1, Real.sqrt_mul hD.le (sideSq b z x)]
  have hsinQ : Real.sin (corner b c a y z x) =
      √(sideSq c x y * sideSq b z x - P ^ 2) / (√(sideSq a y z) * √(sideSq c x y)) := by
    rw [sin_corner hc.1 ha.1 hy hz.le hx.le, e2, Real.sqrt_mul hF.le (sideSq c x y), harea]
  have hsD := Real.sq_sqrt hD.le
  have := Real.sqrt_pos.2 hD
  have := Real.sqrt_pos.2 hE
  have := Real.sqrt_pos.2 hF
  apply Complex.ext
  · simp only [unitVec_coe, Real.cos_pi_sub, Real.sin_pi_sub, add_re, mul_re, ofReal_re, ofReal_im,
      I_re, I_im, zero_re, mul_zero, zero_mul, sub_zero, add_zero, add_im, mul_im, mul_one]
    rw [Real.cos_add, Real.cos_pi, Real.sin_pi, hcosP, hcosQ]
    field_simp
    linear_combination hsD - hPQ
  · simp only [unitVec_coe, Real.cos_pi_sub, Real.sin_pi_sub, add_re, mul_re, ofReal_re, ofReal_im,
      I_re, I_im, zero_im, mul_zero, zero_mul, sub_zero, add_zero, add_im, mul_im, mul_one,
      zero_add]
    rw [Real.sin_add, Real.cos_pi, Real.sin_pi, hsinP, hsinQ]
    field_simp
    ring

/-- The cross product of two vectors given by lengths and directions. -/
theorem cross_unitVec (a b : ℝ) (s t : Real.Angle) :
    cross (a * unitVec s) (b * unitVec t) = a * b * (t - s).sin := by
  induction s using Real.Angle.induction_on with
  | _ x =>
    induction t using Real.Angle.induction_on with
    | _ y =>
      rw [← Real.Angle.coe_sub, Real.Angle.sin_coe, Real.sin_sub, unitVec_coe, unitVec_coe]
      simp only [cross, mul_re, mul_im, ofReal_re, ofReal_im, add_re, add_im, I_re, I_im]
      ring

/-- The representative in `[0, 2π)` of an angle. -/
def angleRep (θ : Real.Angle) : ℝ := (toIcoMod_periodic two_pi_pos (0 : ℝ)).lift θ

/-- `angleRep` is a representative. -/
theorem coe_angleRep (θ : Real.Angle) : (angleRep θ : Real.Angle) = θ := by
  induction θ using Real.Angle.induction_on with
  | _ x =>
    show ((toIcoMod two_pi_pos 0 x : ℝ) : Real.Angle) = x
    rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
    exact ⟨-toIcoDiv two_pi_pos 0 x, by rw [toIcoMod, zsmul_eq_mul]; push_cast; ring⟩

/-- `angleRep` lies in `[0, 2π)`. -/
theorem angleRep_mem (θ : Real.Angle) : angleRep θ ∈ Ico (0 : ℝ) (2 * π) := by
  induction θ using Real.Angle.induction_on with
  | _ x => simpa [angleRep] using! toIcoMod_mem_Ico two_pi_pos (0 : ℝ) x

/-- `angleRep` of a real in `[0, 2π)`. -/
theorem angleRep_coe {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (2 * π)) :
    angleRep (x : Real.Angle) = x :=
  (toIcoMod_eq_self two_pi_pos).2 (by simpa using hx)

namespace Sphere

variable {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
  (S : Sphere V F)

/-- The sum over the darts of a face. -/
theorem sum_face {A : Type*} [AddCommMonoid A] (g : F × Fin 3 → A) (f : F) :
    ∑ d : F × Fin 3 with d.1 = f, g d = g (f, 0) + g (f, 1) + g (f, 2) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type,
    Finset.sum_eq_single f (fun g' _ hg => by simp [hg]) (by simp)]
  simp [Fin.sum_univ_three]

omit [DecidableEq V] [DecidableEq F] in
/-- An antisymmetric function sums to zero over all darts. -/
theorem sum_antisymm {A : Type*} [AddCommGroup A] [IsAddTorsionFree A] {w : F × Fin 3 → A}
    (hanti : ∀ d, w (S.mate d) = -w d) : ∑ d, w d = 0 := by
  have h : ∑ d, w (S.mate d) = ∑ d, w d :=
    Equiv.sum_comp (Function.Involutive.toPerm S.mate S.mate_mate) w
  simp only [hanti, Finset.sum_neg_distrib] at h
  exact self_eq_neg.1 h.symm

omit [DecidableEq F] in
/-- Corner angles that sum to `π` in faces and to `0` at vertices give directions of darts. -/
theorem exists_direction [Nonempty F] (α : F × Fin 3 → Real.Angle)
    (hface : ∀ f, α (f, 0) + α (f, 1) + α (f, 2) = (π : ℝ))
    (hvert : ∀ v, ∑ d with S.tail d = v, α d = 0) :
    ∃ φ : F × Fin 3 → Real.Angle, (∀ d, φ (S.mate d) = φ d + (π : ℝ)) ∧
      ∀ d, φ (next d) = φ d + ((π : ℝ) - α (next d)) := by
  let ψ : F × Fin 3 → Real.Angle := fun d =>
    ![0, (π : ℝ) - α (d.1, 1), (π : ℝ) + α (d.1, 0)] d.2
  have h2π : ((π : ℝ) : Real.Angle) + (π : ℝ) = 0 := by
    rw [← Real.Angle.coe_add, ← two_mul, Real.Angle.coe_two_pi]
  have hψ : ∀ d, ψ (next d) = ψ d + ((π : ℝ) - α (next d)) := by
    rintro ⟨f, i⟩
    fin_cases i
    · simp [ψ, next]
    · show ((π : ℝ) : Real.Angle) + α (f, 0) =
        (π : ℝ) - α (f, 1) + ((π : ℝ) - α (f, 2))
      rw [← sub_eq_zero]
      have : ((π : ℝ) : Real.Angle) + α (f, 0) - ((π : ℝ) - α (f, 1) + ((π : ℝ) - α (f, 2))) =
          α (f, 0) + α (f, 1) + α (f, 2) - (π : ℝ) := by abel
      rw [this, hface f, sub_self]
    · show (0 : Real.Angle) = (π : ℝ) + α (f, 0) + ((π : ℝ) - α (f, 0))
      rw [add_add_sub_cancel, h2π]
  let x : F × Fin 3 → Real.Angle := fun d => (π : ℝ) + ψ d - ψ (S.mate d)
  have hanti : ∀ d, x (S.mate d) = -x d := fun d => by
    rw [eq_neg_iff_add_eq_zero]
    simp only [x, S.mate_mate]
    rw [← h2π]; abel
  have hsum : ∀ v, ∑ d with S.tail d = v, x d = 0 := fun v => by
    have : ∀ d, ψ (S.rot d) - ψ (S.mate d) + (π : ℝ) = -α (S.rot d) := fun d => by
      rw [rot, hψ, ← sub_eq_zero]
      have : ψ (S.mate d) + ((π : ℝ) - α (next (S.mate d))) - ψ (S.mate d) + (π : ℝ) -
          -α (next (S.mate d)) = ((π : ℝ) : Real.Angle) + (π : ℝ) := by abel
      rw [this, h2π]
    calc ∑ d with S.tail d = v, x d
        = ∑ d with S.tail d = v, (ψ (S.rot d) - ψ (S.mate d) + (π : ℝ)) := by
          simp only [x, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          rw [S.sum_rot ψ v]
          abel
      _ = -∑ d with S.tail d = v, α (S.rot d) := by
          simp only [this, Finset.sum_neg_distrib]
      _ = 0 := by rw [S.sum_rot α v, hvert, neg_zero]
  obtain ⟨y, hy⟩ := S.exists_facePotential hanti hsum
  refine ⟨fun d => y d.1 + ψ d, fun d => ?_, fun d => ?_⟩
  · have h := hy d
    simp only [x] at h
    rw [← sub_eq_zero]
    have : y (S.mate d).1 + ψ (S.mate d) - (y d.1 + ψ d + (π : ℝ)) =
        y (S.mate d).1 - y d.1 - ((π : ℝ) + ψ d - ψ (S.mate d)) := by abel
    rw [this, h, sub_self]
  · show y d.1 + ψ (next d) = _
    rw [hψ, add_assoc]

end Sphere

end CirclePattern
