/-
The unit normal of framed curves that depends on the framed points only.
-/
import Canon.Lemmas.Homfly.Writhe.Basic
import Canon.Lemmas.Knot.FramedTwist

/-!
# The unit side normal of framed curves

The unit vector along the cross product of the velocity and the field is unchanged when the
velocity and the field are multiplied by positive numbers or a multiple of the velocity is added
to the field. Pushes along it therefore depend on the framed points only, and it gives the same
writhe as the field.

## Main definitions

* `Homfly.Writhe.unitNormal T w`: the unit vector along `T × w`.
* `Homfly.Writhe.sideNormal c v`: this vector along framed curves.

## Main results

* `Homfly.Writhe.unitNormal_smul`: the invariance.
* `Homfly.Writhe.writhe_sideNormal`: the writhe is that of the field.
-/

noncomputable section

namespace Homfly.Writhe

open Set Function Knot
open scoped ContDiff InnerProductSpace

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit vector along the cross product. -/
def unitNormal (T w : R3) : R3 :=
  ‖cross T w‖⁻¹ • cross T w

/-- The side normal of framed curves. -/
def sideNormal {n : ℕ} (c v : Fin n → ℝ → R3) (i : Fin n) (t : ℝ) : R3 :=
  unitNormal (deriv (c i) t) (v i t)

/-- The cross product of independent vectors is not zero. -/
theorem cross_ne_zero_of_indep {T w : R3} (h : LinearIndependent ℝ ![T, w]) : cross T w ≠ 0 := by
  intro h0
  have e := cross_cross_self T w
  have hz : cross T (0 : R3) = 0 := by
    ext i; fin_cases i <;> simp [cross]
  rw [h0, hz] at e
  have := LinearIndependent.pair_iff.1 h ⟪T, w⟫_ℝ (-⟪T, T⟫_ℝ) (by
    rw [neg_smul, ← sub_eq_add_neg, ← e])
  exact inner_self_ne_zero.2 (h.ne_zero 0) (neg_eq_zero.1 this.2)

/-- The unit normal only sees the directed line of `T` and the side of `w`. -/
theorem unitNormal_smul (T w : R3) {a e : ℝ} (ha : 0 < a) (he : 0 < e) (b : ℝ) :
    unitNormal (a • T) (e • w + b • T) = unitNormal T w := by
  have h : cross (a • T) (e • w + b • T) = (a * e) • cross T w := by
    ext i; fin_cases i <;> simp [cross] <;> ring
  rw [unitNormal, unitNormal, h, norm_smul, Real.norm_of_nonneg (mul_pos ha he).le, smul_smul,
    mul_inv, mul_comm (a * e)⁻¹, mul_assoc, inv_mul_cancel₀ (mul_pos ha he).ne', mul_one]

variable {n : ℕ} {c v : Fin n → ℝ → R3}

/-- The side normal of framed curves is a nowhere tangent field. -/
theorem IsFramed.sideNormal (h : IsFramed c v) : IsFramed c (sideNormal c v) := by
  have hT : ∀ i, ContDiff ℝ ∞ (deriv (c i)) := fun i => (h.contDiff i).deriv'
  have hX : ∀ i, ContDiff ℝ ∞ fun t => cross (deriv (c i) t) (v i t) := fun i =>
    contDiff_cross (hT i) (h.contDiff_field i)
  refine ⟨h.contDiff, fun i => ?_, h.periodic, fun i t => ?_, h.inj, fun i t => ?_⟩
  · exact (((hX i).norm ℝ fun t => cross_ne_zero_of_indep (h.indep i t)).inv
      fun t => norm_ne_zero_iff.2 (cross_ne_zero_of_indep (h.indep i t))).smul (hX i)
  · show unitNormal (deriv (c i) (t + 1)) (v i (t + 1)) = _
    rw [h.periodic_field i t, NormalBand.periodic_deriv (h.periodic i) t]
    rfl
  · have hne := cross_ne_zero_of_indep (h.indep i t)
    refine (LinearIndependent.pair_iff' ((h.indep i t).ne_zero 0)).2 fun a e => ?_
    have e' : a • deriv (c i) t = ‖cross (deriv (c i) t) (v i t)‖⁻¹ •
        cross (deriv (c i) t) (v i t) := e
    have := congrArg (fun w => ⟪cross (deriv (c i) t) (v i t), w⟫_ℝ) e'
    simp only [inner_smul_right, inner_cross_left, mul_zero] at this
    exact inner_self_ne_zero.2 hne ((mul_eq_zero.1 this.symm).resolve_left
      (inv_ne_zero (norm_ne_zero_iff.2 hne)))

/-- The side normal gives the writhe of the field. -/
theorem writhe_sideNormal (h : IsFramed c v) : writhe c (Writhe.sideNormal c v) = writhe c v := by
  refine (writhe_eq_of_segment h h.sideNormal fun s hs i t => ?_).symm
  have hne := cross_ne_zero_of_indep (h.indep i t)
  rw [LinearIndependent.pair_iff]
  intro x y hxy
  have := congrArg (fun w => ⟪cross (deriv (c i) t) (v i t), w⟫_ℝ) hxy
  simp only [Writhe.sideNormal, unitNormal, inner_add_right, inner_smul_right, inner_cross_left,
    inner_cross_right, mul_zero, zero_add, inner_zero_right] at this
  have h0 : y * s = 0 := by
    rcases mul_eq_zero.1 this with h1 | h1
    · simp [h1]
    rcases mul_eq_zero.1 h1 with h2 | h2
    · simp [h2]
    exact absurd h2 (mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hne))
      (inner_self_ne_zero.2 hne))
  have hs' : (y * s) • Writhe.sideNormal c v i t = 0 := by rw [h0, zero_smul]
  obtain ⟨hx, hy⟩ := LinearIndependent.pair_iff.1 (h.indep i t) x (y * (1 - s)) (by
    rw [← hxy, smul_add, smul_smul, smul_smul, hs', add_zero])
  refine ⟨hx, ?_⟩
  linarith

end Homfly.Writhe
