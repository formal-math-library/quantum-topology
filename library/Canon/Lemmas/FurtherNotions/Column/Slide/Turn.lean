/-
The quarter turn of the Euclidean plane.
-/
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The quarter turn of the plane

The quarter turn `FurtherNotions.Column.turn` of the Euclidean plane is linear and isometric, and a
vector `e ≠ 0` and its quarter turn span the plane.  So a vector is a multiple of `e` exactly when
it is orthogonal to `turn e`, and a point lies on the segment from `w` to `w'` exactly when it lies
on the line through them, between them.

## Main definitions and results

* `FurtherNotions.Column.turn e`: the quarter turn of a vector of the plane.
* `FurtherNotions.Column.inner_turn`, `FurtherNotions.Column.inner_turn_turn`,
  `FurtherNotions.Column.norm_turn`: the quarter turn of a vector is orthogonal to it, and the quarter
  turn is an isometry.
* `FurtherNotions.Column.inner_self_smul_eq`: the components of a vector along `e` and `turn e`.
* `FurtherNotions.Column.exists_eq_smul_iff`: the multiples of `e` are the vectors orthogonal to
  `turn e`.
* `FurtherNotions.Column.mem_segment_iff`: the points of a segment.
-/

open Set
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherNotions.Column

variable {e e' z w w' : EuclideanSpace ℝ (Fin 2)}

/-- The quarter turn of a vector of the plane. -/
def turn (e : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-(e 1), e 0]

/-- The inner product of the plane in coordinates. -/
theorem inner_eq (x y : EuclideanSpace ℝ (Fin 2)) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two]
  simp
  ring

/-- The first coordinate of the quarter turn of a vector of the plane. -/
@[simp]
theorem turn_apply_zero (e : EuclideanSpace ℝ (Fin 2)) : turn e 0 = -e 1 := rfl

/-- The second coordinate of the quarter turn of a vector of the plane. -/
@[simp]
theorem turn_apply_one (e : EuclideanSpace ℝ (Fin 2)) : turn e 1 = e 0 := rfl

/-- A vector of the plane is orthogonal to its quarter turn. -/
@[simp]
theorem inner_turn (e : EuclideanSpace ℝ (Fin 2)) : ⟪e, turn e⟫ = 0 := by
  rw [inner_eq, turn_apply_zero, turn_apply_one]
  ring

/-- The quarter turn of a vector of the plane is orthogonal to it. -/
@[simp]
theorem inner_turn_left (e : EuclideanSpace ℝ (Fin 2)) : ⟪turn e, e⟫ = 0 := by
  rw [real_inner_comm, inner_turn]

/-- The quarter turn preserves the inner product. -/
@[simp]
theorem inner_turn_turn (e e' : EuclideanSpace ℝ (Fin 2)) : ⟪turn e, turn e'⟫ = ⟪e, e'⟫ := by
  rw [inner_eq, inner_eq, turn_apply_zero, turn_apply_one, turn_apply_zero, turn_apply_one]
  ring

/-- The quarter turn preserves the norm. -/
@[simp]
theorem norm_turn (e : EuclideanSpace ℝ (Fin 2)) : ‖turn e‖ = ‖e‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_turn_turn]

/-- The quarter turn commutes with the multiplication by a scalar. -/
theorem turn_smul (c : ℝ) (e : EuclideanSpace ℝ (Fin 2)) : turn (c • e) = c • turn e := by
  ext i
  fin_cases i <;> simp [turn]

/-- The quarter turn of a nonzero vector of the plane is nonzero. -/
theorem turn_ne_zero (he : e ≠ 0) : turn e ≠ 0 := fun h =>
  he (norm_eq_zero.1 (by rw [← norm_turn, h, norm_zero]))

/-- The components of a vector of the plane along a vector `e` and its quarter turn. -/
theorem inner_self_smul_eq (e z : EuclideanSpace ℝ (Fin 2)) :
    ⟪e, e⟫ • z = ⟪z, e⟫ • e + ⟪z, turn e⟫ • turn e := by
  ext i
  fin_cases i
  · simp only [inner_eq, turn_apply_zero, turn_apply_one, Fin.zero_eta, PiLp.smul_apply,
      PiLp.add_apply, smul_eq_mul]
    ring
  · simp only [inner_eq, turn_apply_zero, turn_apply_one, Fin.mk_one, PiLp.smul_apply,
      PiLp.add_apply, smul_eq_mul]
    ring

/-- A vector of the plane which is orthogonal to a nonzero vector and to its quarter turn
vanishes. -/
theorem eq_zero_of_inner_eq_zero (he : e ≠ 0) (h1 : ⟪z, e⟫ = 0) (h2 : ⟪z, turn e⟫ = 0) :
    z = 0 := by
  have h := inner_self_smul_eq e z
  rw [h1, h2, zero_smul, zero_smul, add_zero] at h
  exact (smul_eq_zero.1 h).resolve_left fun h0 => he (inner_self_eq_zero.1 h0)

/-- The multiples of a nonzero vector of the plane are the vectors orthogonal to its quarter
turn. -/
theorem exists_eq_smul_iff (he : e ≠ 0) : (∃ c : ℝ, z = c • e) ↔ ⟪z, turn e⟫ = 0 := by
  have hee : ⟪e, e⟫ ≠ 0 := fun h0 => he (inner_self_eq_zero.1 h0)
  constructor
  · rintro ⟨c, rfl⟩
    rw [real_inner_smul_left, inner_turn, mul_zero]
  · intro h
    refine ⟨⟪z, e⟫ / ⟪e, e⟫, ?_⟩
    have h1 := inner_self_smul_eq e z
    rw [h, zero_smul, add_zero] at h1
    rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hee, one_smul]

/-- The points of the segment from `w` to `w'`: the points of the line through `w` and `w'`
which lie between them. -/
theorem mem_segment_iff (hne : w ≠ w') :
    z ∈ segment ℝ w w' ↔ ⟪z - w, turn (w' - w)⟫ = 0 ∧ 0 ≤ ⟪z - w, w' - w⟫ ∧
      ⟪z - w, w' - w⟫ ≤ ⟪w' - w, w' - w⟫ := by
  have he : w' - w ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hee : 0 < ⟪w' - w, w' - w⟫ := real_inner_self_pos.2 he
  rw [segment_eq_image']
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    rw [add_sub_cancel_left, real_inner_smul_left, real_inner_smul_left, inner_turn, mul_zero]
    exact ⟨rfl, mul_nonneg hθ.1 hee.le, mul_le_of_le_one_left hee.le hθ.2⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨c, hc⟩ := (exists_eq_smul_iff he).2 h1
    rw [hc, real_inner_smul_left] at h2 h3
    refine ⟨c, ⟨nonneg_of_mul_nonneg_left h2 hee, ?_⟩, ?_⟩
    · by_contra hc1
      have := (mul_lt_mul_iff_left₀ hee).2 (not_le.1 hc1)
      linarith
    · simp only
      rw [← hc, add_sub_cancel]

end FurtherNotions.Column
