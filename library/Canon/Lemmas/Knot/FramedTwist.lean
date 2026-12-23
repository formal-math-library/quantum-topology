import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.CrossProduct
import Canon.Lemmas.Knot.Framed
import Canon.Lemmas.Knot.OrientedImage
import Canon.Lemmas.Braid.AngularForm
import Mathlib.Topology.UniformSpace.HeineCantor

section

/-
Rotations in the planes normal to a vector of Euclidean three-space.
-/

/-!
# Rotations in normal planes

Along a curve in three-space a normal field can be turned about the tangent.  This file holds
the pointwise algebra: for a nonzero vector `T`, the part of a vector normal to `T`, the quarter
turn about `T` of a vector normal to `T`, and the rotation about `T` by an angle.

## Main definitions

* `Knot.cross`: the cross product on `EuclideanSpace ℝ (Fin 3)`, given in coordinates; it is
  Mathlib's `crossProduct` of the coordinate vectors (`Knot.cross_eq_crossProduct`).
* `Knot.normalPart T v`: the component of `v` normal to `T`.
* `Knot.normalQuarter T ν`: the vector `ν` turned by a quarter turn about `T`.
* `Knot.normalRot T ν θ`: the vector `ν` turned by the angle `θ` about `T`.
-/

open scoped InnerProductSpace ContDiff

namespace Knot

/-- The cross product of two vectors of Euclidean three-space. -/
noncomputable def cross (x y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

/-- The cross product is Mathlib's cross product of the coordinate vectors. -/
theorem cross_eq_crossProduct (x y : EuclideanSpace ℝ (Fin 3)) :
    cross x y = WithLp.toLp 2 (crossProduct (WithLp.ofLp x) (WithLp.ofLp y)) := by
  ext i
  fin_cases i <;> simp [cross, cross_apply]

/-- The inner product of Euclidean three-space in coordinates. -/
theorem inner_eq_three (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- The cross product is normal to its first factor. -/
theorem inner_cross_left (x y : EuclideanSpace ℝ (Fin 3)) : ⟪cross x y, x⟫_ℝ = 0 := by
  rw [inner_eq_three]
  simp [cross]
  ring

/-- The cross product is normal to its second factor. -/
theorem inner_cross_right (x y : EuclideanSpace ℝ (Fin 3)) : ⟪cross x y, y⟫_ℝ = 0 := by
  rw [inner_eq_three]
  simp [cross]
  ring

/-- The squared length of a cross product. -/
theorem inner_cross_cross (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪cross x y, cross x y⟫_ℝ = ⟪x, x⟫_ℝ * ⟪y, y⟫_ℝ - ⟪x, y⟫_ℝ ^ 2 := by
  simp only [inner_eq_three]
  simp [cross]
  ring

/-- The square of a triple product is the determinant of the matrix of inner products. -/
theorem inner_cross_sq (x y z : EuclideanSpace ℝ (Fin 3)) :
    ⟪z, cross x y⟫_ℝ ^ 2 = ⟪x, x⟫_ℝ * ⟪y, y⟫_ℝ * ⟪z, z⟫_ℝ + 2 * ⟪x, y⟫_ℝ * ⟪y, z⟫_ℝ * ⟪z, x⟫_ℝ -
      ⟪x, x⟫_ℝ * ⟪y, z⟫_ℝ ^ 2 - ⟪y, y⟫_ℝ * ⟪z, x⟫_ℝ ^ 2 - ⟪z, z⟫_ℝ * ⟪x, y⟫_ℝ ^ 2 := by
  simp only [inner_eq_three]
  simp [cross]
  ring

/-- The cross product of a vector with its cross product with a second vector. -/
theorem cross_cross_self (x y : EuclideanSpace ℝ (Fin 3)) :
    cross x (cross x y) = ⟪x, y⟫_ℝ • x - ⟪x, x⟫_ℝ • y := by
  rw [inner_eq_three x y, inner_eq_three x x]
  ext i
  fin_cases i <;> simp [cross] <;> ring

/-- The cross product is linear in its second factor. -/
theorem cross_add_smul (x y z : EuclideanSpace ℝ (Fin 3)) (a b : ℝ) :
    cross x (a • y + b • z) = a • cross x y + b • cross x z := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

/-- The cross product of a vector with itself vanishes. -/
theorem cross_self (x : EuclideanSpace ℝ (Fin 3)) : cross x x = 0 := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

/-- The cross product of two smooth maps is smooth. -/
theorem contDiff_cross {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : WithTop ℕ∞}
    {f g : E → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) :
    ContDiff ℝ m fun p => cross (f p) (g p) := by
  have hf' := contDiff_euclidean.1 hf
  have hg' := contDiff_euclidean.1 hg
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa [cross] using ((hf' 1).mul (hg' 2)).sub ((hf' 2).mul (hg' 1))
  · simpa [cross] using ((hf' 2).mul (hg' 0)).sub ((hf' 0).mul (hg' 2))
  · simpa [cross] using ((hf' 0).mul (hg' 1)).sub ((hf' 1).mul (hg' 0))

/-! ### The normal part of a vector -/

/-- The component of the vector `v` normal to the vector `T`. -/
noncomputable def normalPart (T v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  v - (⟪v, T⟫_ℝ / ⟪T, T⟫_ℝ) • T

/-- The normal part is normal. -/
theorem inner_normalPart {T : EuclideanSpace ℝ (Fin 3)} (hT : T ≠ 0)
    (v : EuclideanSpace ℝ (Fin 3)) : ⟪normalPart T v, T⟫_ℝ = 0 := by
  have h : ⟪T, T⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hT
  rw [normalPart, inner_sub_left, inner_smul_left, RCLike.conj_to_real, div_mul_cancel₀ _ h,
    sub_self]

/-- Against a vector normal to `T`, the normal part of a vector has the same inner product as
the vector. -/
theorem inner_normalPart_of_inner_eq_zero {T w : EuclideanSpace ℝ (Fin 3)} (h : ⟪T, w⟫_ℝ = 0)
    (v : EuclideanSpace ℝ (Fin 3)) : ⟪normalPart T v, w⟫_ℝ = ⟪v, w⟫_ℝ := by
  rw [normalPart, inner_sub_left, inner_smul_left, h, mul_zero, sub_zero]

/-- A vector normal to `T` is its own normal part. -/
theorem normalPart_of_inner_eq_zero {T v : EuclideanSpace ℝ (Fin 3)} (h : ⟪v, T⟫_ℝ = 0) :
    normalPart T v = v := by
  rw [normalPart, h, zero_div, zero_smul, sub_zero]

/-- The normal part of a vector that is not a multiple of `T` does not vanish. -/
theorem normalPart_ne_zero {T v : EuclideanSpace ℝ (Fin 3)} (hv : ∀ c : ℝ, v ≠ c • T) :
    normalPart T v ≠ 0 := fun h => hv _ (sub_eq_zero.1 h)

/-- The cross product with `T` only sees the part of a vector normal to `T`. -/
theorem cross_normalPart (T v : EuclideanSpace ℝ (Fin 3)) :
    cross T (normalPart T v) = cross T v := by
  have h := cross_add_smul T v T 1 (-(⟪v, T⟫_ℝ / ⟪T, T⟫_ℝ))
  rw [cross_self, smul_zero, add_zero, one_smul, one_smul, neg_smul, ← sub_eq_add_neg] at h
  exact h

/-- The normal part depends smoothly on both vectors. -/
theorem contDiff_normalPart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} {f g : E → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ m f)
    (hg : ContDiff ℝ m g) (hne : ∀ p, f p ≠ 0) :
    ContDiff ℝ m fun p => normalPart (f p) (g p) :=
  hg.sub (((hg.inner ℝ hf).div (hf.inner ℝ hf) fun p => inner_self_ne_zero.2 (hne p)).smul hf)

/-! ### The quarter turn about a vector -/

/-- The vector `ν` turned by a quarter turn about the vector `T`: for `ν` normal to `T` this is
the vector of the length of `ν` that is normal to `T` and to `ν`, the three forming a positive
frame. -/
noncomputable def normalQuarter (T ν : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ‖T‖⁻¹ • cross T ν

/-- The quarter turn of a vector is normal to the axis. -/
theorem inner_normalQuarter_left (T ν : EuclideanSpace ℝ (Fin 3)) :
    ⟪normalQuarter T ν, T⟫_ℝ = 0 := by
  rw [normalQuarter, inner_smul_left, inner_cross_left, mul_zero]

/-- The quarter turn of a vector is normal to the vector. -/
theorem inner_normalQuarter_right (T ν : EuclideanSpace ℝ (Fin 3)) :
    ⟪normalQuarter T ν, ν⟫_ℝ = 0 := by
  rw [normalQuarter, inner_smul_left, inner_cross_right, mul_zero]

/-- The quarter turn keeps the length of a vector normal to the axis. -/
theorem inner_normalQuarter_self {T ν : EuclideanSpace ℝ (Fin 3)} (hT : T ≠ 0)
    (h : ⟪ν, T⟫_ℝ = 0) : ⟪normalQuarter T ν, normalQuarter T ν⟫_ℝ = ⟪ν, ν⟫_ℝ := by
  have hn : ‖T‖ ≠ 0 := norm_ne_zero_iff.2 hT
  have h' : ⟪T, ν⟫_ℝ = 0 := by rw [real_inner_comm]; exact h
  rw [normalQuarter, inner_smul_left, inner_smul_right, inner_cross_cross, h',
    real_inner_self_eq_norm_sq T, RCLike.conj_to_real]
  field_simp
  ring

/-- Two quarter turns reverse a vector normal to the axis. -/
theorem normalQuarter_normalQuarter {T ν : EuclideanSpace ℝ (Fin 3)} (hT : T ≠ 0)
    (h : ⟪ν, T⟫_ℝ = 0) : normalQuarter T (normalQuarter T ν) = -ν := by
  have hn : ‖T‖ ≠ 0 := norm_ne_zero_iff.2 hT
  have h' : ⟪T, ν⟫_ℝ = 0 := by rw [real_inner_comm]; exact h
  have h1 : cross T (‖T‖⁻¹ • cross T ν) = ‖T‖⁻¹ • cross T (cross T ν) := by
    have := cross_add_smul T (cross T ν) 0 ‖T‖⁻¹ 0
    simpa using this
  rw [normalQuarter, normalQuarter, h1, cross_cross_self, h', real_inner_self_eq_norm_sq,
    zero_smul, zero_sub, smul_neg, smul_neg, smul_smul, smul_smul]
  congr 1
  have : ‖T‖⁻¹ * ‖T‖⁻¹ * ‖T‖ ^ 2 = 1 := by
    field_simp
  rw [this, one_smul]

/-- The quarter turn is linear. -/
theorem normalQuarter_add_smul (T ν μ : EuclideanSpace ℝ (Fin 3)) (a b : ℝ) :
    normalQuarter T (a • ν + b • μ) = a • normalQuarter T ν + b • normalQuarter T μ := by
  simp only [normalQuarter, cross_add_smul, smul_add, smul_smul]
  congr 1 <;> rw [mul_comm]

/-- For two vectors normal to the axis, the squares of the coordinates of the first along the
second and along its quarter turn add up to the product of the squared lengths. -/
theorem inner_sq_add_inner_normalQuarter_sq {T ν μ : EuclideanSpace ℝ (Fin 3)} (hT : T ≠ 0)
    (hν : ⟪ν, T⟫_ℝ = 0) (hμ : ⟪μ, T⟫_ℝ = 0) :
    ⟪ν, μ⟫_ℝ ^ 2 + ⟪ν, normalQuarter T μ⟫_ℝ ^ 2 = ⟪ν, ν⟫_ℝ * ⟪μ, μ⟫_ℝ := by
  have hn : ‖T‖ ≠ 0 := norm_ne_zero_iff.2 hT
  have hμ' : ⟪T, μ⟫_ℝ = 0 := by rw [real_inner_comm]; exact hμ
  have h1 : ⟪ν, normalQuarter T μ⟫_ℝ ^ 2 = ‖T‖⁻¹ ^ 2 * ⟪ν, cross T μ⟫_ℝ ^ 2 := by
    rw [normalQuarter, inner_smul_right, mul_pow]
  rw [h1, inner_cross_sq, hν, hμ', real_inner_self_eq_norm_sq T, real_inner_comm ν μ]
  field_simp
  ring

/-- The quarter turn depends smoothly on both vectors. -/
theorem contDiff_normalQuarter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} {f g : E → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ m f)
    (hg : ContDiff ℝ m g) (hne : ∀ p, f p ≠ 0) :
    ContDiff ℝ m fun p => normalQuarter (f p) (g p) :=
  ((hf.norm ℝ hne).inv fun p => norm_ne_zero_iff.2 (hne p)).smul (contDiff_cross hf hg)

/-! ### Rotations about a vector -/

/-- The vector `ν` turned by the angle `θ` about the vector `T`. -/
noncomputable def normalRot (T ν : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  Real.cos θ • ν + Real.sin θ • normalQuarter T ν

/-- Turning by the angle zero does nothing. -/
theorem normalRot_zero (T ν : EuclideanSpace ℝ (Fin 3)) : normalRot T ν 0 = ν := by
  simp [normalRot]

/-- Turning by an angle and by the angle plus full turns is the same. -/
theorem normalRot_add_int_mul (T ν : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) (k : ℤ) :
    normalRot T ν (θ + k * (2 * Real.pi)) = normalRot T ν θ := by
  rw [normalRot, normalRot, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- A turned vector normal to the axis is normal to the axis. -/
theorem inner_normalRot {T ν : EuclideanSpace ℝ (Fin 3)} (h : ⟪ν, T⟫_ℝ = 0) (θ : ℝ) :
    ⟪normalRot T ν θ, T⟫_ℝ = 0 := by
  rw [normalRot, inner_add_left, inner_smul_left, inner_smul_left, h, inner_normalQuarter_left,
    mul_zero, mul_zero, add_zero]

/-- Turning keeps the length of a vector normal to the axis. -/
theorem inner_normalRot_self {T ν : EuclideanSpace ℝ (Fin 3)} (hT : T ≠ 0) (h : ⟪ν, T⟫_ℝ = 0)
    (θ : ℝ) : ⟪normalRot T ν θ, normalRot T ν θ⟫_ℝ = ⟪ν, ν⟫_ℝ := by
  have h1 : ⟪ν, normalQuarter T ν⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_normalQuarter_right T ν
  simp only [normalRot, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, inner_normalQuarter_self hT h, h1, inner_normalQuarter_right]
  linear_combination ⟪ν, ν⟫_ℝ * Real.cos_sq_add_sin_sq θ

/-- Turning by two angles in succession is turning by their sum. -/
theorem normalRot_normalRot {T ν : EuclideanSpace ℝ (Fin 3)} (hT : T ≠ 0) (h : ⟪ν, T⟫_ℝ = 0)
    (θ θ' : ℝ) : normalRot T (normalRot T ν θ) θ' = normalRot T ν (θ + θ') := by
  simp only [normalRot, normalQuarter_add_smul, normalQuarter_normalQuarter hT h,
    Real.cos_add, Real.sin_add]
  module

/-- The inner product of a vector with a turned vector. -/
theorem inner_normalRot_right (T ν w : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    ⟪w, normalRot T ν θ⟫_ℝ =
      Real.cos θ * ⟪w, ν⟫_ℝ + Real.sin θ * ⟪w, normalQuarter T ν⟫_ℝ := by
  rw [normalRot, inner_add_right, inner_smul_right, inner_smul_right]

/-- A nonzero vector normal to the axis, turned by any angle, is not a multiple of the axis. -/
theorem normalRot_ne_smul {T ν : EuclideanSpace ℝ (Fin 3)} (hT : T ≠ 0) (h : ⟪ν, T⟫_ℝ = 0)
    (hν : ν ≠ 0) (θ c : ℝ) : normalRot T ν θ ≠ c • T := by
  intro hcon
  have h1 := inner_normalRot_self hT h θ
  have h2 := inner_normalRot h θ
  rw [hcon] at h1
  rw [hcon, inner_smul_left, RCLike.conj_to_real] at h2
  rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real] at h1
  have h3 : ⟪ν, ν⟫_ℝ = 0 := by
    rw [← h1, ← mul_assoc, mul_comm c c, mul_assoc, h2, mul_zero]
  exact hν (inner_self_eq_zero.1 h3)

/-- The inner product of the vector `cos θ • v + sin θ • cross T v` with the normal part of `v`
turned by the angle `θ` about `T`: the first vector is the turned one up to a tangential term
and a stretch of its quarter-turn part by the length of `T`. -/
theorem inner_cos_smul_add_sin_smul_cross {T : EuclideanSpace ℝ (Fin 3)} (hT : T ≠ 0)
    (v : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    ⟪Real.cos θ • v + Real.sin θ • cross T v, normalRot T (normalPart T v) θ⟫_ℝ =
      (Real.cos θ ^ 2 + ‖T‖ * Real.sin θ ^ 2) * ⟪normalPart T v, normalPart T v⟫_ℝ := by
  have hn : ‖T‖ ≠ 0 := norm_ne_zero_iff.2 hT
  have hν : ⟪normalPart T v, T⟫_ℝ = 0 := inner_normalPart hT v
  have hν' : ⟪T, normalPart T v⟫_ℝ = 0 := by rw [real_inner_comm]; exact hν
  have h1 : ⟪v, normalPart T v⟫_ℝ = ⟪normalPart T v, normalPart T v⟫_ℝ :=
    (inner_normalPart_of_inner_eq_zero hν' v).symm
  have hq : ⟪T, normalQuarter T (normalPart T v)⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact inner_normalQuarter_left _ _
  have h2 : ⟪v, normalQuarter T (normalPart T v)⟫_ℝ = 0 := by
    rw [← inner_normalPart_of_inner_eq_zero hq v, real_inner_comm]
    exact inner_normalQuarter_right _ _
  have h3 : ⟪cross T v, normalPart T v⟫_ℝ = 0 := by
    rw [← cross_normalPart]; exact inner_cross_right _ _
  have h4 : ⟪cross T v, normalQuarter T (normalPart T v)⟫_ℝ =
      ‖T‖ * ⟪normalPart T v, normalPart T v⟫_ℝ := by
    rw [← cross_normalPart, normalQuarter, inner_smul_right, inner_cross_cross, hν',
      real_inner_self_eq_norm_sq T]
    field_simp
    ring
  rw [inner_normalRot_right, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
    inner_smul_left, inner_smul_left, h1, h2, h3, h4]
  simp only [RCLike.conj_to_real]
  ring

/-- The vector `cos θ • v + sin θ • cross T v` has a positive inner product with the normal part
of `v` turned by the angle `θ` about `T`, when `v` is not a multiple of `T`. -/
theorem inner_cos_smul_add_sin_smul_cross_pos {T v : EuclideanSpace ℝ (Fin 3)} (hT : T ≠ 0)
    (hv : ∀ c : ℝ, v ≠ c • T) (θ : ℝ) :
    0 < ⟪Real.cos θ • v + Real.sin θ • cross T v, normalRot T (normalPart T v) θ⟫_ℝ := by
  rw [inner_cos_smul_add_sin_smul_cross hT]
  have hn : 0 < ‖T‖ := norm_pos_iff.2 hT
  have h1 : 0 < ⟪normalPart T v, normalPart T v⟫_ℝ :=
    real_inner_self_pos.2 (normalPart_ne_zero hv)
  have h2 : 0 < Real.cos θ ^ 2 + ‖T‖ * Real.sin θ ^ 2 := by
    rcases eq_or_ne (Real.sin θ) 0 with hs | hs
    · have := Real.cos_sq_add_sin_sq θ
      rw [hs] at this ⊢
      nlinarith
    · have : 0 < ‖T‖ * Real.sin θ ^ 2 := mul_pos hn (by positivity)
      positivity
  exact mul_pos h2 h1

/-- The turned vector depends smoothly on the axis, the vector and the angle. -/
theorem contDiff_normalRot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} {f g : E → EuclideanSpace ℝ (Fin 3)} {θ : E → ℝ} (hf : ContDiff ℝ m f)
    (hg : ContDiff ℝ m g) (hθ : ContDiff ℝ m θ) (hne : ∀ p, f p ≠ 0) :
    ContDiff ℝ m fun p => normalRot (f p) (g p) (θ p) :=
  ((Real.contDiff_cos.of_le le_top).comp hθ |>.smul hg).add
    ((Real.contDiff_sin.of_le le_top).comp hθ |>.smul (contDiff_normalQuarter hf hg hne))

end Knot


end

section

/-
Twisting the field of a framed link in three-space.
-/

/-!
# Twists of a framed link

The field of a framed link in three-space can be turned about the link: at every point the
normal part of the field is rotated, in the plane normal to the link, by an angle that depends
on the point.  If the angle advances by `k` full turns along a component, the result is the
framed link with `k` more twists on that component.

## Main definitions

* `Knot.FramedLink.turnedField K φ`: the normal part of the field of `K` turned by the angles
  `φ`, and `Knot.FramedLink.turn K φ`: the framed link with this field.
* `Knot.FramedLink.twist K k`: the framed link `K` with `k i` more full twists on the component
  `i`; the angle at the parameter `t` is `k i * t`.

## Main results

* `Knot.FramedLink.twist_twist`: twists add up.
* `Knot.FramedLink.isotopic_twist_zero`: no twist gives an isotopic framed link.
* `Knot.FramedLink.isotopic_turn_turn`: two angle functions with the same advances give isotopic
  framed links.
* `Knot.FramedLink.isotopic_turn_of_inner_pos`: a field that has a positive inner product with a
  turned field is isotopic to it.
* `Knot.FramedLink.exists_isotopic_twist`: two framed links on the same link differ by twists.
* `Knot.FramedLink.isotopic_twist_of_framing_eq`: the field `cos φ • v + sin φ • cross T v`, for
  angles `φ` that advance by `k` turns, gives the framed link with `k` more twists.
* `Knot.FramedLink.IsotopicB.twist`: twisting is compatible with isotopy of framed links.
-/

open scoped Manifold ContDiff InnerProductSpace

namespace Knot

namespace FramedLink

variable {n : ℕ}

/-- The field of the framed link `K` with its normal part turned about the link by the angle
`φ i t` at the point of parameter `t` of the component `i`. -/
noncomputable def turnedField (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) (φ : Fin n → ℝ → ℝ)
    (i : Fin n) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  normalRot (deriv (K.toFun i) t) (normalPart (deriv (K.toFun i) t) (K.framing i t)) (φ i t)

section Basic

variable (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) (φ : Fin n → ℝ → ℝ)

/-- The velocity of a framed link vanishes nowhere. -/
theorem deriv_toFun_ne_zero (i : Fin n) (t : ℝ) : deriv (K.toFun i) t ≠ 0 :=
  K.toLink.deriv_ne_zero i t

/-- The normal part of the field of a framed link is normal to the link. -/
theorem inner_normalPart_framing (i : Fin n) (t : ℝ) :
    ⟪normalPart (deriv (K.toFun i) t) (K.framing i t), deriv (K.toFun i) t⟫_ℝ = 0 :=
  inner_normalPart (K.deriv_toFun_ne_zero i t) _

/-- The normal part of the field of a framed link vanishes nowhere. -/
theorem normalPart_framing_ne_zero (i : Fin n) (t : ℝ) :
    normalPart (deriv (K.toFun i) t) (K.framing i t) ≠ 0 :=
  normalPart_ne_zero (K.not_tangent i t)

/-- A turned field is normal to the link. -/
theorem inner_turnedField_deriv (i : Fin n) (t : ℝ) :
    ⟪turnedField K φ i t, deriv (K.toFun i) t⟫_ℝ = 0 :=
  inner_normalRot (K.inner_normalPart_framing i t) _

/-- A turned field is nowhere tangent to the link. -/
theorem turnedField_ne_smul (i : Fin n) (t c : ℝ) :
    turnedField K φ i t ≠ c • deriv (K.toFun i) t :=
  normalRot_ne_smul (K.deriv_toFun_ne_zero i t) (K.inner_normalPart_framing i t)
    (K.normalPart_framing_ne_zero i t) _ c

/-- A turned field has positive squared length. -/
theorem inner_turnedField_self_pos (i : Fin n) (t : ℝ) :
    0 < ⟪turnedField K φ i t, turnedField K φ i t⟫_ℝ := by
  refine real_inner_self_pos.2 fun h => ?_
  have := turnedField_ne_smul K φ i t 0
  rw [zero_smul] at this
  exact this h

/-- The velocity of a component of a framed link is smooth. -/
theorem contDiff_deriv_toFun (i : Fin n) : ContDiff ℝ ∞ (deriv (K.toFun i)) :=
  (contDiff_infty_iff_deriv.1 (K.toLink.contDiff i)).2

/-- The velocity of a component of a framed link is periodic. -/
theorem periodic_deriv_toFun (i : Fin n) : Function.Periodic (deriv (K.toFun i)) (2 * Real.pi) :=
  Link.deriv_periodic_of_periodic (K.toLink.periodic i)

/-- The normal part of the field of a framed link is smooth. -/
theorem contDiff_normalPart_framing (i : Fin n) :
    ContDiff ℝ ∞ fun t => normalPart (deriv (K.toFun i) t) (K.framing i t) :=
  contDiff_normalPart (K.contDiff_deriv_toFun i) (K.contDiff_framing i)
    (K.deriv_toFun_ne_zero i)

variable {φ}

/-- A field turned by smooth angles is smooth. -/
theorem contDiff_turnedField (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (i : Fin n) :
    ContDiff ℝ ∞ (turnedField K φ i) :=
  contDiff_normalRot (K.contDiff_deriv_toFun i) (K.contDiff_normalPart_framing i) (hφ i)
    (K.deriv_toFun_ne_zero i)

/-- A field turned by angles that advance by full turns over a period is periodic. -/
theorem periodic_turnedField
    (hper : ∀ i, ∃ k : ℤ, ∀ t, φ i (t + 2 * Real.pi) = φ i t + k * (2 * Real.pi)) (i : Fin n) :
    Function.Periodic (turnedField K φ i) (2 * Real.pi) := by
  intro t
  obtain ⟨k, hk⟩ := hper i
  unfold turnedField
  rw [hk t, normalRot_add_int_mul, K.periodic_deriv_toFun i t, K.periodic_framing i t]

end Basic

/-- The framed link `K` with its field turned about the link by the angles `φ`, which are smooth
and advance by full turns over a period. -/
noncomputable def turn (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) (φ : Fin n → ℝ → ℝ)
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hper : ∀ i, ∃ k : ℤ, ∀ t, φ i (t + 2 * Real.pi) = φ i t + k * (2 * Real.pi)) :
    FramedLink (EuclideanSpace ℝ (Fin 3)) n :=
  withFraming K.toLink (turnedField K φ) (K.contDiff_turnedField hφ)
    (K.periodic_turnedField hper) (K.turnedField_ne_smul φ)

/-- The framed link `K` with `k i` more full twists on the component `i`: the field is turned
about the link by the angle `k i * t` at the parameter `t`. -/
noncomputable def twist (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) (k : Fin n → ℤ) :
    FramedLink (EuclideanSpace ℝ (Fin 3)) n :=
  K.turn (fun i t => k i * t) (fun _ => contDiff_const.mul contDiff_id)
    (fun i => ⟨k i, fun t => by ring⟩)

section Lemmas

variable (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n)

/-- Turning the field does not change the link. -/
theorem turn_toLink (φ : Fin n → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hper : ∀ i, ∃ k : ℤ, ∀ t, φ i (t + 2 * Real.pi) = φ i t + k * (2 * Real.pi)) :
    (K.turn φ hφ hper).toLink = K.toLink := rfl

/-- The field of a turned framed link. -/
theorem turn_framing (φ : Fin n → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hper : ∀ i, ∃ k : ℤ, ∀ t, φ i (t + 2 * Real.pi) = φ i t + k * (2 * Real.pi)) :
    (K.turn φ hφ hper).framing = turnedField K φ := rfl

/-- Twisting does not change the link. -/
theorem twist_toLink (k : Fin n → ℤ) : (K.twist k).toLink = K.toLink := rfl

/-- The field of a twisted framed link. -/
theorem twist_framing (k : Fin n → ℤ) :
    (K.twist k).framing = turnedField K fun i t => k i * t := rfl

/-- **Twists add up.** -/
theorem twist_twist (k k' : Fin n → ℤ) : (K.twist k).twist k' = K.twist (k + k') := by
  refine ext' (fun i t => rfl) fun i t => ?_
  have h1 : ((K.twist k).twist k').framing i t =
      normalRot (deriv (K.toFun i) t)
        (normalPart (deriv (K.toFun i) t) (turnedField K (fun i t => k i * t) i t))
        (k' i * t) := rfl
  rw [h1, normalPart_of_inner_eq_zero (K.inner_turnedField_deriv _ i t), twist_framing]
  unfold turnedField
  rw [normalRot_normalRot (K.deriv_toFun_ne_zero i t) (K.inner_normalPart_framing i t)]
  congr 1
  simp only [Pi.add_apply]
  push_cast
  ring

/-- **A twist by zero turns does nothing up to isotopy**: it replaces the field by its normal
part. -/
theorem isotopic_twist_zero : K.IsotopicB (K.twist 0) := by
  refine isotopic_add_tangent K _ (fun i t => rfl)
    (fun i t => -(⟪K.framing i t, deriv (K.toFun i) t⟫_ℝ /
      ⟪deriv (K.toFun i) t, deriv (K.toFun i) t⟫_ℝ)) fun i t => ?_
  rw [twist_framing]
  simp only [turnedField, Pi.zero_apply, Int.cast_zero, zero_mul, normalRot_zero, normalPart,
    neg_smul, sub_eq_add_neg]

/-- **A field with a positive inner product with a turned field.**  A framed link `K₁` on the
link of `K` whose field has everywhere a positive inner product with the field of `K` turned by
the angles `φ` is isotopic to `K` turned by `φ`. -/
theorem isotopic_turn_of_inner_pos (K₁ : FramedLink (EuclideanSpace ℝ (Fin 3)) n)
    (hL : ∀ i t, K₁.toFun i t = K.toFun i t) {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hper : ∀ i, ∃ k : ℤ, ∀ t, φ i (t + 2 * Real.pi) = φ i t + k * (2 * Real.pi))
    (hpos : ∀ i t, 0 < ⟪K₁.framing i t, turnedField K φ i t⟫_ℝ) :
    K₁.IsotopicB (K.turn φ hφ hper) := by
  refine isotopic_of_framing_segment K₁ _ hL fun u hu i t c hcon => ?_
  have hfun : K₁.toFun i = K.toFun i := funext (hL i)
  rw [hfun, turn_framing] at hcon
  have h1 := congrArg (fun x => ⟪x, turnedField K φ i t⟫_ℝ) hcon
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real] at h1
  rw [real_inner_comm (turnedField K φ i t) (deriv (K.toFun i) t),
    K.inner_turnedField_deriv φ i t, mul_zero] at h1
  have ha := hpos i t
  have hb := K.inner_turnedField_self_pos φ i t
  have e1 : 0 ≤ (1 - u) * ⟪K₁.framing i t, turnedField K φ i t⟫_ℝ :=
    mul_nonneg (by linarith [hu.2]) ha.le
  have e2 : 0 ≤ u * ⟪turnedField K φ i t, turnedField K φ i t⟫_ℝ := mul_nonneg hu.1 hb.le
  rcases le_or_gt u (1 / 2) with h | h
  · have : 0 < (1 - u) * ⟪K₁.framing i t, turnedField K φ i t⟫_ℝ := mul_pos (by linarith) ha
    linarith
  · have : 0 < u * ⟪turnedField K φ i t, turnedField K φ i t⟫_ℝ := mul_pos (by linarith) hb
    linarith

/-- **Angle functions with the same advances.**  Turning the field of a framed link by two
families of angles that advance by the same numbers of full turns over a period gives isotopic
framed links. -/
theorem isotopic_turn_turn {φ₁ φ₂ : Fin n → ℝ → ℝ} (hφ₁ : ∀ i, ContDiff ℝ ∞ (φ₁ i))
    (hφ₂ : ∀ i, ContDiff ℝ ∞ (φ₂ i))
    (hper₁ : ∀ i, ∃ k : ℤ, ∀ t, φ₁ i (t + 2 * Real.pi) = φ₁ i t + k * (2 * Real.pi))
    (hper₂ : ∀ i, ∃ k : ℤ, ∀ t, φ₂ i (t + 2 * Real.pi) = φ₂ i t + k * (2 * Real.pi))
    (k : Fin n → ℤ) (h₁ : ∀ i t, φ₁ i (t + 2 * Real.pi) = φ₁ i t + k i * (2 * Real.pi))
    (h₂ : ∀ i t, φ₂ i (t + 2 * Real.pi) = φ₂ i t + k i * (2 * Real.pi)) :
    (K.turn φ₁ hφ₁ hper₁).IsotopicB (K.turn φ₂ hφ₂ hper₂) := by
  refine isotopic_of_framing_family _ _ (fun i t => rfl)
    (fun u i t => turnedField K (fun i t => (1 - u) * φ₁ i t + u * φ₂ i t) i t) (fun i => ?_)
    (fun u _ i => ?_) (fun u _ i t c => K.turnedField_ne_smul _ i t c) (fun i t => ?_)
    (fun i t => ?_)
  · exact contDiff_normalRot ((K.contDiff_deriv_toFun i).comp contDiff_snd)
      ((K.contDiff_normalPart_framing i).comp contDiff_snd)
      (((contDiff_const.sub contDiff_fst).mul ((hφ₁ i).comp contDiff_snd)).add
        (contDiff_fst.mul ((hφ₂ i).comp contDiff_snd)))
      (fun p => K.deriv_toFun_ne_zero i p.2)
  · refine K.periodic_turnedField (fun i => ⟨k i, fun t => ?_⟩) i
    rw [h₁, h₂]
    ring
  · rw [turn_framing]
    simp [turnedField]
  · rw [turn_framing]
    simp [turnedField]

/-- **Two framed links on the same link differ by twists.**  If the framed links `K` and `K'`
have the same curves, then `K` is isotopic to `K'` with `k i` more twists on the component `i`,
for suitable integers `k i`. -/
theorem exists_isotopic_twist (K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n)
    (hL : ∀ i t, K.toFun i t = K'.toFun i t) : ∃ k : Fin n → ℤ, K.IsotopicB (K'.twist k) := by
  have hcomp : ∀ i, ∃ (φ : ℝ → ℝ) (k : ℤ), ContDiff ℝ ∞ φ ∧
      (∀ t, φ (t + 2 * Real.pi) = φ t + k * (2 * Real.pi)) ∧
      ∀ t, 0 < ⟪K.framing i t, normalRot (deriv (K'.toFun i) t)
        (normalPart (deriv (K'.toFun i) t) (K'.framing i t)) (φ t)⟫_ℝ := by
    intro i
    have hfun : K.toFun i = K'.toFun i := funext (hL i)
    -- the coordinates of the field of `K` in the normal frame of `K'`
    have ha : ContDiff ℝ ∞ fun t =>
        ⟪K.framing i t, normalPart (deriv (K'.toFun i) t) (K'.framing i t)⟫_ℝ :=
      (K.contDiff_framing i).inner ℝ (K'.contDiff_normalPart_framing i)
    have hb : ContDiff ℝ ∞ fun t => ⟪K.framing i t, normalQuarter (deriv (K'.toFun i) t)
        (normalPart (deriv (K'.toFun i) t) (K'.framing i t))⟫_ℝ :=
      (K.contDiff_framing i).inner ℝ (contDiff_normalQuarter (K'.contDiff_deriv_toFun i)
        (K'.contDiff_normalPart_framing i) (K'.deriv_toFun_ne_zero i))
    have hap : Function.Periodic (fun t =>
        ⟪K.framing i t, normalPart (deriv (K'.toFun i) t) (K'.framing i t)⟫_ℝ)
        (2 * Real.pi) := by
      intro t
      simp only [K.periodic_framing i t, K'.periodic_framing i t, K'.periodic_deriv_toFun i t]
    have hbp : Function.Periodic (fun t => ⟪K.framing i t,
        normalQuarter (deriv (K'.toFun i) t)
          (normalPart (deriv (K'.toFun i) t) (K'.framing i t))⟫_ℝ) (2 * Real.pi) := by
      intro t
      simp only [K.periodic_framing i t, K'.periodic_framing i t, K'.periodic_deriv_toFun i t]
    have hN : ∀ t, 0 <
        ⟪K.framing i t, normalPart (deriv (K'.toFun i) t) (K'.framing i t)⟫_ℝ ^ 2 +
          ⟪K.framing i t, normalQuarter (deriv (K'.toFun i) t)
            (normalPart (deriv (K'.toFun i) t) (K'.framing i t))⟫_ℝ ^ 2 := by
      intro t
      have hT := K'.deriv_toFun_ne_zero i t
      have hν' := K'.inner_normalPart_framing i t
      have hν'T : ⟪deriv (K'.toFun i) t,
          normalPart (deriv (K'.toFun i) t) (K'.framing i t)⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact hν'
      have hJT : ⟪deriv (K'.toFun i) t, normalQuarter (deriv (K'.toFun i) t)
          (normalPart (deriv (K'.toFun i) t) (K'.framing i t))⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact inner_normalQuarter_left _ _
      have hν : ⟪normalPart (deriv (K'.toFun i) t) (K.framing i t),
          deriv (K'.toFun i) t⟫_ℝ = 0 := inner_normalPart hT _
      have hν0 : normalPart (deriv (K'.toFun i) t) (K.framing i t) ≠ 0 := by
        refine normalPart_ne_zero fun c => ?_
        rw [← hfun]
        exact K.not_tangent i t c
      rw [← inner_normalPart_of_inner_eq_zero hν'T (K.framing i t),
        ← inner_normalPart_of_inner_eq_zero hJT (K.framing i t),
        inner_sq_add_inner_normalQuarter_sq hT hν hν']
      exact mul_pos (real_inner_self_pos.2 hν0)
        (real_inner_self_pos.2 (K'.normalPart_framing_ne_zero i t))
    obtain ⟨Θ, k, hΘ, hΘper, hpolar⟩ := Link.AngularForm.exists_polar_angle ha hb hap hbp hN
    refine ⟨Θ, k, hΘ, hΘper, fun t => ?_⟩
    obtain ⟨h1, h2⟩ := hpolar t
    rw [inner_normalRot_right]
    have hr := Real.sqrt_pos.2 (hN t)
    have hcs := Real.cos_sq_add_sin_sq (Θ t)
    have key : ∀ A B c s r : ℝ, A = r * c → B = r * s → c ^ 2 + s ^ 2 = 1 → 0 < r →
        0 < c * A + s * B := by
      intro A B c s r hA hB hcs hr
      have h3 : c * (r * c) + s * (r * s) = r * (c ^ 2 + s ^ 2) := by ring
      rw [hA, hB, h3, hcs, mul_one]
      exact hr
    exact key _ _ _ _ _ h1 h2 hcs hr
  choose φ k hφ hφper hpos using hcomp
  refine ⟨k, ?_⟩
  have h1 : K.IsotopicB (K'.turn φ hφ fun i => ⟨k i, hφper i⟩) :=
    isotopic_turn_of_inner_pos K' K hL hφ _ hpos
  exact h1.trans (K'.isotopic_turn_turn hφ _ _ _ k hφper fun i t => by ring)

/-- **Turning the field without normalising.**  Let `K₁` be a framed link on the curves of `K`
whose field is `cos φ • v + sin φ • cross T v`, where `v` is the field of `K`, `T` the velocity
of the link and the smooth angles `φ` advance by `k i` full turns along the component `i`.  Then
`K₁` is isotopic to `K` with `k i` more twists on the component `i`. -/
theorem isotopic_twist_of_framing_eq (K₁ : FramedLink (EuclideanSpace ℝ (Fin 3)) n)
    (hL : ∀ i t, K₁.toFun i t = K.toFun i t) {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (k : Fin n → ℤ)
    (hk : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + k i * (2 * Real.pi))
    (hW : ∀ i t, K₁.framing i t = Real.cos (φ i t) • K.framing i t +
      Real.sin (φ i t) • cross (deriv (K.toFun i) t) (K.framing i t)) :
    K₁.IsotopicB (K.twist k) := by
  have h1 : K₁.IsotopicB (K.turn φ hφ fun i => ⟨k i, hk i⟩) :=
    isotopic_turn_of_inner_pos K K₁ hL hφ _ fun i t => by
      rw [hW]
      exact inner_cos_smul_add_sin_smul_cross_pos (K.deriv_toFun_ne_zero i t)
        (K.not_tangent i t) _
  exact h1.trans (K.isotopic_turn_turn hφ _ _ _ k hk fun i t => by ring)

end Lemmas

/-- **Twisting is compatible with isotopy**: isotopic framed links stay isotopic when the same
twists are added to both. -/
theorem IsotopicB.twist {K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n} (h : K.IsotopicB K')
    (k : Fin n → ℤ) : (K.twist k).IsotopicB (K'.twist k) := by
  obtain ⟨G, hG, hGv, rfl, rfl⟩ := h
  refine ⟨fun u => (G u).twist k, hG, fun i => ?_, rfl, rfl⟩
  have hT : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv ((G p.1).toFun i) p.2 :=
    contDiff_deriv_slice (Γ := fun u t => (G u).toFun i t) (hG i)
  have hne : ∀ p : ℝ × ℝ, deriv ((G p.1).toFun i) p.2 ≠ 0 := fun p =>
    (G p.1).deriv_toFun_ne_zero i p.2
  exact contDiff_normalRot hT (contDiff_normalPart hT (hGv i) hne)
    (contDiff_const.mul contDiff_snd) hne

end FramedLink

end Knot


end

section

/-
A framing is carried along an isotopy of links.
-/

/-!
# Carrying a framing along an isotopy

An isotopy of links carries every framing of the first link to a framing of the last one: if a
framed link `K` has underlying link `L`, and `L` is isotopic to `L'`, then some framed link with
underlying link `L'` is isotopic to `K` as a framed link.

The isotopy is cut into short steps.  At the beginning of a step the field is replaced by its
component normal to the link, and during the step the curves move while this field stays fixed:
a nonzero vector normal to a velocity is not a multiple of any vector that has a positive inner
product with that velocity, and over a short step the velocities of the moving curves keep a
positive inner product with the velocities at the beginning of the step.

## Main results

* `Knot.FramedLink.exists_isotopic_of_link_isotopic`: the statement above.
-/

open scoped Manifold ContDiff InnerProductSpace

namespace Knot

namespace FramedLink

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

/-- Two vectors have a positive inner product as soon as their distance is less than a lower
bound for the norm of the first. -/
theorem inner_pos_of_norm_sub_lt {x y : F} {c : ℝ} (hx : c ≤ ‖x‖) (hxy : ‖x - y‖ < c) :
    0 < ⟪x, y⟫_ℝ := by
  have hc : 0 < c := lt_of_le_of_lt (norm_nonneg _) hxy
  have h1 : ⟪x, y⟫_ℝ = ‖x‖ ^ 2 - ⟪x, x - y⟫_ℝ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
    ring
  have h2 : ⟪x, x - y⟫_ℝ ≤ ‖x‖ * ‖x - y‖ := real_inner_le_norm x (x - y)
  have h3 : ‖x‖ * ‖x - y‖ < ‖x‖ * ‖x‖ :=
    mul_lt_mul_of_pos_left (hxy.trans_le hx) (hc.trans_le hx)
  rw [h1]
  nlinarith

/-- Along a smooth family of links the velocities at nearby parameters of the family have a
positive inner product, uniformly over the parameters of the unit interval: the unit interval
can be cut into `M` steps such that this holds whenever two parameters lie in a common step. -/
theorem exists_steps_inner_deriv_pos (G : ℝ → Link 𝓘(ℝ, F) F n)
    (hG : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2) :
    ∃ M : ℕ, 0 < M ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ u' ∈ Set.Icc (0 : ℝ) 1, |u - u'| ≤ 1 / M →
      ∀ i t, 0 < ⟪deriv (G u i) t, deriv (G u' i) t⟫_ℝ := by
  have hπ : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hcomp : ∀ i : Fin n, ∃ Mi : ℕ, 0 < Mi ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ u' ∈ Set.Icc (0 : ℝ) 1, |u - u'| ≤ 1 / Mi →
        ∀ t, 0 < ⟪deriv (G u i) t, deriv (G u' i) t⟫_ℝ := by
    intro i
    have hT : Continuous fun p : ℝ × ℝ => deriv (G p.1 i) p.2 :=
      continuous_deriv_slice (Γ := fun u t => G u i t) ((hG i).of_le (by simp))
    have hS : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      isCompact_Icc.prod isCompact_Icc
    have hne : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
      ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, hπ.le⟩⟩
    obtain ⟨p₀, -, hmin⟩ := hS.exists_isMinOn hne hT.norm.continuousOn
    have hc : 0 < ‖deriv (G p₀.1 i) p₀.2‖ := norm_pos_iff.2 ((G p₀.1).deriv_ne_zero i p₀.2)
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1
      (hS.uniformContinuousOn_of_continuous hT.continuousOn) _ hc
    obtain ⟨Mi, hMi⟩ := exists_nat_one_div_lt hδ
    refine ⟨Mi + 1, Nat.succ_pos _, fun u hu u' hu' huu' t => ?_⟩
    have hper : Function.Periodic
        (fun t => ⟪deriv (G u i) t, deriv (G u' i) t⟫_ℝ) (2 * Real.pi) := by
      intro t
      simp only [Link.deriv_periodic_of_periodic ((G u).periodic i) t,
        Link.deriv_periodic_of_periodic ((G u').periodic i) t]
    obtain ⟨t₀, ht₀, hval⟩ := hper.exists_mem_Ico₀ hπ t
    rw [hval]
    have hmem : (u, t₀) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨hu, ht₀.1, ht₀.2.le⟩
    have hmem' : (u', t₀) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨hu', ht₀.1, ht₀.2.le⟩
    have hdist : dist (u, t₀) (u', t₀) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
      have : (1 : ℝ) / ((Mi + 1 : ℕ) : ℝ) = 1 / ((Mi : ℝ) + 1) := by push_cast; rfl
      rw [this] at huu'
      exact huu'.trans_lt hMi
    have hclose := huc (u, t₀) hmem (u', t₀) hmem' hdist
    rw [dist_eq_norm] at hclose
    exact inner_pos_of_norm_sub_lt (hmin hmem) hclose
  choose Mi hMi0 hMi using hcomp
  refine ⟨∑ i, Mi i + 1, Nat.succ_pos _, fun u hu u' hu' huu' i t => ?_⟩
  refine hMi i u hu u' hu' (huu'.trans ?_) t
  have hle : Mi i ≤ ∑ j, Mi j + 1 :=
    (Finset.single_le_sum (fun j _ => Nat.zero_le (Mi j)) (Finset.mem_univ i)).trans
      (Nat.le_succ _)
  have h1 : (0 : ℝ) < Mi i := by exact_mod_cast hMi0 i
  exact one_div_le_one_div_of_le h1 (by exact_mod_cast hle)

/-- One step of the transport of a framing.  Let `G u` be a smooth family of links such that the
velocities of the links between `G a` and `G b` have positive inner products with those of
`G a`.  Then every framed link on `G a` is isotopic to a framed link on `G b`. -/
theorem exists_isotopic_step (G : ℝ → Link 𝓘(ℝ, F) F n)
    (hG : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2) {a b : ℝ}
    (hpos : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i t,
      0 < ⟪deriv (G (a + s * (b - a)) i) t, deriv (G a i) t⟫_ℝ)
    (K : FramedLink F n) (hK : K.toLink = G a) :
    ∃ K' : FramedLink F n, K'.toLink = G b ∧ K.IsotopicB K' := by
  have hKfun : ∀ i, K.toFun i = G a i := fun i => by rw [← hK]
  have hT : ∀ i, ContDiff ℝ ∞ (deriv (G a i)) := fun i =>
    (contDiff_infty_iff_deriv.1 ((G a).contDiff i)).2
  have hTne : ∀ i t, ⟪deriv (G a i) t, deriv (G a i) t⟫_ℝ ≠ 0 := fun i t =>
    inner_self_ne_zero.2 ((G a).deriv_ne_zero i t)
  have hTper : ∀ i, Function.Periodic (deriv (G a i)) (2 * Real.pi) := fun i =>
    Link.deriv_periodic_of_periodic ((G a).periodic i)
  -- the coefficient of the tangent part of the field, and the normal part
  obtain ⟨c, hc⟩ : ∃ c : Fin n → ℝ → ℝ, c = fun i t =>
      ⟪K.framing i t, deriv (G a i) t⟫_ℝ / ⟪deriv (G a i) t, deriv (G a i) t⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin n → ℝ → F, w = fun i t =>
      K.framing i t - c i t • deriv (G a i) t := ⟨_, rfl⟩
  have hcsmooth : ∀ i, ContDiff ℝ ∞ (c i) := fun i => by
    rw [hc]
    exact ((K.contDiff_framing i).inner ℝ (hT i)).div ((hT i).inner ℝ (hT i)) (hTne i)
  have hwsmooth : ∀ i, ContDiff ℝ ∞ (w i) := fun i => by
    rw [hw]
    exact (K.contDiff_framing i).sub ((hcsmooth i).smul (hT i))
  have hwper : ∀ i, Function.Periodic (w i) (2 * Real.pi) := fun i t => by
    simp only [hw, hc, K.periodic_framing i t, hTper i t]
  have horth : ∀ i t, ⟪w i t, deriv (G a i) t⟫_ℝ = 0 := fun i t => by
    simp only [hw, hc, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    rw [div_mul_cancel₀ _ (hTne i t), sub_self]
  have hwne : ∀ i t, w i t ≠ 0 := fun i t h0 => by
    apply K.not_tangent i t (c i t)
    rw [hKfun i]
    have h1 : K.framing i t - c i t • deriv (G a i) t = 0 := by
      have h2 := h0
      rw [hw] at h2
      exact h2
    exact sub_eq_zero.1 h1
  have hnt : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i t (c' : ℝ),
      w i t ≠ c' • deriv (G (a + s * (b - a)) i) t := by
    intro s hs i t c' hcon
    have h1 := horth i t
    rw [hcon, inner_smul_left, RCLike.conj_to_real] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · rw [h2, zero_smul] at hcon
      exact hwne i t hcon
    · exact (hpos s hs i t).ne' h2
  have hnt0 : ∀ i t (c' : ℝ), w i t ≠ c' • deriv ((G a).toFun i) t := fun i t c' => by
    have h := hnt 0 ⟨le_rfl, zero_le_one⟩ i t c'
    rwa [zero_mul, add_zero] at h
  have hnt1 : ∀ i t (c' : ℝ), w i t ≠ c' • deriv ((G b).toFun i) t := fun i t c' => by
    have h := hnt 1 ⟨zero_le_one, le_rfl⟩ i t c'
    rwa [one_mul, add_sub_cancel] at h
  have hiso₁ : K.IsotopicB (withFraming (G a) w hwsmooth hwper hnt0) := by
    refine isotopic_add_tangent K _ (fun i t => by rw [hKfun i]; rfl) (fun i t => -c i t)
      (fun i t => ?_)
    rw [hKfun i, withFraming_framing, neg_smul, ← sub_eq_add_neg]
    exact congrFun (congrFun hw i) t
  have hiso₂ : (withFraming (G a) w hwsmooth hwper hnt0).IsotopicB
      (withFraming (G b) w hwsmooth hwper hnt1) := by
    refine isotopic_of_family _ _ (fun s i t => G (a + s * (b - a)) i t) (fun _ i t => w i t)
      (fun i => (hG i).comp ((contDiff_const.add (contDiff_fst.mul contDiff_const)).prodMk
        contDiff_snd))
      (fun i => (hwsmooth i).comp contDiff_snd) (fun s _ i => (G _).periodic i)
      (fun s _ i t => (G _).deriv_ne_zero i t) (fun s _ i j s' t h => (G _).injective h)
      (fun _ _ i => hwper i) hnt (fun i t => ?_) (fun i t => rfl) (fun i t => ?_)
      (fun i t => rfl)
    · simp only [zero_mul, add_zero]
      rfl
    · simp only [one_mul, add_sub_cancel]
      rfl
  exact ⟨withFraming (G b) w hwsmooth hwper hnt1, rfl, hiso₁.trans hiso₂⟩

/-- **A framing is carried along an isotopy of links.**  If the link under the framed link `K` is
isotopic to the link `L'`, then some framed link on `L'` is isotopic to `K` as a framed link. -/
theorem exists_isotopic_of_link_isotopic (K : FramedLink F n) {L' : Link 𝓘(ℝ, F) F n}
    (h : K.toLink.IsotopicB L') : ∃ K' : FramedLink F n, K'.toLink = L' ∧ K.IsotopicB K' := by
  obtain ⟨G, hG, hG0, hG1⟩ := h
  have hG' : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2 := fun i =>
    Link.contMDiff_prod_iff_contDiff.1 (hG i)
  obtain ⟨M, hM, hpos⟩ := exists_steps_inner_deriv_pos G hG'
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have key : ∀ k : ℕ, k ≤ M →
      ∃ Kk : FramedLink F n, Kk.toLink = G ((k : ℝ) / M) ∧ K.IsotopicB Kk := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨K, by simp [hG0], IsotopicB.refl K⟩
    | succ k ih =>
      intro hk
      obtain ⟨Kk, hKk, hiso⟩ := ih (Nat.le_of_succ_le hk)
      have hkM : ((k : ℝ) + 1) / M ≤ 1 := by
        rw [div_le_one hMr]
        exact_mod_cast hk
      have hk0 : (0 : ℝ) ≤ (k : ℝ) / M := by positivity
      have hstep : ((k + 1 : ℕ) : ℝ) / M - (k : ℝ) / M = 1 / M := by
        push_cast
        ring
      have hposk : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i t,
          0 < ⟪deriv (G ((k : ℝ) / M + s * (((k + 1 : ℕ) : ℝ) / M - (k : ℝ) / M)) i) t,
            deriv (G ((k : ℝ) / M) i) t⟫_ℝ := by
        intro s hs i t
        rw [hstep]
        have hs1 : s * (1 / (M : ℝ)) ≤ 1 / M := by
          have := mul_le_mul_of_nonneg_right hs.2 (by positivity : (0 : ℝ) ≤ 1 / M)
          linarith
        have hs0 : 0 ≤ s * (1 / (M : ℝ)) := mul_nonneg hs.1 (by positivity)
        have hle : (k : ℝ) / M + 1 / M ≤ 1 := by
          have : (k : ℝ) / M + 1 / M = ((k : ℝ) + 1) / M := by ring
          rw [this]
          exact hkM
        refine hpos _ ⟨by linarith, by linarith⟩ _ ⟨hk0, by linarith⟩ ?_ i t
        have : (k : ℝ) / M + s * (1 / M) - (k : ℝ) / M = s * (1 / M) := by ring
        rw [this, abs_of_nonneg hs0]
        exact hs1
      obtain ⟨K', hK', hiso'⟩ := exists_isotopic_step G hG' hposk Kk hKk
      exact ⟨K', hK', hiso.trans hiso'⟩
  obtain ⟨K', hK', hiso⟩ := key M le_rfl
  refine ⟨K', ?_, hiso⟩
  rw [hK', div_self hMr.ne', hG1]

end FramedLink

end Knot


end
