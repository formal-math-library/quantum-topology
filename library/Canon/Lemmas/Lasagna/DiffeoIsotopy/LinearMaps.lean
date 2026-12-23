/-
Explicit linear maps of space: mirrors, turns about the vertical axis, maps that fix that axis.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Linear maps of space for the linearisation of motions

* `Lasagna.vecMirror u`: the reflection across the plane orthogonal to `u`.
* `Lasagna.axisSwing q v`: a smooth multiple of a rotation that carries the unit vector `q` to
  `v`, for `v` off the ray of `-q`, with its inverse `Lasagna.axisSwingInv`.
* `Lasagna.blockMap u w`: the map `x ↦ x₀ u + x₁ w + x₂ e₂`.
* `Lasagna.axisTurn θ`: the turn about the vertical axis by `θ`.
-/

open scoped RealInnerProductSpace ContDiff
open Real Function

noncomputable section

namespace Lasagna

/-- The unit vector along the vertical axis. -/
def axisVec : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1

@[simp] theorem norm_axisVec : ‖axisVec‖ = 1 := by simp [axisVec]

/-- The reflection across the plane orthogonal to `u`. -/
def vecMirror (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearMap.id ℝ _ - (2 / ‖u‖ ^ 2) • (innerSL ℝ u).smulRight u

theorem vecMirror_apply (u x : EuclideanSpace ℝ (Fin 3)) :
    vecMirror u x = x - (2 * ⟪u, x⟫ / ‖u‖ ^ 2) • u := by
  simp [vecMirror, smul_smul]
  ring_nf

theorem vecMirror_vecMirror {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) : vecMirror u (vecMirror u x) = x := by
  have h : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hu)
  rw [vecMirror_apply, vecMirror_apply, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, sub_sub, ← add_smul]
  convert sub_zero x using 2
  rw [show 2 * ⟪u, x⟫ / ‖u‖ ^ 2 + 2 * (⟪u, x⟫ - 2 * ⟪u, x⟫ / ‖u‖ ^ 2 * ‖u‖ ^ 2) / ‖u‖ ^ 2 = 0 by
    field_simp; ring, zero_smul]

theorem contDiff_vecMirror {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ ∞ f) (h0 : ∀ p, f p ≠ 0) :
    ContDiff ℝ ∞ fun p => vecMirror (f p) :=
  contDiff_const.sub ((contDiff_const.div (hf.norm_sq ℝ)
    fun p => pow_ne_zero 2 (norm_ne_zero_iff.2 (h0 p))).smul
      (((innerSL ℝ).contDiff.comp hf).smulRight hf))

/-- A multiple of a rotation that carries the unit vector `q` to `v`. -/
def axisSwing (q v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ‖v‖ • (vecMirror (‖v‖ • q + v)).comp (vecMirror q)

/-- The inverse of `axisSwing q v`. -/
def axisSwingInv (q v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ‖v‖⁻¹ • (vecMirror q).comp (vecMirror (‖v‖ • q + v))

/-- The vector `v` is off the closed ray through `-q`. -/
def IsOffRay (q v : EuclideanSpace ℝ (Fin 3)) : Prop := ∀ r : ℝ, 0 ≤ r → v ≠ r • (-q)

variable {q v : EuclideanSpace ℝ (Fin 3)}

theorem IsOffRay.ne_zero (h : IsOffRay q v) : v ≠ 0 := fun h0 => h 0 le_rfl (by simp [h0])

theorem IsOffRay.add_ne_zero (h : IsOffRay q v) : ‖v‖ • q + v ≠ 0 := fun h0 =>
  h ‖v‖ (norm_nonneg v) (by rw [smul_neg]; exact eq_neg_of_add_eq_zero_right h0)

/-- The segment to `q` stays off the ray. -/
theorem IsOffRay.segment (h : IsOffRay q v) (hq : ‖q‖ = 1) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    IsOffRay q (v + r • (q - v)) := fun l hl e => by
  rcases hr.2.eq_or_lt with rfl | hr1
  · have e' : (1 + l) • q = 0 := by
      rw [add_smul, one_smul]
      simpa [one_smul, smul_neg, ← eq_neg_iff_add_eq_zero] using e
    rcases smul_eq_zero.1 e' with h1 | h1
    · exact hl.not_gt ((lt_add_of_pos_left _ zero_lt_one).trans_eq h1)
    · simp [h1] at hq
  · refine h ((l + r) / (1 - r)) (by have := hr.1; have : 0 < 1 - r := sub_pos.2 hr1
                                     positivity) ?_
    have h1 : (1 - r) • v = (l + r) • -q := by
      rw [sub_smul, one_smul, add_smul, ← e, smul_sub, smul_neg]
      abel
    rw [div_eq_inv_mul, mul_smul, ← h1, inv_smul_smul₀ ((sub_pos.2 hr1).ne' : 1 - r ≠ 0)]

/-- The swing carries `q` to `v`. -/
theorem axisSwing_self (hq : ‖q‖ = 1) (h : IsOffRay q v) : axisSwing q v q = v := by
  have hv : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 h.ne_zero
  have hu := h.add_ne_zero
  have h1 : vecMirror q q = -q := by
    rw [vecMirror_apply, real_inner_self_eq_norm_sq, hq]
    simp [two_smul]
  have h2 : ⟪‖v‖ • q + v, q⟫ = ‖v‖ + ⟪q, v⟫ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hq,
      real_inner_comm q v]
    ring
  have h3 : ‖‖v‖ • q + v‖ ^ 2 = 2 * ‖v‖ * (‖v‖ + ⟪q, v⟫) := by
    rw [norm_add_sq_real, norm_smul, norm_norm, hq, real_inner_smul_left]
    ring
  have h4 : 2 * ‖v‖ * (‖v‖ + ⟪q, v⟫) ≠ 0 := h3 ▸ pow_ne_zero 2 (norm_ne_zero_iff.2 hu)
  simp only [axisSwing, smul_apply, ContinuousLinearMap.comp_apply, h1,
    map_neg, vecMirror_apply, h2, h3]
  rw [smul_neg, smul_sub, smul_smul,
    show ‖v‖ * (2 * (‖v‖ + ⟪q, v⟫) / (2 * ‖v‖ * (‖v‖ + ⟪q, v⟫))) = 1 by
      have := (mul_ne_zero_iff.1 h4).2
      field_simp, one_smul]
  abel

theorem axisSwingInv_axisSwing (hq : ‖q‖ = 1) (h : IsOffRay q v) (x : EuclideanSpace ℝ (Fin 3)) :
    axisSwingInv q v (axisSwing q v x) = x := by
  have hq0 : q ≠ 0 := fun h0 => by simp [h0] at hq
  simp [axisSwingInv, axisSwing, vecMirror_vecMirror h.add_ne_zero, vecMirror_vecMirror hq0,
    smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h.ne_zero)]

theorem axisSwing_axisSwingInv (hq : ‖q‖ = 1) (h : IsOffRay q v) (x : EuclideanSpace ℝ (Fin 3)) :
    axisSwing q v (axisSwingInv q v x) = x := by
  have hq0 : q ≠ 0 := fun h0 => by simp [h0] at hq
  simp [axisSwingInv, axisSwing, vecMirror_vecMirror h.add_ne_zero, vecMirror_vecMirror hq0,
    smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 h.ne_zero)]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {f : P → EuclideanSpace ℝ (Fin 3)}

theorem contDiff_axisSwing (hf : ContDiff ℝ ∞ f) (h : ∀ p, IsOffRay q (f p)) :
    ContDiff ℝ ∞ fun p => axisSwing q (f p) :=
  (hf.norm ℝ fun p => (h p).ne_zero).smul
    ((contDiff_vecMirror (((hf.norm ℝ fun p => (h p).ne_zero).smul contDiff_const).add hf)
      fun p => (h p).add_ne_zero).clm_comp contDiff_const)

theorem contDiff_axisSwingInv (hf : ContDiff ℝ ∞ f) (h : ∀ p, IsOffRay q (f p)) :
    ContDiff ℝ ∞ fun p => axisSwingInv q (f p) :=
  ((hf.norm ℝ fun p => (h p).ne_zero).inv fun p => norm_ne_zero_iff.2 (h p).ne_zero).smul
    (contDiff_const.clm_comp (contDiff_vecMirror
      (((hf.norm ℝ fun p => (h p).ne_zero).smul contDiff_const).add hf)
      fun p => (h p).add_ne_zero))

/-- The linear map with `e₀ ↦ u`, `e₁ ↦ w` that fixes the vertical axis. -/
def blockMap (u w : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight u + (EuclideanSpace.proj (1 : Fin 3)).smulRight w +
    (EuclideanSpace.proj (2 : Fin 3)).smulRight axisVec

theorem blockMap_apply (u w x : EuclideanSpace ℝ (Fin 3)) :
    blockMap u w x = x 0 • u + x 1 • w + x 2 • axisVec := by
  simp [blockMap]

/-- The determinant of the block of `blockMap u w`. -/
def planeDet (u w : EuclideanSpace ℝ (Fin 3)) : ℝ := u 0 * w 1 - u 1 * w 0

theorem injective_blockMap {u w : EuclideanSpace ℝ (Fin 3)} (h : planeDet u w ≠ 0) :
    Injective (blockMap u w) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [blockMap_apply] at hx
  have e : ∀ i, x 0 * u i + x 1 * w i + x 2 * axisVec i = 0 := fun i => by
    simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y i) hx
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  simp [axisVec] at e0 e1 e2
  have h0 : x 0 = 0 := (mul_eq_zero.1 (show x 0 * planeDet u w = 0 by
    unfold planeDet; linear_combination w 1 * e0 - w 0 * e1)).resolve_right h
  have h1 : x 1 = 0 := (mul_eq_zero.1 (show x 1 * planeDet u w = 0 by
    unfold planeDet; linear_combination u 0 * e1 - u 1 * e0)).resolve_right h
  rw [h0, h1] at e2
  ext i
  fin_cases i <;> simp [h0, h1]
  linarith

/-- A linear map that fixes the vertical axis is a block map. -/
theorem eq_blockMap {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hL : L axisVec = axisVec) :
    L = blockMap (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)) := by
  ext1 x
  have hx : x = x 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      x 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) + x 2 • axisVec := by
    ext i
    fin_cases i <;> simp [axisVec]
  conv_lhs => rw [hx]
  simp [blockMap_apply, hL]

/-- An injective map that fixes the vertical axis has a nonzero block. -/
theorem planeDet_ne_zero {u w : EuclideanSpace ℝ (Fin 3)} (h : Injective (blockMap u w)) :
    planeDet u w ≠ 0 := by
  intro h0
  have key : ∀ a b : ℝ, a * u 0 + b * w 0 = 0 → a * u 1 + b * w 1 = 0 → a = 0 ∧ b = 0 := by
    intro a b e0 e1
    have h1 : blockMap u w !₂[a, b, -(a * u 2 + b * w 2)] = blockMap u w 0 := by
      rw [map_zero, blockMap_apply]
      ext i
      fin_cases i <;> simp [axisVec, e0, e1]
    have h2 := h h1
    exact ⟨by simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) h2,
      by simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 1) h2⟩
  unfold planeDet at h0
  have h1 := key (w 0) (-u 0) (by ring) (by linarith)
  have h2 := key (w 1) (-u 1) (by linarith) (by ring)
  exact one_ne_zero (key 1 0 (by simp [neg_eq_zero.1 h1.2]) (by simp [neg_eq_zero.1 h2.2])).1

theorem contDiff_blockMap {f g : P → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun p => blockMap (f p) (g p) :=
  ((contDiff_const.smulRight hf).add (contDiff_const.smulRight hg)).add contDiff_const

/-- The first column of the turn by `θ`. -/
def turnColumn (θ : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[cos θ, sin θ, 0]

/-- The second column of the turn by `θ`. -/
def turnColumn' (θ : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[-sin θ, cos θ, 0]

/-- The turn by `θ` about the vertical axis. -/
def axisTurn (θ : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  blockMap (turnColumn θ) (turnColumn' θ)

theorem contDiff_axisTurn : ContDiff ℝ ∞ axisTurn := by
  refine contDiff_blockMap ?_ ?_ <;> rw [contDiff_euclidean] <;> intro i <;> fin_cases i <;>
    simp [turnColumn, turnColumn'] <;> fun_prop

theorem injective_axisTurn (θ : ℝ) : Injective (axisTurn θ) :=
  injective_blockMap (by
    simp [planeDet, turnColumn, turnColumn']
    nlinarith [sin_sq_add_cos_sq θ])

theorem axisTurn_of_int (k : ℤ) (x : EuclideanSpace ℝ (Fin 3)) : axisTurn (2 * π * k) x = x := by
  have hc : cos (2 * π * k) = 1 := by rw [mul_comm]; exact cos_int_mul_two_pi k
  have hs : sin (2 * π * k) = 0 := by
    rw [show 2 * π * (k : ℝ) = ((2 * k : ℤ) : ℝ) * π by push_cast; exact mul_right_comm _ _ _]
    exact sin_int_mul_pi _
  ext i
  fin_cases i <;> simp [axisTurn, blockMap_apply, turnColumn, turnColumn', axisVec, hc, hs]

end Lasagna

end
