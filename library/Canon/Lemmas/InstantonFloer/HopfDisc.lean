/-
Small discs on the 3-sphere of unit quaternions, in stereographic coordinates, and the discs
normal to the Hopf link of two great circles and to its arc.
-/
import Canon.Lemmas.InstantonFloer.GreatHopf
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Discs normal to the Hopf link and to its arc

For orthonormal quaternions `p`, `e₁`, `e₂` the map

`y ↦ ((1 - σ) p + r (y₀ e₁ + y₁ e₂)) / (1 + σ)`, `σ = r² |y|² / 4`,

is the inverse of the stereographic projection from `-p`, restricted to the plane of `e₁` and
`e₂` and scaled by `r`: a smooth map from the plane to the unit sphere, with the value `p` and the
derivative `v ↦ r (v₀ e₁ + v₁ e₂)` at `0`.  The unit disc goes to the points at distance at most
`r` from `p`, and its boundary to the circle
`τ ↦ ((1 - r² / 4) p + r (cos τ e₁ + sin τ e₂)) / (1 + r² / 4)`.

* `SingularInstanton.stereoDisc`: the map, for any three quaternions.
* `SingularInstanton.arcDisc`, `SingularInstanton.linkDisc`: the discs normal to the arc of
  `SingularInstanton.greatHopf` at the point of parameter `s`, and to its first circle at the
  point `i`; for `0 < r ≤ 1` they meet the two circles and the arc at their centres only.
-/

open scoped Quaternion ContDiff RealInnerProductSpace
open Metric

noncomputable section

namespace SingularInstanton

/-- The map `y ↦ ((1 - σ) p + r (y₀ e₁ + y₁ e₂)) / (1 + σ)` with `σ = r² |y|² / 4`, from the
plane to the quaternions.  For orthonormal `p`, `e₁`, `e₂` it parametrizes the sphere near `p` by
the plane of `e₁` and `e₂`, in stereographic coordinates scaled by `r`. -/
def stereoDisc (p e₁ e₂ : ℍ[ℝ]) (r : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℍ[ℝ] :=
  (1 + r ^ 2 * ‖y‖ ^ 2 / 4)⁻¹ •
    ((1 - r ^ 2 * ‖y‖ ^ 2 / 4) • p + (r * y 0) • e₁ + (r * y 1) • e₂)

variable {p e₁ e₂ : ℍ[ℝ]} {r : ℝ}

/-- The centre of the disc is `p`. -/
@[simp]
theorem stereoDisc_zero (p e₁ e₂ : ℍ[ℝ]) (r : ℝ) : stereoDisc p e₁ e₂ r 0 = p := by
  simp [stereoDisc]

/-- The points `(cos τ, sin τ)` of the plane have norm one. -/
theorem norm_cos_sin (τ : ℝ) : ‖(!₂[Real.cos τ, Real.sin τ] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  have h : ‖(!₂[Real.cos τ, Real.sin τ] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.cos_sq_add_sin_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h

/-- On the unit circle the map is
`τ ↦ ((1 - r² / 4) p + r (cos τ e₁ + sin τ e₂)) / (1 + r² / 4)`. -/
theorem stereoDisc_circle (p e₁ e₂ : ℍ[ℝ]) (r τ : ℝ) :
    stereoDisc p e₁ e₂ r !₂[Real.cos τ, Real.sin τ] =
      (1 + r ^ 2 / 4)⁻¹ •
        ((1 - r ^ 2 / 4) • p + (r * Real.cos τ) • e₁ + (r * Real.sin τ) • e₂) := by
  simp [stereoDisc, norm_cos_sin]

/-- The velocity of the boundary circle of the disc. -/
theorem hasDerivAt_stereoDisc_circle (p e₁ e₂ : ℍ[ℝ]) (r τ : ℝ) :
    HasDerivAt (fun τ : ℝ => stereoDisc p e₁ e₂ r !₂[Real.cos τ, Real.sin τ])
      ((1 + r ^ 2 / 4)⁻¹ • ((r * -Real.sin τ) • e₁ + (r * Real.cos τ) • e₂)) τ := by
  have h : HasDerivAt (fun τ : ℝ => (1 + r ^ 2 / 4)⁻¹ •
      ((1 - r ^ 2 / 4) • p + (r * Real.cos τ) • e₁ + (r * Real.sin τ) • e₂))
      ((1 + r ^ 2 / 4)⁻¹ • ((r * -Real.sin τ) • e₁ + (r * Real.cos τ) • e₂)) τ := by
    have h1 := (((Real.hasDerivAt_cos τ).const_mul r).smul_const e₁)
    have h2 := (((Real.hasDerivAt_sin τ).const_mul r).smul_const e₂)
    refine ((((hasDerivAt_const τ ((1 - r ^ 2 / 4) • p)).add h1).add h2).const_smul
      (1 + r ^ 2 / 4)⁻¹).congr_deriv ?_
    rw [zero_add]
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => stereoDisc_circle p e₁ e₂ r τ)

/-- For unit quaternions `e₁`, `e₂` and `r ≥ 0` the velocity of the boundary circle of the disc
has norm at most `2 r`. -/
theorem norm_deriv_stereoDisc_circle_le (p : ℍ[ℝ]) (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (hr : 0 ≤ r)
    (τ : ℝ) :
    ‖deriv (fun τ : ℝ => stereoDisc p e₁ e₂ r !₂[Real.cos τ, Real.sin τ]) τ‖ ≤ 2 * r := by
  rw [(hasDerivAt_stereoDisc_circle p e₁ e₂ r τ).deriv, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 1 + r ^ 2 / 4)]
  have h1 : ‖(r * -Real.sin τ) • e₁ + (r * Real.cos τ) • e₂‖ ≤ r + r := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, h₁, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg hr, abs_neg]
      exact mul_le_of_le_one_right hr (Real.abs_sin_le_one τ)
    · rw [norm_smul, h₂, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg hr]
      exact mul_le_of_le_one_right hr (Real.abs_cos_le_one τ)
  have h2 : (1 + r ^ 2 / 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg r])
  calc (1 + r ^ 2 / 4)⁻¹ * ‖(r * -Real.sin τ) • e₁ + (r * Real.cos τ) • e₂‖
      ≤ 1 * (r + r) := mul_le_mul h2 h1 (norm_nonneg _) zero_le_one
    _ = 2 * r := by ring

/-- The map is smooth. -/
theorem contDiff_stereoDisc (p e₁ e₂ : ℍ[ℝ]) (r : ℝ) : ContDiff ℝ ∞ (stereoDisc p e₁ e₂ r) := by
  have hn : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => r ^ 2 * ‖y‖ ^ 2 / 4 :=
    (contDiff_const.mul (contDiff_norm_sq ℝ)).div_const 4
  have h0 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => y 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => y 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  refine ContDiff.smul ((contDiff_const.add hn).inv fun y => ?_)
    ((((contDiff_const.sub hn).smul contDiff_const).add
      ((contDiff_const.mul h0).smul contDiff_const)).add
      ((contDiff_const.mul h1).smul contDiff_const))
  positivity

/-- The derivative of the map at the centre is `v ↦ r (v₀ e₁ + v₁ e₂)`. -/
theorem fderiv_stereoDisc_zero (p e₁ e₂ : ℍ[ℝ]) (r : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (stereoDisc p e₁ e₂ r) 0 v = (r * v 0) • e₁ + (r * v 1) • e₂ := by
  have hd : DifferentiableAt ℝ (stereoDisc p e₁ e₂ r) 0 :=
    (contDiff_stereoDisc p e₁ e₂ r).differentiable (by simp) 0
  have h1 : HasDerivAt (fun t : ℝ => stereoDisc p e₁ e₂ r (t • v))
      (fderiv ℝ (stereoDisc p e₁ e₂ r) 0 v) 0 := by
    have hd' : HasFDerivAt (stereoDisc p e₁ e₂ r) (fderiv ℝ (stereoDisc p e₁ e₂ r) 0)
        ((fun t : ℝ => t • v) 0) := by
      simpa using hd.hasFDerivAt
    have h := hd'.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const v)
    exact h.congr_deriv (by simp)
  have hsq : HasDerivAt (fun t : ℝ => r ^ 2 * ‖t • v‖ ^ 2 / 4) 0 0 := by
    have h : HasDerivAt (fun t : ℝ => r ^ 2 * (t ^ 2 * ‖v‖ ^ 2) / 4)
        (r ^ 2 * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1) * ‖v‖ ^ 2) / 4) 0 :=
      (((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖v‖ ^ 2)).const_mul (r ^ 2)).div_const 4
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact h.congr_deriv (by simp)
  have hc : HasDerivAt (fun t : ℝ => (1 + r ^ 2 * ‖t • v‖ ^ 2 / 4)⁻¹) 0 0 :=
    ((hsq.const_add 1).inv (by simp)).congr_deriv (by simp)
  have hN : HasDerivAt (fun t : ℝ => (1 - r ^ 2 * ‖t • v‖ ^ 2 / 4) • p + (r * (t • v) 0) • e₁ +
      (r * (t • v) 1) • e₂) ((r * v 0) • e₁ + (r * v 1) • e₂) 0 := by
    have hb : ∀ i : Fin 2, HasDerivAt (fun t : ℝ => r * (t • v) i) (r * v i) 0 := fun i =>
      (((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_mul r).congr_deriv (by simp)
    exact ((((hsq.const_sub 1).smul_const p).add ((hb 0).smul_const e₁)).add
      ((hb 1).smul_const e₂)).congr_deriv (by simp)
  have h2 := hc.smul hN
  simp only [stereoDisc] at h1
  have h3 := h1.unique h2
  simpa using h3

/-- For orthonormal `p`, `e₁`, `e₂` the square of the norm of a combination is the sum of the
squares of the coefficients. -/
theorem norm_sq_combination (hp : ‖p‖ = 1) (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (hp₁ : ⟪p, e₁⟫ = 0)
    (hp₂ : ⟪p, e₂⟫ = 0) (h₁₂ : ⟪e₁, e₂⟫ = 0) (a b c : ℝ) :
    ‖a • p + b • e₁ + c • e₂‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [norm_add_sq_real, norm_add_sq_real]
  simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, hp, h₁, h₂, hp₁, hp₂, h₁₂]
  ring

/-- For orthonormal `p`, `e₁`, `e₂` the map takes its values on the unit sphere. -/
theorem norm_stereoDisc (hp : ‖p‖ = 1) (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (hp₁ : ⟪p, e₁⟫ = 0)
    (hp₂ : ⟪p, e₂⟫ = 0) (h₁₂ : ⟪e₁, e₂⟫ = 0) (r : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    ‖stereoDisc p e₁ e₂ r y‖ = 1 := by
  have hy : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
  have hpos : (0 : ℝ) < 1 + r ^ 2 * ‖y‖ ^ 2 / 4 := by positivity
  have h : ‖stereoDisc p e₁ e₂ r y‖ ^ 2 = 1 ^ 2 := by
    rw [stereoDisc, norm_smul, mul_pow, norm_sq_combination hp h₁ h₂ hp₁ hp₂ h₁₂, norm_inv,
      Real.norm_eq_abs, abs_of_pos hpos, hy]
    rw [hy] at hpos
    field_simp
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h

/-- For orthonormal `p`, `e₁`, `e₂` the point of parameter `y` is at distance at most `r |y|`
from the centre `p`. -/
theorem norm_stereoDisc_sub_le (hp : ‖p‖ = 1) (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (hp₁ : ⟪p, e₁⟫ = 0)
    (hp₂ : ⟪p, e₂⟫ = 0) (h₁₂ : ⟪e₁, e₂⟫ = 0) (hr : 0 ≤ r) (y : EuclideanSpace ℝ (Fin 2)) :
    ‖stereoDisc p e₁ e₂ r y - p‖ ≤ r * ‖y‖ := by
  have hpos : (0 : ℝ) < 1 + r ^ 2 * ‖y‖ ^ 2 / 4 := by positivity
  have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have hi : ⟪stereoDisc p e₁ e₂ r y, p⟫ =
      (1 + r ^ 2 * ‖y‖ ^ 2 / 4)⁻¹ * (1 - r ^ 2 * ‖y‖ ^ 2 / 4) := by
    rw [stereoDisc, real_inner_smul_left, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, hpp, real_inner_comm p e₁, hp₁,
      real_inner_comm p e₂, hp₂]
    ring
  have h : ‖stereoDisc p e₁ e₂ r y - p‖ ^ 2 ≤ (r * ‖y‖) ^ 2 := by
    rw [norm_sub_sq_real, norm_stereoDisc hp h₁ h₂ hp₁ hp₂ h₁₂, hi, hp]
    have h4 : (1 + r ^ 2 * ‖y‖ ^ 2 / 4)⁻¹ * (1 - r ^ 2 * ‖y‖ ^ 2 / 4) =
        1 - (r ^ 2 * ‖y‖ ^ 2 / 2) / (1 + r ^ 2 * ‖y‖ ^ 2 / 4) := by
      field_simp
      ring
    rw [h4]
    have h5 : (r ^ 2 * ‖y‖ ^ 2 / 2) / (1 + r ^ 2 * ‖y‖ ^ 2 / 4) ≤ r ^ 2 * ‖y‖ ^ 2 / 2 :=
      div_le_self (by positivity) (by nlinarith [sq_nonneg (r * ‖y‖)])
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h

/-- The four components of a point of the disc. -/
theorem stereoDisc_components (p e₁ e₂ : ℍ[ℝ]) (r : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (stereoDisc p e₁ e₂ r y).re = (1 + r ^ 2 * ‖y‖ ^ 2 / 4)⁻¹ *
        ((1 - r ^ 2 * ‖y‖ ^ 2 / 4) * p.re + r * y 0 * e₁.re + r * y 1 * e₂.re) ∧
      (stereoDisc p e₁ e₂ r y).imI = (1 + r ^ 2 * ‖y‖ ^ 2 / 4)⁻¹ *
        ((1 - r ^ 2 * ‖y‖ ^ 2 / 4) * p.imI + r * y 0 * e₁.imI + r * y 1 * e₂.imI) ∧
      (stereoDisc p e₁ e₂ r y).imJ = (1 + r ^ 2 * ‖y‖ ^ 2 / 4)⁻¹ *
        ((1 - r ^ 2 * ‖y‖ ^ 2 / 4) * p.imJ + r * y 0 * e₁.imJ + r * y 1 * e₂.imJ) ∧
      (stereoDisc p e₁ e₂ r y).imK = (1 + r ^ 2 * ‖y‖ ^ 2 / 4)⁻¹ *
        ((1 - r ^ 2 * ‖y‖ ^ 2 / 4) * p.imK + r * y 0 * e₁.imK + r * y 1 * e₂.imK) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The derivative of the map at the centre along the first coordinate is `r e₁`. -/
theorem fderiv_stereoDisc_zero_single_zero (p e₁ e₂ : ℍ[ℝ]) (r : ℝ) :
    fderiv ℝ (stereoDisc p e₁ e₂ r) 0 (EuclideanSpace.single 0 1) = r • e₁ := by
  rw [fderiv_stereoDisc_zero]
  simp

/-- The derivative of the map at the centre along the second coordinate is `r e₂`. -/
theorem fderiv_stereoDisc_zero_single_one (p e₁ e₂ : ℍ[ℝ]) (r : ℝ) :
    fderiv ℝ (stereoDisc p e₁ e₂ r) 0 (EuclideanSpace.single 1 1) = r • e₂ := by
  rw [fderiv_stereoDisc_zero]
  simp

/-- For orthonormal `e₁`, `e₂` the map is transverse at its centre to every direction `T ≠ 0`
that is orthogonal to `e₁` and `e₂`: its two derivatives there and `T` are linearly
independent. -/
theorem linearIndependent_fderiv_stereoDisc (p : ℍ[ℝ]) {T : ℍ[ℝ]} (h₁ : ‖e₁‖ = 1)
    (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫ = 0) (hT₁ : ⟪T, e₁⟫ = 0) (hT₂ : ⟪T, e₂⟫ = 0) (hT : T ≠ 0)
    (hr : r ≠ 0) :
    LinearIndependent ℝ ![fderiv ℝ (stereoDisc p e₁ e₂ r) 0 (EuclideanSpace.single 0 1),
      fderiv ℝ (stereoDisc p e₁ e₂ r) 0 (EuclideanSpace.single 1 1), T] := by
  rw [fderiv_stereoDisc_zero_single_zero, fderiv_stereoDisc_zero_single_one,
    Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  have hg' : g 0 • r • e₁ + g 1 • r • e₂ + g 2 • T = 0 := hg
  have h₂₁ : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, h₁₂]
  have k1 : g 0 * r = 0 := by
    have k := congrArg (fun x => ⟪x, e₁⟫) hg'
    simpa only [inner_add_left, real_inner_smul_left, inner_zero_left, real_inner_self_eq_norm_sq,
      h₁, h₂₁, hT₁, mul_zero, add_zero, one_pow, mul_one] using k
  have k2 : g 1 * r = 0 := by
    have k := congrArg (fun x => ⟪x, e₂⟫) hg'
    simpa only [inner_add_left, real_inner_smul_left, inner_zero_left, real_inner_self_eq_norm_sq,
      h₂, h₁₂, hT₂, mul_zero, add_zero, zero_add, one_pow, mul_one] using k
  have g0 : g 0 = 0 := (mul_eq_zero.1 k1).resolve_right hr
  have g1 : g 1 = 0 := (mul_eq_zero.1 k2).resolve_right hr
  rw [g0, g1, zero_smul, zero_smul, zero_add, zero_add] at hg'
  have g2 : g 2 = 0 := (smul_eq_zero.1 hg').resolve_right hT
  intro i
  fin_cases i
  · exact g0
  · exact g1
  · exact g2

/-! ### The discs normal to the arc and to the first circle of the Hopf link -/

/-- The disc of radius about `r` normal to the arc of `greatHopf` at its point of parameter `s`,
the point `(cos (π s / 2), 0, sin (π s / 2), 0)`: it is spanned by `i` and `k`. -/
def arcDisc (s r : ℝ) : EuclideanSpace ℝ (Fin 2) → ℍ[ℝ] :=
  stereoDisc (toQuaternion (greatArc s)) (imUnit 0) (imUnit 2) r

/-- The disc of radius about `r` normal to the first circle of `greatHopf` at its point `i`, the
point of parameter `π / 2`: it is spanned by `j` and `k`. -/
def linkDisc (r : ℝ) : EuclideanSpace ℝ (Fin 2) → ℍ[ℝ] :=
  stereoDisc (imUnit 0) (imUnit 1) (imUnit 2) r

/-- The point of parameter `s` of the arc, as a quaternion. -/
theorem toQuaternion_greatArc (s : ℝ) :
    toQuaternion (greatArc s) =
      ⟨Real.cos (Real.pi / 2 * s), 0, Real.sin (Real.pi / 2 * s), 0⟩ := by
  simp [toQuaternion, greatArc]
  rfl

/-- The point of parameter `π / 2` of the first circle is the quaternion `i`. -/
theorem toQuaternion_greatCircle_zero_pi_div_two :
    toQuaternion (greatCircle 0 (Real.pi / 2)) = imUnit 0 := by
  simp [toQuaternion, greatCircle_zero, imUnit]
  rfl

theorem norm_toQuaternion_greatArc (s : ℝ) : ‖toQuaternion (greatArc s)‖ = 1 := by
  have h : ‖toQuaternion (greatArc s)‖ ^ 2 = 1 ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', toQuaternion_greatArc]
    show Real.cos (Real.pi / 2 * s) ^ 2 + (0 : ℝ) ^ 2 + Real.sin (Real.pi / 2 * s) ^ 2 +
      (0 : ℝ) ^ 2 = 1 ^ 2
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi / 2 * s)]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h

/-- The discs normal to the arc lie on the unit sphere. -/
theorem norm_arcDisc (s r : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ‖arcDisc s r y‖ = 1 :=
  norm_stereoDisc (norm_toQuaternion_greatArc s) (norm_imUnit 0) (norm_imUnit 2)
    (by rw [inner_eq_components, toQuaternion_greatArc]; simp [imUnit])
    (by rw [inner_eq_components, toQuaternion_greatArc]; simp [imUnit])
    (by rw [inner_eq_components]; simp [imUnit]) r y

/-- The disc normal to the first circle lies on the unit sphere. -/
theorem norm_linkDisc (r : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ‖linkDisc r y‖ = 1 :=
  norm_stereoDisc (norm_imUnit 0) (norm_imUnit 1) (norm_imUnit 2)
    (by rw [inner_eq_components]; simp [imUnit]) (by rw [inner_eq_components]; simp [imUnit])
    (by rw [inner_eq_components]; simp [imUnit]) r y

/-- The points of the disc normal to the arc are at distance at most `r |y|` from its centre. -/
theorem norm_arcDisc_sub_le (s : ℝ) (hr : 0 ≤ r) (y : EuclideanSpace ℝ (Fin 2)) :
    ‖arcDisc s r y - toQuaternion (greatArc s)‖ ≤ r * ‖y‖ :=
  norm_stereoDisc_sub_le (norm_toQuaternion_greatArc s) (norm_imUnit 0) (norm_imUnit 2)
    (by rw [inner_eq_components, toQuaternion_greatArc]; simp [imUnit])
    (by rw [inner_eq_components, toQuaternion_greatArc]; simp [imUnit])
    (by rw [inner_eq_components]; simp [imUnit]) hr y

/-- The points of the disc normal to the first circle are at distance at most `r |y|` from its
centre. -/
theorem norm_linkDisc_sub_le (hr : 0 ≤ r) (y : EuclideanSpace ℝ (Fin 2)) :
    ‖linkDisc r y - imUnit 0‖ ≤ r * ‖y‖ :=
  norm_stereoDisc_sub_le (norm_imUnit 0) (norm_imUnit 1) (norm_imUnit 2)
    (by rw [inner_eq_components]; simp [imUnit]) (by rw [inner_eq_components]; simp [imUnit])
    (by rw [inner_eq_components]; simp [imUnit]) hr y

/-- The boundary circle of the disc normal to the arc, in the four coordinates. -/
theorem arcDisc_circle (s r τ : ℝ) :
    arcDisc s r !₂[Real.cos τ, Real.sin τ] =
      (1 + r ^ 2 / 4)⁻¹ • (⟨(1 - r ^ 2 / 4) * Real.cos (Real.pi / 2 * s), r * Real.cos τ,
        (1 - r ^ 2 / 4) * Real.sin (Real.pi / 2 * s), r * Real.sin τ⟩ : ℍ[ℝ]) := by
  rw [arcDisc, stereoDisc_circle]
  congr 1
  ext
  · show (1 - r ^ 2 / 4) * Real.cos (Real.pi / 2 * s) + r * Real.cos τ * 0 + r * Real.sin τ * 0 = _
    ring
  · show (1 - r ^ 2 / 4) * 0 + r * Real.cos τ * 1 + r * Real.sin τ * 0 = _
    ring
  · show (1 - r ^ 2 / 4) * Real.sin (Real.pi / 2 * s) + r * Real.cos τ * 0 + r * Real.sin τ * 0 = _
    ring
  · show (1 - r ^ 2 / 4) * 0 + r * Real.cos τ * 0 + r * Real.sin τ * 1 = _
    ring

/-- The boundary circle of the disc normal to the first circle, in the four coordinates. -/
theorem linkDisc_circle (r τ : ℝ) :
    linkDisc r !₂[Real.cos τ, Real.sin τ] =
      (1 + r ^ 2 / 4)⁻¹ • (⟨0, 1 - r ^ 2 / 4, r * Real.cos τ, r * Real.sin τ⟩ : ℍ[ℝ]) := by
  rw [linkDisc, stereoDisc_circle]
  congr 1
  ext
  · show (1 - r ^ 2 / 4) * 0 + r * Real.cos τ * 0 + r * Real.sin τ * 0 = _
    ring
  · show (1 - r ^ 2 / 4) * 1 + r * Real.cos τ * 0 + r * Real.sin τ * 0 = _
    ring
  · show (1 - r ^ 2 / 4) * 0 + r * Real.cos τ * 1 + r * Real.sin τ * 0 = _
    ring
  · show (1 - r ^ 2 / 4) * 0 + r * Real.cos τ * 0 + r * Real.sin τ * 1 = _
    ring

/-! ### The discs meet the circles and the arc at their centres only -/

/-- The centre of the disc normal to the arc is the point of parameter `s` of the arc. -/
theorem arcDisc_zero (s r : ℝ) : arcDisc s r 0 = toQuaternion (greatHopf.arcCoe s) :=
  stereoDisc_zero _ _ _ r

/-- The centre of the disc normal to the first circle is its point of parameter `π / 2`. -/
theorem linkDisc_zero (r : ℝ) :
    linkDisc r 0 = toQuaternion (greatHopf.link 0 (Real.pi / 2)) := by
  rw [linkDisc, stereoDisc_zero, greatHopf_link_apply, toQuaternion_greatCircle_zero_pi_div_two]

/-- A point of the two circles or of the arc has `z₂ = 0`, or `z₁ = 0`, or its second and fourth
coordinates are zero. -/
theorem coordinates_of_mem_singularSet_greatHopf {x : ℍ[ℝ]} (hx : x ∈ greatHopf.singularSet) :
    (x.imJ = 0 ∧ x.imK = 0) ∨ (x.re = 0 ∧ x.imI = 0) ∨ (x.imI = 0 ∧ x.imK = 0) := by
  rcases hx with ⟨i, t, h⟩ | ⟨s, -, h⟩
  · fin_cases i
    · exact Or.inl ⟨h ▸ rfl, h ▸ rfl⟩
    · exact Or.inr (Or.inl ⟨h ▸ rfl, h ▸ rfl⟩)
  · exact Or.inr (Or.inr ⟨h ▸ rfl, h ▸ rfl⟩)

/-- A point of the plane whose two coordinates vanish is the origin. -/
theorem eq_zero_of_coordinates {y : EuclideanSpace ℝ (Fin 2)} (h0 : y 0 = 0) (h1 : y 1 = 0) :
    y = 0 := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- For `0 < r ≤ 1` the disc normal to the arc at an interior point meets the two circles and the
arc at its centre only. -/
theorem arcDisc_notMem_singularSet {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hr : 0 < r)
    (hr1 : r ≤ 1) {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) (hy0 : y ≠ 0) :
    arcDisc s r y ∉ greatHopf.singularSet := by
  obtain ⟨hc, hsn⟩ := greatArc_pos hs
  have hσ : r ^ 2 * ‖y‖ ^ 2 / 4 < 1 := by
    have h1 : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
    have h2 : ‖y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg y) hy
    nlinarith [sq_nonneg r, sq_nonneg ‖y‖]
  have hpos : (0 : ℝ) < (1 + r ^ 2 * ‖y‖ ^ 2 / 4)⁻¹ := by positivity
  obtain ⟨hre', hI', hJ', hK'⟩ := stereoDisc_components (toQuaternion (greatArc s)) (imUnit 0)
    (imUnit 2) r y
  have hre : (arcDisc s r y).re = (1 + r ^ 2 * ‖y‖ ^ 2 / 4)⁻¹ *
      ((1 - r ^ 2 * ‖y‖ ^ 2 / 4) * Real.cos (Real.pi / 2 * s)) := by
    rw [arcDisc, hre']
    show _ * ((1 - r ^ 2 * ‖y‖ ^ 2 / 4) * Real.cos (Real.pi / 2 * s) + r * y 0 * 0 +
      r * y 1 * 0) = _
    ring
  have hI : (arcDisc s r y).imI = (1 + r ^ 2 * ‖y‖ ^ 2 / 4)⁻¹ * (r * y 0) := by
    rw [arcDisc, hI']
    show _ * ((1 - r ^ 2 * ‖y‖ ^ 2 / 4) * 0 + r * y 0 * 1 + r * y 1 * 0) = _
    ring
  have hJ : (arcDisc s r y).imJ = (1 + r ^ 2 * ‖y‖ ^ 2 / 4)⁻¹ *
      ((1 - r ^ 2 * ‖y‖ ^ 2 / 4) * Real.sin (Real.pi / 2 * s)) := by
    rw [arcDisc, hJ']
    show _ * ((1 - r ^ 2 * ‖y‖ ^ 2 / 4) * Real.sin (Real.pi / 2 * s) + r * y 0 * 0 +
      r * y 1 * 0) = _
    ring
  have hK : (arcDisc s r y).imK = (1 + r ^ 2 * ‖y‖ ^ 2 / 4)⁻¹ * (r * y 1) := by
    rw [arcDisc, hK']
    show _ * ((1 - r ^ 2 * ‖y‖ ^ 2 / 4) * 0 + r * y 0 * 0 + r * y 1 * 1) = _
    ring
  intro hx
  rcases coordinates_of_mem_singularSet_greatHopf hx with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h1, h2⟩
  · rw [hJ] at h
    exact absurd h (mul_pos hpos (mul_pos (by linarith) hsn)).ne'
  · rw [hre] at h
    exact absurd h (mul_pos hpos (mul_pos (by linarith) hc)).ne'
  · rw [hI] at h1
    rw [hK] at h2
    refine hy0 (eq_zero_of_coordinates ?_ ?_)
    · rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h hpos.ne'
      · exact (mul_eq_zero.1 h).resolve_left hr.ne'
    · rcases mul_eq_zero.1 h2 with h | h
      · exact absurd h hpos.ne'
      · exact (mul_eq_zero.1 h).resolve_left hr.ne'

/-- For `0 < r ≤ 1` the disc normal to the first circle at the point `i` meets the two circles
and the arc at its centre only. -/
theorem linkDisc_notMem_singularSet (hr : 0 < r) (hr1 : r ≤ 1) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : ‖y‖ ≤ 1) (hy0 : y ≠ 0) : linkDisc r y ∉ greatHopf.singularSet := by
  have hσ : r ^ 2 * ‖y‖ ^ 2 / 4 < 1 := by
    have h1 : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
    have h2 : ‖y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg y) hy
    nlinarith [sq_nonneg r, sq_nonneg ‖y‖]
  have hpos : (0 : ℝ) < (1 + r ^ 2 * ‖y‖ ^ 2 / 4)⁻¹ := by positivity
  obtain ⟨-, hI', hJ', hK'⟩ := stereoDisc_components (imUnit 0) (imUnit 1) (imUnit 2) r y
  have hI : (linkDisc r y).imI = (1 + r ^ 2 * ‖y‖ ^ 2 / 4)⁻¹ * (1 - r ^ 2 * ‖y‖ ^ 2 / 4) := by
    rw [linkDisc, hI']
    show _ * ((1 - r ^ 2 * ‖y‖ ^ 2 / 4) * 1 + r * y 0 * 0 + r * y 1 * 0) = _
    ring
  have hJ : (linkDisc r y).imJ = (1 + r ^ 2 * ‖y‖ ^ 2 / 4)⁻¹ * (r * y 0) := by
    rw [linkDisc, hJ']
    show _ * ((1 - r ^ 2 * ‖y‖ ^ 2 / 4) * 0 + r * y 0 * 1 + r * y 1 * 0) = _
    ring
  have hK : (linkDisc r y).imK = (1 + r ^ 2 * ‖y‖ ^ 2 / 4)⁻¹ * (r * y 1) := by
    rw [linkDisc, hK']
    show _ * ((1 - r ^ 2 * ‖y‖ ^ 2 / 4) * 0 + r * y 0 * 0 + r * y 1 * 1) = _
    ring
  have hI0 : (linkDisc r y).imI ≠ 0 := by
    rw [hI]
    exact (mul_pos hpos (by linarith)).ne'
  intro hx
  rcases coordinates_of_mem_singularSet_greatHopf hx with ⟨h1, h2⟩ | ⟨-, h⟩ | ⟨h, -⟩
  · rw [hJ] at h1
    rw [hK] at h2
    refine hy0 (eq_zero_of_coordinates ?_ ?_)
    · rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h hpos.ne'
      · exact (mul_eq_zero.1 h).resolve_left hr.ne'
    · rcases mul_eq_zero.1 h2 with h | h
      · exact absurd h hpos.ne'
      · exact (mul_eq_zero.1 h).resolve_left hr.ne'
  · exact hI0 h
  · exact hI0 h

/-- For `0 < r ≤ 1` the boundary circle of the disc normal to the arc lies in the complement of
the two circles and the arc. -/
theorem arcDisc_circle_mem_complement {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hr : 0 < r)
    (hr1 : r ≤ 1) (τ : ℝ) : arcDisc s r !₂[Real.cos τ, Real.sin τ] ∈ greatHopf.complement :=
  ⟨norm_arcDisc s r _, arcDisc_notMem_singularSet hs hr hr1 (norm_cos_sin τ).le fun h => by
    have := norm_cos_sin τ
    rw [h, norm_zero] at this
    exact zero_ne_one this⟩

/-- For `0 < r ≤ 1` the boundary circle of the disc normal to the first circle lies in the
complement of the two circles and the arc. -/
theorem linkDisc_circle_mem_complement (hr : 0 < r) (hr1 : r ≤ 1) (τ : ℝ) :
    linkDisc r !₂[Real.cos τ, Real.sin τ] ∈ greatHopf.complement :=
  ⟨norm_linkDisc r _, linkDisc_notMem_singularSet hr hr1 (norm_cos_sin τ).le fun h => by
    have := norm_cos_sin τ
    rw [h, norm_zero] at this
    exact zero_ne_one this⟩

/-! ### The discs are transverse to the arc and to the circle -/

/-- The disc normal to the arc is transverse to it: the two derivatives of the disc at its
centre and the velocity of the arc are linearly independent. -/
theorem linearIndependent_arcDisc (s : ℝ) (hr : r ≠ 0) :
    LinearIndependent ℝ ![fderiv ℝ (arcDisc s r) 0 (EuclideanSpace.single 0 1),
      fderiv ℝ (arcDisc s r) 0 (EuclideanSpace.single 1 1),
      toQuaternion (deriv greatHopf.arcCoe s)] := by
  have hd : deriv greatHopf.arcCoe s = !₂[-Real.sin (Real.pi / 2 * s) * (Real.pi / 2), 0,
      Real.cos (Real.pi / 2 * s) * (Real.pi / 2), 0] := (hasDerivAt_greatArc s).deriv
  have hT : toQuaternion (deriv greatHopf.arcCoe s) =
      ⟨-Real.sin (Real.pi / 2 * s) * (Real.pi / 2), 0,
        Real.cos (Real.pi / 2 * s) * (Real.pi / 2), 0⟩ := by
    rw [hd]
    rfl
  refine linearIndependent_fderiv_stereoDisc _ (norm_imUnit 0) (norm_imUnit 2)
    (by rw [inner_eq_components]; simp [imUnit]) (by rw [inner_eq_components, hT]; simp [imUnit])
    (by rw [inner_eq_components, hT]; simp [imUnit]) ?_ hr
  rw [hT]
  intro h
  have hpi := Real.pi_pos
  have h0 : -Real.sin (Real.pi / 2 * s) * (Real.pi / 2) = 0 :=
    congrArg (fun q : ℍ[ℝ] => q.re) h
  have h2 : Real.cos (Real.pi / 2 * s) * (Real.pi / 2) = 0 :=
    congrArg (fun q : ℍ[ℝ] => q.imJ) h
  have hs : Real.sin (Real.pi / 2 * s) = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · exact neg_eq_zero.1 h
    · exact absurd h (by positivity)
  have hc : Real.cos (Real.pi / 2 * s) = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact h
    · exact absurd h (by positivity)
  have := Real.sin_sq_add_cos_sq (Real.pi / 2 * s)
  rw [hs, hc] at this
  norm_num at this

/-- The disc normal to the first circle is transverse to it: the two derivatives of the disc at
its centre and the velocity of the circle are linearly independent. -/
theorem linearIndependent_linkDisc (hr : r ≠ 0) :
    LinearIndependent ℝ ![fderiv ℝ (linkDisc r) 0 (EuclideanSpace.single 0 1),
      fderiv ℝ (linkDisc r) 0 (EuclideanSpace.single 1 1),
      toQuaternion (deriv (fun u => (greatHopf.link 0 u : EuclideanSpace ℝ (Fin 4)))
        (Real.pi / 2))] := by
  have hd : deriv (fun u => (greatHopf.link 0 u : EuclideanSpace ℝ (Fin 4))) (Real.pi / 2) =
      !₂[-Real.sin (Real.pi / 2), Real.cos (Real.pi / 2), 0, 0] :=
    (hasDerivAt_greatCircle_zero (Real.pi / 2)).deriv
  have hT : toQuaternion (deriv (fun u => (greatHopf.link 0 u : EuclideanSpace ℝ (Fin 4)))
      (Real.pi / 2)) = ⟨-1, 0, 0, 0⟩ := by
    rw [hd, Real.sin_pi_div_two, Real.cos_pi_div_two]
    rfl
  refine linearIndependent_fderiv_stereoDisc _ (norm_imUnit 1) (norm_imUnit 2)
    (by rw [inner_eq_components]; simp [imUnit]) (by rw [inner_eq_components, hT]; simp [imUnit])
    (by rw [inner_eq_components, hT]; simp [imUnit]) ?_ hr
  rw [hT]
  intro h
  have h0 : (-1 : ℝ) = 0 := congrArg (fun q : ℍ[ℝ] => q.re) h
  norm_num at h0

end SingularInstanton
