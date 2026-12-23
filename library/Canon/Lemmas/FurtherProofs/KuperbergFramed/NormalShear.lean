/-
The shear which moves a vector to its component along another one.
-/
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.Topology.Algebra.Module.Determinant

/-!
# Shears along a hyperplane

Let `n` and `x` be vectors with `⟪n, x⟫ ≠ 0`.  The vectors on the segment from `x` to the component
of `x` along `n` have the same component along `n`, and a shear along the hyperplane orthogonal to
`n` takes them to `x`.  It has determinant one and keeps all components along `n`.

## Main definitions

* `FurtherProofs.KuperbergFramed.normalMix`: the vectors on the segment.
* `FurtherProofs.KuperbergFramed.normalShear`: the shear.

## Main results

* `FurtherProofs.KuperbergFramed.normalShear_normalMix`: the shear takes them to `x`.
* `FurtherProofs.KuperbergFramed.inner_normalMix_lt_norm`: their directions are in the cone of `x`
  and `n`.
-/

open Set

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n x e : E} {θ : ℝ}

/-- The vectors on the segment from `x` to its component along `n`. -/
def normalMix (n x : E) (θ : ℝ) : E := (1 - θ) • x + (θ * inner ℝ n x * (‖n‖ ^ 2)⁻¹) • n

/-- The shear along the hyperplane orthogonal to `n` which takes `normalMix n x θ` to `x`. -/
def normalShear (n x : E) (θ : ℝ) : E →L[ℝ] E :=
  1 + θ • (innerSL ℝ n).smulRight ((inner ℝ n x)⁻¹ • x - (‖n‖ ^ 2)⁻¹ • n)

/-- The value of the shear. -/
theorem normalShear_apply (v : E) : normalShear n x θ v =
    v + (θ * inner ℝ n v) • ((inner ℝ n x)⁻¹ • x - (‖n‖ ^ 2)⁻¹ • n) := by
  simp [normalShear, smul_smul]

/-- The shear by nothing. -/
theorem normalShear_zero : normalShear n x 0 = 1 := by simp [normalShear]

/-- A vector to which another one is not orthogonal does not vanish. -/
theorem norm_sq_ne_zero_of_inner (h : inner ℝ n x ≠ 0) : ‖n‖ ^ 2 ≠ 0 := by
  refine pow_ne_zero 2 (norm_ne_zero_iff.2 fun h0 => h ?_)
  rw [h0, inner_zero_left]

/-- The direction of the shear is orthogonal to `n`. -/
theorem inner_normalShear_direction (h : inner ℝ n x ≠ 0) :
    inner ℝ n ((inner ℝ n x)⁻¹ • x - (‖n‖ ^ 2)⁻¹ • n) = 0 := by
  rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
    inv_mul_cancel₀ h, inv_mul_cancel₀ (norm_sq_ne_zero_of_inner h), sub_self]

/-- The shear keeps the components along `n`. -/
theorem inner_normalShear (h : inner ℝ n x ≠ 0 ∨ θ = 0) (v : E) :
    inner ℝ n (normalShear n x θ v) = inner ℝ n v := by
  rcases h with h | rfl
  · rw [normalShear_apply, inner_add_right, inner_smul_right, inner_normalShear_direction h,
      mul_zero, add_zero]
  · rw [normalShear_zero]
    rfl

/-- The shear has determinant one. -/
theorem det_normalShear [FiniteDimensional ℝ E] (h : inner ℝ n x ≠ 0 ∨ θ = 0) :
    (normalShear n x θ).det = 1 := by
  rcases h with h | rfl
  · have h1 : (normalShear n x θ : E →ₗ[ℝ] E) = LinearMap.transvection (innerSL ℝ n : E →ₗ[ℝ] ℝ)
        (θ • ((inner ℝ n x)⁻¹ • x - (‖n‖ ^ 2)⁻¹ • n)) := by
      refine LinearMap.ext fun v => ?_
      rw [LinearMap.transvection.apply]
      refine (normalShear_apply v).trans ?_
      rw [smul_smul, mul_comm θ]
      rfl
    rw [ContinuousLinearMap.det, h1, LinearMap.transvection.det]
    simp [inner_normalShear_direction h]
  · rw [normalShear_zero]
    exact LinearMap.det_id

/-- The vectors on the segment have one component along `n`. -/
theorem inner_normalMix (h : inner ℝ n x ≠ 0) : inner ℝ n (normalMix n x θ) = inner ℝ n x := by
  rw [normalMix, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
    mul_assoc, inv_mul_cancel₀ (norm_sq_ne_zero_of_inner h)]
  ring

/-- **The shear takes the vectors on the segment to its start.** -/
theorem normalShear_normalMix (h : inner ℝ n x ≠ 0) :
    normalShear n x θ (normalMix n x θ) = x := by
  rw [normalShear_apply, inner_normalMix h, normalMix, smul_sub, smul_smul, smul_smul,
    mul_assoc θ _ (inner ℝ n x)⁻¹, mul_inv_cancel₀ h]
  module

/-- The end of the segment is a multiple of `n`, and so are all its vectors if one of them is. -/
theorem normalMix_eq_smul (h : inner ℝ n x ≠ 0) (hx : θ = 1 ∨ ∃ c : ℝ, x = c • n) :
    normalMix n x θ = (inner ℝ n x * (‖n‖ ^ 2)⁻¹) • n := by
  rcases hx with rfl | ⟨c, rfl⟩
  · rw [normalMix, sub_self, zero_smul, zero_add, one_mul]
  · have h1 : inner ℝ n (c • n) * (‖n‖ ^ 2)⁻¹ = c := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, mul_assoc,
        mul_inv_cancel₀ (norm_sq_ne_zero_of_inner h), mul_one]
    rw [normalMix, mul_assoc, h1]
    module

/-- A vector is longer than its component along a unit vector of another direction. -/
theorem inner_lt_norm_of_ne (he : ‖e‖ = 1) {v : E} (h : ∀ c : ℝ, 0 ≤ c → v ≠ c • e) :
    inner ℝ e v < ‖v‖ := by
  refine lt_of_not_ge fun hv => h ‖v‖ (norm_nonneg v) ?_
  have h1 := inner_eq_norm_mul_iff_real.1 ((real_inner_le_norm e v).antisymm
    (by rwa [he, one_mul]))
  rw [he, one_smul] at h1
  exact h1.symm

/-- **The vectors on the segment** do not point to a unit vector outside the cone of `x` and `n`. -/
theorem inner_normalMix_lt_norm (he : ‖e‖ = 1) (h : 0 < inner ℝ n x) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (h0 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a • x + b • n ≠ e) :
    inner ℝ e (normalMix n x θ) < ‖normalMix n x θ‖ := by
  refine inner_lt_norm_of_ne he fun c hc h1 => ?_
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h2 := inner_normalMix (θ := θ) h.ne'
    rw [h1, zero_smul, inner_zero_right] at h2
    exact h.ne h2
  refine h0 (c⁻¹ * (1 - θ)) (c⁻¹ * (θ * inner ℝ n x * (‖n‖ ^ 2)⁻¹))
    (mul_nonneg (inv_nonneg.2 hc) (sub_nonneg.2 hθ.2)) (mul_nonneg (inv_nonneg.2 hc)
      (mul_nonneg (mul_nonneg hθ.1 h.le) (inv_nonneg.2 (sq_nonneg _)))) ?_
  rw [mul_smul, mul_smul, ← smul_add]
  refine (congrArg (c⁻¹ • ·) h1).trans ?_
  rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]

variable {T : Type*} [TopologicalSpace T] {f k : T → E} {b : T → ℝ} {a : T}

/-- The shear is continuous. -/
theorem continuousAt_normalShear (hf : ContinuousAt f a) (hk : ContinuousAt k a)
    (hb : ContinuousAt b a) (h : inner ℝ (f a) (k a) ≠ 0) :
    ContinuousAt (fun q => normalShear (f q) (k q) (b q)) a := by
  have h1 : ContinuousAt (fun q => (inner ℝ (f q) (k q))⁻¹ • k q - (‖f q‖ ^ 2)⁻¹ • f q) a :=
    (((hf.inner hk).inv₀ h).smul hk).sub
      (((hf.norm.pow 2).inv₀ (norm_sq_ne_zero_of_inner h)).smul hf)
  have h2 : ContinuousAt (fun q => innerSL ℝ (f q)) a :=
    (innerSL ℝ).continuous.continuousAt.comp hf
  have h3 := ((ContinuousLinearMap.smulRightL ℝ E E).continuous.continuousAt.comp h2).clm_apply h1
  exact continuousAt_const.add (hb.smul h3)

/-- The vectors on the segment are continuous. -/
theorem continuousAt_normalMix (hf : ContinuousAt f a) (hk : ContinuousAt k a)
    (hb : ContinuousAt b a) (h : inner ℝ (f a) (k a) ≠ 0) :
    ContinuousAt (fun q => normalMix (f q) (k q) (b q)) a :=
  ((continuousAt_const.sub hb).smul hk).add (((hb.mul (hf.inner hk)).mul
    ((hf.norm.pow 2).inv₀ (norm_sq_ne_zero_of_inner h))).smul hf)

end FurtherProofs.KuperbergFramed

end
