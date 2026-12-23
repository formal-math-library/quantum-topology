/-
A radial diffeomorphism of the plane onto a disc which is linear near the origin.
-/
import Canon.Lemmas.HandleCalculus.Corner.SoftMax
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Shrinking linearly near the origin

* `HandleCalculus.softShrink ρ`: multiplies by a positive function of the norm, which is `ρ` in
  the disc of radius `1 / 2`, and maps the space onto part of the disc of radius `ρ`.
-/

open Set Function Topology
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E]

/-- The smooth positive part of `t - 1/2`. -/
def softPart (t : ℝ) : ℝ := (t - 1 / 2 + softAbs (1 / 4) (t - 1 / 2)) / 2

theorem contDiff_softPart : ContDiff ℝ ∞ softPart :=
  ((contDiff_id.sub contDiff_const).add
    ((contDiff_softAbs _).comp (contDiff_id.sub contDiff_const))).div_const 2

theorem softPart_nonneg (t : ℝ) : 0 ≤ softPart t := by
  have := abs_le.1 (abs_le_softAbs (by norm_num : (0 : ℝ) < 1 / 4) (t - 1 / 2))
  unfold softPart
  linarith

theorem softPart_eq_zero {t : ℝ} (ht : t ≤ 1 / 4) : softPart t = 0 := by
  rw [softPart, softAbs_eq_abs (by norm_num) (by rw [abs_of_nonpos (by linarith)]; linarith),
    abs_of_nonpos (by linarith)]
  ring

theorem lt_one_add_softPart (t : ℝ) : t < 1 + softPart t := by
  have := abs_le.1 (abs_le_softAbs (by norm_num : (0 : ℝ) < 1 / 4) (t - 1 / 2))
  unfold softPart
  linarith

theorem hasDerivAt_softPart (t : ℝ) :
    HasDerivAt softPart ((1 + softSign (1 / 4) (t - 1 / 2)) / 2) t := by
  have h := (((hasDerivAt_id t).sub_const (1 / 2)).add
    ((hasDerivAt_softAbs (1 / 4) (t - 1 / 2)).comp t
      ((hasDerivAt_id t).sub_const (1 / 2)))).div_const 2
  exact (h.congr_deriv (by simp)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => by simp [softPart])

/-- The value `1 + h t` exceeds `t h' t`, so that `t / (1 + h t)` increases. -/
theorem mul_deriv_softPart_lt (t : ℝ) : t * deriv softPart t < 1 + softPart t := by
  have h1 := abs_le_softAbs (by norm_num : (0 : ℝ) < 1 / 4) (t - 1 / 2)
  have h2 := abs_softSign_le_one (1 / 4) (t - 1 / 2)
  have h3 : (t - 1 / 2) * softSign (1 / 4) (t - 1 / 2) ≤ |t - 1 / 2| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h2)
  rw [(hasDerivAt_softPart t).deriv, softPart]
  nlinarith [(abs_le.1 h2).1, (abs_le.1 h2).2]

/-- The factor of the shrinking. -/
def softFactor (ρ : ℝ) (w : E) : ℝ := ρ / √(1 + softPart (‖w‖ ^ 2))

theorem softFactor_pos {ρ : ℝ} (hρ : 0 < ρ) (w : E) : 0 < softFactor ρ w :=
  div_pos hρ (Real.sqrt_pos.2 (by linarith [softPart_nonneg (‖w‖ ^ 2)]))

theorem softFactor_eq (ρ : ℝ) {w : E} (hw : ‖w‖ ≤ 1 / 2) : softFactor ρ w = ρ := by
  rw [softFactor, softPart_eq_zero (by nlinarith [norm_nonneg w]), add_zero, Real.sqrt_one,
    div_one]

variable [InnerProductSpace ℝ E]

/-- The shrinking. -/
def softShrink (ρ : ℝ) (w : E) : E := softFactor ρ w • w

theorem norm_softShrink_lt {ρ : ℝ} (hρ : 0 < ρ) (w : E) : ‖softShrink ρ w‖ < ρ := by
  rw [softShrink, norm_smul, Real.norm_of_nonneg (softFactor_pos hρ w).le, softFactor,
    div_mul_eq_mul_div]
  have h : 0 < √(1 + softPart (‖w‖ ^ 2)) :=
    Real.sqrt_pos.2 (by linarith [softPart_nonneg (‖w‖ ^ 2)])
  rw [div_lt_iff₀ h]
  refine mul_lt_mul_of_pos_left ?_ hρ
  rw [Real.lt_sqrt (norm_nonneg w)]
  exact lt_one_add_softPart _

theorem contDiff_softFactor (ρ : ℝ) : ContDiff ℝ ∞ (softFactor ρ : E → ℝ) := by
  have h : ∀ w : E, 0 < 1 + softPart (‖w‖ ^ 2) := fun w => by
    linarith [softPart_nonneg (‖w‖ ^ 2)]
  exact contDiff_const.div
    ((contDiff_const.add (contDiff_softPart.comp (contDiff_norm_sq ℝ))).sqrt fun w => (h w).ne')
    fun w => (Real.sqrt_pos.2 (h w)).ne'

theorem contDiff_softShrink (ρ : ℝ) : ContDiff ℝ ∞ (softShrink ρ : E → E) :=
  (contDiff_softFactor ρ).smul contDiff_id

theorem softShrink_injective {ρ : ℝ} (hρ : 0 < ρ) : Injective (softShrink ρ : E → E) := by
  set F : ℝ → ℝ := fun t => t / (1 + softPart t) with hF
  have hpos : ∀ t, 0 < 1 + softPart t := fun t => by linarith [softPart_nonneg t]
  have hmono : StrictMono F := strictMono_of_deriv_pos fun t => by
    rw [(show HasDerivAt F _ t from
        (hasDerivAt_id t).fun_div ((hasDerivAt_softPart t).const_add 1) (hpos t).ne').deriv,
      ← (hasDerivAt_softPart t).deriv]
    refine div_pos ?_ (pow_pos (hpos t) 2)
    simp only [id, one_mul]
    linarith [mul_deriv_softPart_lt t]
  intro v w h
  have hn := congrArg (fun x : E => ‖x‖ ^ 2) h
  have e : ∀ x : E, ‖softShrink ρ x‖ ^ 2 = ρ ^ 2 * F (‖x‖ ^ 2) := fun x => by
    rw [softShrink, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, softFactor, div_pow,
      Real.sq_sqrt (hpos _).le, hF]
    field_simp
  simp only [e] at hn
  have hn2 := hmono.injective (mul_left_cancel₀ (pow_pos hρ 2).ne' hn)
  have hv : softFactor ρ v = softFactor ρ w := by rw [softFactor, softFactor, hn2]
  rw [softShrink, softShrink, hv] at h
  exact smul_right_injective E (softFactor_pos hρ w).ne' h

variable [FiniteDimensional ℝ E]

theorem isLocalDiffeomorph_softShrink {ρ : ℝ} (hρ : 0 < ρ) :
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (softShrink ρ : E → E) := by
  intro w
  set q := √(1 + softPart (‖w‖ ^ 2)) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 (by linarith [softPart_nonneg (‖w‖ ^ 2)])
  have hd : HasFDerivAt (softShrink ρ : E → E)
      (softFactor ρ w • ContinuousLinearMap.id ℝ E +
        (fderiv ℝ (softFactor ρ : E → ℝ) w).smulRight w) w :=
    ((contDiff_softFactor ρ).differentiable (by simp) w).hasFDerivAt.smul (hasFDerivAt_id w)
  have hg : HasFDerivAt (softFactor ρ : E → ℝ)
      ((-(ρ * (deriv softPart (‖w‖ ^ 2) / (2 * q))) / q ^ 2) • ((2 : ℝ) • innerSL ℝ w)) w := by
    have h1 : HasDerivAt (fun t => ρ / √(1 + softPart t))
        (-(ρ * (deriv softPart (‖w‖ ^ 2) / (2 * q))) / q ^ 2) (‖w‖ ^ 2) := by
      have h2 := (((hasDerivAt_softPart (‖w‖ ^ 2)).const_add 1).sqrt
        (by linarith [softPart_nonneg (‖w‖ ^ 2)] : 1 + softPart (‖w‖ ^ 2) ≠ 0))
      have h3 := (hasDerivAt_const (‖w‖ ^ 2) ρ).fun_div h2 hq0.ne'
      refine h3.congr_deriv ?_
      rw [(hasDerivAt_softPart _).deriv]
      ring
    exact HasDerivAt.comp_hasFDerivAt (f := fun x : E => ‖x‖ ^ 2) w h1
      ((hasStrictFDerivAt_norm_sq w).hasFDerivAt.congr_fderiv (by ext; simp))
  rw [hg.fderiv] at hd
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall fun y => (contDiff_softShrink ρ).contMDiff y) ?_
  rw [mfderiv_eq_fderiv, hd.fderiv]
  have hinj : Injective
      (softFactor ρ w • ContinuousLinearMap.id ℝ E +
        ((-(ρ * (deriv softPart (‖w‖ ^ 2) / (2 * q))) / q ^ 2) •
          ((2 : ℝ) • innerSL ℝ w)).smulRight w) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul] at hv
    have hw := congrArg (fun x => ⟪w, x⟫) hv
    simp only [inner_add_right, inner_smul_right, inner_zero_right, real_inner_self_eq_norm_sq]
      at hw
    have hfac : 0 < softFactor ρ w +
        -(ρ * (deriv softPart (‖w‖ ^ 2) / (2 * q))) / q ^ 2 * (2 * ‖w‖ ^ 2) := by
      have e : softFactor ρ w +
          -(ρ * (deriv softPart (‖w‖ ^ 2) / (2 * q))) / q ^ 2 * (2 * ‖w‖ ^ 2) =
            ρ * (q ^ 2 - ‖w‖ ^ 2 * deriv softPart (‖w‖ ^ 2)) / q ^ 3 := by
        rw [softFactor, ← hq]
        field_simp
        ring
      rw [e]
      refine div_pos (mul_pos hρ ?_) (pow_pos hq0 3)
      rw [hq, Real.sq_sqrt (by linarith [softPart_nonneg (‖w‖ ^ 2)])]
      linarith [mul_deriv_softPart_lt (‖w‖ ^ 2)]
    have hwv : ⟪w, v⟫ = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_left hfac.ne'
      linear_combination hw
    rw [hwv, mul_zero, mul_zero, zero_smul, add_zero] at hv
    exact (smul_eq_zero.1 hv).resolve_left (softFactor_pos hρ w).ne'
  exact ⟨hinj, LinearMap.surjective_of_injective
    (f := ((softFactor ρ w • ContinuousLinearMap.id ℝ E + _ : E →L[ℝ] E) : E →ₗ[ℝ] E)) hinj⟩

end HandleCalculus

end
