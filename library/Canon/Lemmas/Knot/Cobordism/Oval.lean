/-
Ovals: the closed curves `p² = (q - a) (b - q) ν q` of the plane.
-/
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Ovals

For `a < b` and a smooth function `ν` that is positive on `[a, b]`, the curve
`p² = (q - a) (b - q) ν q` of the plane is an oval, parametrized by

`θ ↦ (r sin θ √(ν (m - r cos θ)), m - r cos θ)`, with `m = (a + b) / 2` and `r = (b - a) / 2`.

This file gives its regularity, its injectivity modulo the period, the fact that it fills the
curve, and the relation between its velocity and the derivative of
`g q = (q - a) (b - q) ν q`: the velocity `(p', q')` satisfies `g' = 2 n p'` with `n = √ν`,
while `p = n q'` by the parametrization; so it is a positive multiple of `(g', 2 p)`.

## Main definitions

* `Knot.ovalQ`, `Knot.ovalN`, `Knot.ovalP`: the coordinate `q`, the factor `n` and the
  coordinate `p` along the oval.
* `Knot.ovalCurve a b ν ε`: the oval in the plane `x₂ = 0` of `ℝ³`, multiplied by `ε`.
-/

open scoped ContDiff

noncomputable section

namespace Knot

variable {a b : ℝ} {ν : ℝ → ℝ}

/-- The coordinate `q` along the oval. -/
def ovalQ (a b θ : ℝ) : ℝ := (a + b) / 2 - (b - a) / 2 * Real.cos θ

/-- The factor `n = √(ν q)` along the oval. -/
def ovalN (a b : ℝ) (ν : ℝ → ℝ) (θ : ℝ) : ℝ := Real.sqrt (ν (ovalQ a b θ))

/-- The coordinate `p` along the oval. -/
def ovalP (a b : ℝ) (ν : ℝ → ℝ) (θ : ℝ) : ℝ := (b - a) / 2 * Real.sin θ * ovalN a b ν θ

/-- The derivative of the coordinate `p` along the oval. -/
def ovalP' (a b : ℝ) (ν : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (b - a) / 2 * Real.cos θ * ovalN a b ν θ + (b - a) / 2 * Real.sin θ * deriv (ovalN a b ν) θ

/-- The oval `p² = (q - a) (b - q) ν q` in the plane `x₂ = 0` of `ℝ³`, multiplied by `ε`. -/
def ovalCurve (a b : ℝ) (ν : ℝ → ℝ) (ε θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[ε * ovalP a b ν θ, ε * ovalQ a b θ, 0]

theorem ovalQ_mem (hab : a < b) (θ : ℝ) : ovalQ a b θ ∈ Set.Icc a b := by
  have h1 := Real.neg_one_le_cos θ
  have h2 := Real.cos_le_one θ
  unfold ovalQ
  constructor <;> nlinarith

theorem ovalQ_mul (a b θ : ℝ) :
    (ovalQ a b θ - a) * (b - ovalQ a b θ) = ((b - a) / 2) ^ 2 * Real.sin θ ^ 2 := by
  have h := Real.sin_sq_add_cos_sq θ
  have hs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith
  rw [hs, ovalQ]
  ring

theorem contDiff_ovalQ (a b : ℝ) : ContDiff ℝ ∞ (ovalQ a b) := by
  unfold ovalQ
  exact contDiff_const.sub (contDiff_const.mul Real.contDiff_cos)

theorem hasDerivAt_ovalQ (a b θ : ℝ) :
    HasDerivAt (ovalQ a b) ((b - a) / 2 * Real.sin θ) θ := by
  have h := ((Real.hasDerivAt_cos θ).const_mul ((b - a) / 2)).const_sub ((a + b) / 2)
  exact h.congr_deriv (by ring)

section Positive

variable (hab : a < b) (hν : ContDiff ℝ ∞ ν) (hpos : ∀ q ∈ Set.Icc a b, 0 < ν q)

include hab hpos in
theorem ovalN_pos (θ : ℝ) : 0 < ovalN a b ν θ :=
  Real.sqrt_pos.2 (hpos _ (ovalQ_mem hab θ))

include hab hpos in
theorem ovalN_sq (θ : ℝ) : ovalN a b ν θ ^ 2 = ν (ovalQ a b θ) :=
  Real.sq_sqrt (hpos _ (ovalQ_mem hab θ)).le

include hab hν hpos in
theorem contDiff_ovalN : ContDiff ℝ ∞ (ovalN a b ν) :=
  (hν.comp (contDiff_ovalQ a b)).sqrt fun θ => (hpos _ (ovalQ_mem hab θ)).ne'

include hab hν hpos in
theorem contDiff_ovalP : ContDiff ℝ ∞ (ovalP a b ν) :=
  (contDiff_const.mul Real.contDiff_sin).mul (contDiff_ovalN hab hν hpos)

include hab hν hpos in
theorem contDiff_ovalCurve (ε : ℝ) : ContDiff ℝ ∞ (ovalCurve a b ν ε) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.mul (contDiff_ovalP hab hν hpos)
  · exact contDiff_const.mul (contDiff_ovalQ a b)
  · exact contDiff_const

theorem periodic_ovalCurve (a b : ℝ) (ν : ℝ → ℝ) (ε : ℝ) :
    Function.Periodic (ovalCurve a b ν ε) (2 * Real.pi) := by
  intro θ
  simp [ovalCurve, ovalP, ovalN, ovalQ]

include hab hν hpos in
theorem hasDerivAt_ovalP (θ : ℝ) : HasDerivAt (ovalP a b ν) (ovalP' a b ν θ) θ := by
  have hn : HasDerivAt (ovalN a b ν) (deriv (ovalN a b ν) θ) θ :=
    ((contDiff_ovalN hab hν hpos).differentiable (by simp)).differentiableAt.hasDerivAt
  have h := ((Real.hasDerivAt_sin θ).const_mul ((b - a) / 2)).mul hn
  exact h.congr_deriv (by unfold ovalP'; ring)

include hab hν hpos in
theorem hasDerivAt_ovalCurve (ε θ : ℝ) :
    HasDerivAt (ovalCurve a b ν ε)
      !₂[ε * ovalP' a b ν θ, ε * ((b - a) / 2 * Real.sin θ), 0] θ := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact (hasDerivAt_ovalP hab hν hpos θ).const_mul ε
  · exact (hasDerivAt_ovalQ a b θ).const_mul ε
  · exact hasDerivAt_const θ (0 : ℝ)

include hab hν hpos in
/-- The velocity of an oval vanishes nowhere. -/
theorem deriv_ovalCurve_ne_zero {ε : ℝ} (hε : ε ≠ 0) (θ : ℝ) :
    deriv (ovalCurve a b ν ε) θ ≠ 0 := by
  rw [(hasDerivAt_ovalCurve hab hν hpos ε θ).deriv]
  intro h
  have h0 : ε * ovalP' a b ν θ = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    simpa using this
  have h1 : ε * ((b - a) / 2 * Real.sin θ) = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    simpa using this
  have hr : (b - a) / 2 ≠ 0 := by
    have : 0 < (b - a) / 2 := by linarith
    exact this.ne'
  have hs : Real.sin θ = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h hε
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h hr
      · exact h
  have hp : ovalP' a b ν θ = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h hε
    · exact h
  rw [ovalP', hs, mul_zero, zero_mul, add_zero] at hp
  have hc : Real.cos θ = 0 := by
    rcases mul_eq_zero.1 hp with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h hr
      · exact h
    · exact absurd h (ovalN_pos hab hpos θ).ne'
  have := Real.sin_sq_add_cos_sq θ
  rw [hs, hc] at this
  norm_num at this

include hab hpos in
/-- An oval is injective modulo the period. -/
theorem ovalCurve_injective {ε : ℝ} (hε : ε ≠ 0) {θ θ' : ℝ}
    (h : ovalCurve a b ν ε θ = ovalCurve a b ν ε θ') : ∃ k : ℤ, θ - θ' = k * (2 * Real.pi) := by
  have hr : 0 < (b - a) / 2 := by linarith
  have h1 : ε * ovalQ a b θ = ε * ovalQ a b θ' := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    simpa [ovalCurve] using this
  have hq : ovalQ a b θ = ovalQ a b θ' := mul_left_cancel₀ hε h1
  have hc : Real.cos θ = Real.cos θ' := by
    unfold ovalQ at hq
    have : (b - a) / 2 * Real.cos θ = (b - a) / 2 * Real.cos θ' := by linarith
    exact mul_left_cancel₀ hr.ne' this
  have h0 : ε * ovalP a b ν θ = ε * ovalP a b ν θ' := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    simpa [ovalCurve] using this
  have hp : ovalP a b ν θ = ovalP a b ν θ' := mul_left_cancel₀ hε h0
  have hn : ovalN a b ν θ = ovalN a b ν θ' := by
    rw [ovalN, ovalN, hq]
  have hs : Real.sin θ = Real.sin θ' := by
    unfold ovalP at hp
    rw [hn] at hp
    have hpos' := ovalN_pos hab hpos θ'
    have : (b - a) / 2 * Real.sin θ = (b - a) / 2 * Real.sin θ' :=
      mul_right_cancel₀ hpos'.ne' hp
    exact mul_left_cancel₀ hr.ne' this
  exact exists_int_sub_eq_of_cos_eq_of_sin_eq hc hs

include hab hpos in
/-- The points of the oval lie on the curve `p² = (q - a) (b - q) ν q`. -/
theorem ovalP_sq (θ : ℝ) :
    ovalP a b ν θ ^ 2 = (ovalQ a b θ - a) * (b - ovalQ a b θ) * ν (ovalQ a b θ) := by
  rw [ovalQ_mul, ← ovalN_sq hab hpos θ, ovalP]
  ring

include hab in
/-- Every point of the curve `p² = (q - a) (b - q) ν q` at which `ν` is positive is a point of
the oval. -/
theorem exists_oval_eq {p q : ℝ} (hνq : 0 < ν q)
    (h : p ^ 2 = (q - a) * (b - q) * ν q) : ∃ θ : ℝ, ovalP a b ν θ = p ∧ ovalQ a b θ = q := by
  have hr : 0 < (b - a) / 2 := by linarith
  have hn : 0 < Real.sqrt (ν q) := Real.sqrt_pos.2 hνq
  have hn2 : Real.sqrt (ν q) ^ 2 = ν q := Real.sq_sqrt hνq.le
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
  have hxy : (((a + b) / 2 - q) / ((b - a) / 2)) ^ 2 +
      (p / ((b - a) / 2 * Real.sqrt (ν q))) ^ 2 = 1 := by
    have e1 : (p / ((b - a) / 2 * Real.sqrt (ν q))) ^ 2 =
        (q - a) * (b - q) / ((b - a) / 2) ^ 2 := by
      rw [div_pow, mul_pow, hn2, h]
      field_simp
    rw [e1]
    field_simp
    ring
  obtain ⟨θ, hc, hs⟩ := exists_cos_eq_sin_eq hxy
  have hQ : ovalQ a b θ = q := by
    rw [ovalQ, hc]
    field_simp
    ring
  refine ⟨θ, ?_, hQ⟩
  rw [ovalP, ovalN, hQ, hs]
  field_simp

include hab hpos in
/-- The points of an oval with `ε = ± 1` are the points of the plane `x₂ = 0` with `ε x₁` between
`a` and `b` and with `x₀² = (ε x₁ - a) (b - ε x₁) ν (ε x₁)`. -/
theorem exists_ovalCurve_eq_iff {ε : ℝ} (hε : ε ^ 2 = 1) (x : EuclideanSpace ℝ (Fin 3)) :
    (∃ θ, ovalCurve a b ν ε θ = x) ↔
      x 2 = 0 ∧ ε * x 1 ∈ Set.Icc a b ∧
        x 0 ^ 2 = (ε * x 1 - a) * (b - ε * x 1) * ν (ε * x 1) := by
  have hεε : ε * ε = 1 := by rw [← sq]; exact hε
  constructor
  · rintro ⟨θ, rfl⟩
    have h1 : ε * ovalCurve a b ν ε θ 1 = ovalQ a b θ := by
      have : ovalCurve a b ν ε θ 1 = ε * ovalQ a b θ := by simp [ovalCurve]
      rw [this, ← mul_assoc, hεε, one_mul]
    have h0 : ovalCurve a b ν ε θ 0 = ε * ovalP a b ν θ := by simp [ovalCurve]
    refine ⟨by simp [ovalCurve], ?_, ?_⟩
    · rw [h1]
      exact ovalQ_mem hab θ
    · rw [h1, ← ovalP_sq hab hpos θ, h0, mul_pow, hε, one_mul]
  · rintro ⟨h2, hmem, h0⟩
    have hp : (ε * x 0) ^ 2 = (ε * x 1 - a) * (b - ε * x 1) * ν (ε * x 1) := by
      rw [mul_pow, hε, one_mul, h0]
    obtain ⟨θ, hP, hQ⟩ := exists_oval_eq hab (hpos _ hmem) hp
    refine ⟨θ, ?_⟩
    ext i
    fin_cases i
    · have : ovalCurve a b ν ε θ 0 = ε * ovalP a b ν θ := by simp [ovalCurve]
      show ovalCurve a b ν ε θ 0 = x 0
      rw [this, hP, ← mul_assoc, hεε, one_mul]
    · have : ovalCurve a b ν ε θ 1 = ε * ovalQ a b θ := by simp [ovalCurve]
      show ovalCurve a b ν ε θ 1 = x 1
      rw [this, hQ, ← mul_assoc, hεε, one_mul]
    · have : ovalCurve a b ν ε θ 2 = 0 := by simp [ovalCurve]
      show ovalCurve a b ν ε θ 2 = x 2
      rw [this, h2]

include hab hν hpos in
/-- The velocity of an oval and the derivative of `g q = (q - a) (b - q) ν q`:
`g' = 2 n p'`. -/
theorem deriv_eq_two_mul_ovalN_mul {g : ℝ → ℝ} (hg : ∀ q, g q = (q - a) * (b - q) * ν q)
    (θ : ℝ) : deriv g (ovalQ a b θ) = 2 * ovalN a b ν θ * ovalP' a b ν θ := by
  set q₀ := ovalQ a b θ with hq₀
  have hνd : HasDerivAt ν (deriv ν q₀) q₀ :=
    (hν.differentiable (by simp)).differentiableAt.hasDerivAt
  have hR : HasDerivAt (fun q : ℝ => (q - a) * (b - q)) (1 * (b - q₀) + (q₀ - a) * (-1)) q₀ :=
    ((hasDerivAt_id' q₀).sub_const a).mul ((hasDerivAt_id' q₀).const_sub b)
  have hgd : HasDerivAt g ((1 * (b - q₀) + (q₀ - a) * (-1)) * ν q₀ +
      (q₀ - a) * (b - q₀) * deriv ν q₀) q₀ := by
    have hfun : g = fun q => (q - a) * (b - q) * ν q := funext hg
    rw [hfun]
    exact hR.mul hνd
  rw [hgd.deriv]
  -- the derivative of `n² = ν ∘ q`
  have hn : HasDerivAt (ovalN a b ν) (deriv (ovalN a b ν) θ) θ :=
    ((contDiff_ovalN hab hν hpos).differentiable (by simp)).differentiableAt.hasDerivAt
  have hn2 : HasDerivAt (fun θ => ovalN a b ν θ ^ 2)
      (2 * ovalN a b ν θ * deriv (ovalN a b ν) θ) θ := by
    have hfun : (fun θ => ovalN a b ν θ ^ 2) = fun θ => ovalN a b ν θ * ovalN a b ν θ :=
      funext fun θ => sq _
    rw [hfun]
    exact (hn.mul hn).congr_deriv (by ring)
  have hνq : HasDerivAt (fun θ => ν (ovalQ a b θ)) (deriv ν q₀ * ((b - a) / 2 * Real.sin θ)) θ :=
    hνd.comp θ (hasDerivAt_ovalQ a b θ)
  have hfe : (fun θ => ovalN a b ν θ ^ 2) = fun θ => ν (ovalQ a b θ) :=
    funext fun θ => ovalN_sq hab hpos θ
  rw [hfe] at hn2
  have hkey : 2 * ovalN a b ν θ * deriv (ovalN a b ν) θ =
      deriv ν q₀ * ((b - a) / 2 * Real.sin θ) := hn2.unique hνq
  have hmul := ovalQ_mul a b θ
  rw [← hq₀] at hmul
  have hsq := ovalN_sq hab hpos θ
  rw [← hq₀] at hsq
  have hlin : 1 * (b - q₀) + (q₀ - a) * (-1) = 2 * ((b - a) / 2 * Real.cos θ) := by
    rw [hq₀, ovalQ]
    ring
  rw [hlin, hmul, ovalP', ← hsq]
  have : 2 * ovalN a b ν θ * ((b - a) / 2 * Real.cos θ * ovalN a b ν θ +
      (b - a) / 2 * Real.sin θ * deriv (ovalN a b ν) θ) =
      2 * ((b - a) / 2 * Real.cos θ) * ovalN a b ν θ ^ 2 +
        (b - a) / 2 * Real.sin θ * (2 * ovalN a b ν θ * deriv (ovalN a b ν) θ) := by ring
  rw [this, hkey]
  ring

end Positive

end Knot
