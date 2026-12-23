import Canon.Lemmas.Analysis.ParametricInterval
import Canon.Lemmas.Skein.SameBands.LiftedCurves

/-!
# Chords of a plane curve around a Möbius strip

A plane curve `γ` with `γ (t + 1) = ((γ t).1 + 2π, -(γ t).2)` goes once around a Möbius strip.
The chord between two of its points, divided by the difference of the parameters, depends
smoothly on both of them and becomes the velocity when they meet. If the curve is injective with
nowhere vanishing velocity, no chord vanishes.

## Main definitions and results

* `Published2.Links.BandLink.secant`: the chord divided by the difference of the parameters.
* `Published2.Links.BandLink.secant_ne_zero`: it does not vanish on an embedded curve.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Published2.Links.BandLink

/-- The chord of a plane curve between two parameters, divided by their difference. -/
def secant (γ : ℝ → ℝ × ℝ) (a b : ℝ) : ℝ × ℝ :=
  ∫ x in (0 : ℝ)..1, deriv γ (a + x * (b - a))

variable {γ : ℝ → ℝ × ℝ}

/-- The chord of a smooth curve depends smoothly on its two ends. -/
theorem contDiff_secant (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => secant γ q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
  have h2 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => deriv γ (q.1.1 + q.2 * (q.1.2 - q.1.1)) :=
    h1.comp (by fun_prop)
  exact contDiffOn_univ.1 (ParametricInterval.contDiffOn_integral isOpen_univ h2.contDiffOn)

/-- A chord with equal ends is the velocity. -/
@[simp]
theorem secant_self (γ : ℝ → ℝ × ℝ) (a : ℝ) : secant γ a a = deriv γ a := by
  simp [secant]

/-- The chord times the difference of the parameters is the difference of the points. -/
theorem smul_secant (hγ : ContDiff ℝ ∞ γ) (a b : ℝ) : (b - a) • secant γ a b = γ b - γ a := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => γ (a + x * (b - a)))
      ((b - a) • deriv γ (a + x * (b - a))) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => a + x * (b - a)) (b - a) x := by
      simpa using ((hasDerivAt_id x).mul_const (b - a)).const_add a
    exact ((hγ.differentiable (by simp) _).hasDerivAt).scomp x h1
  have h1 : Continuous (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2.continuous
  have h2 : Continuous fun x : ℝ => (b - a) • deriv γ (a + x * (b - a)) :=
    (h1.comp (by fun_prop)).const_smul (b - a)
  rw [secant, ← intervalIntegral.integral_smul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (h2.intervalIntegrable 0 1)]
  simp

/-- **No chord of an embedded curve vanishes.** -/
theorem secant_ne_zero (hγ : ContDiff ℝ ∞ γ) (hinj : Injective γ) (h0 : ∀ t, deriv γ t ≠ 0)
    (a b : ℝ) : secant γ a b ≠ 0 := by
  rcases eq_or_ne a b with rfl | hab
  · rw [secant_self]
    exact h0 a
  · intro h
    have := smul_secant hγ a b
    rw [h, smul_zero] at this
    exact hab (hinj (sub_eq_zero.1 this.symm)).symm

/-- The chord has a negative second coordinate when the curve is lower at its later end. -/
theorem secant_snd_neg (hγ : ContDiff ℝ ∞ γ) {a b : ℝ} (hab : a < b) (h : (γ b).2 < (γ a).2) :
    (secant γ a b).2 < 0 := by
  have h1 := congrArg Prod.snd (smul_secant hγ a b)
  simp only [Prod.smul_snd, smul_eq_mul, Prod.snd_sub] at h1
  by_contra h2
  have := mul_nonneg (sub_nonneg.2 hab.le) (not_lt.1 h2)
  linarith

/-- The velocity of a curve around the strip after going once around. -/
theorem deriv_add_one_of_glide (hγ : Differentiable ℝ γ)
    (h1 : ∀ t, γ (t + 1) = ((γ t).1 + 2 * Real.pi, -(γ t).2)) (t : ℝ) :
    deriv γ (t + 1) = ((deriv γ t).1, -(deriv γ t).2) := by
  have hd := (hγ t).hasDerivAt
  have h2 : HasDerivAt (fun t => γ (t + 1)) ((deriv γ t).1, -(deriv γ t).2) t := by
    rw [funext h1]
    exact ((hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t hd |>.add_const _).prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t hd).neg
  rw [← h2.deriv, deriv_comp_add_const]

/-- A chord of a curve around the strip after going once around. -/
theorem secant_add_one (hγ : ContDiff ℝ ∞ γ)
    (h1 : ∀ t, γ (t + 1) = ((γ t).1 + 2 * Real.pi, -(γ t).2)) (a b : ℝ) :
    secant γ (a + 1) (b + 1) = ((secant γ a b).1, -(secant γ a b).2) := by
  have hc : Continuous fun x : ℝ => deriv γ (a + x * (b - a)) :=
    ((contDiff_infty_iff_deriv.1 hγ).2.continuous).comp (by fun_prop)
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : ∀ q : ℝ × ℝ, L q = (q.1, -q.2) := fun q => rfl
  have h2 : ∀ x : ℝ, deriv γ (a + 1 + x * (b + 1 - (a + 1))) = L (deriv γ (a + x * (b - a))) :=
    fun x => by
      rw [hL, ← deriv_add_one_of_glide (hγ.differentiable (by simp)) h1]
      congr 1
      ring
  rw [secant, funext h2, L.intervalIntegral_comp_comm (hc.intervalIntegrable 0 1), hL]
  rfl

/-- The chord that goes once around the strip. -/
theorem secant_once (hγ : ContDiff ℝ ∞ γ)
    (h1 : ∀ t, γ (t + 1) = ((γ t).1 + 2 * Real.pi, -(γ t).2)) (a : ℝ) :
    secant γ a (a + 1) = (2 * Real.pi, -2 * (γ a).2) := by
  have h := smul_secant hγ a (a + 1)
  rw [add_sub_cancel_left, one_smul, h1] at h
  rw [h]
  ext
  · simp
  · simp only [Prod.snd_sub]
    ring

end Published2.Links.BandLink
