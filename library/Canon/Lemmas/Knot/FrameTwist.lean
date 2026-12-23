/-
Loops of frames of the plane: smooth logarithms of periodic functions, and the deformation of a
periodic frame to a rotating frame.
-/
import Canon.Lemmas.Knot.TubeFamily
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Periodic frames of the plane

A tube around a knot is determined, up to isotopy of the curves it carries, by the way its discs
turn around the core.  This file treats the linear part of that statement.

* `Knot.exists_periodic_log`: a smooth, nowhere vanishing, `2π`-periodic function `a : ℝ → ℂ` is
  `t ↦ e^{g t} e^{ikt}` for an integer `k`, its winding number, and a smooth periodic `g`.
* `Knot.exists_frame_twist_of_pos`: a smooth periodic frame `(a t, b t)` of the plane that is
  positively oriented can be deformed, through such frames, to the rotating frame
  `(e^{ikt}, i e^{ikt})`.
* `Knot.exists_isCoreFamily_frame_twist`: the maps of the solid torus that are linear on every
  disc, `(t, w) ↦ (t, re w · a t + im w · b t)` for a periodic frame `(a, b)`, are joined by a
  core family to a twist `(t, w) ↦ (t, e^{ikt} w)` or to a twist after the reflection of the
  discs, according to the orientation of the frame.
-/

open scoped ContDiff
open Real

noncomputable section

namespace Knot

/-- A smooth nowhere vanishing `2π`-periodic function `a : ℝ → ℂ` is `t ↦ e^{g t} e^{ikt}` for
an integer `k`, the winding number of `a` around the origin, and a smooth `2π`-periodic
function `g`. -/
theorem exists_periodic_log {a : ℝ → ℂ} (ha : ContDiff ℝ ∞ a) (h0 : ∀ t, a t ≠ 0)
    (hper : ∀ t, a (t + 2 * π) = a t) :
    ∃ (k : ℤ) (g : ℝ → ℂ), ContDiff ℝ ∞ g ∧ (∀ t, g (t + 2 * π) = g t) ∧
      ∀ t, a t = Complex.exp (g t) * Complex.exp (k * t * Complex.I) := by
  have hda : Differentiable ℝ a := ha.differentiable (by simp)
  have hφ : ContDiff ℝ ∞ fun t => deriv a t / a t := by
    simp only [div_eq_mul_inv]
    exact (contDiff_infty_iff_deriv.1 ha).2.mul (ha.inv h0)
  set φ : ℝ → ℂ := fun t => deriv a t / a t with hφdef
  set h : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, φ s with hhdef
  have hh : ∀ t, HasDerivAt h (φ t) t := fun t =>
    (hφ.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hhd : Differentiable ℝ h := fun t => (hh t).differentiableAt
  have hhs : ContDiff ℝ ∞ h := by
    refine contDiff_infty_iff_deriv.2 ⟨hhd, ?_⟩
    have : deriv h = φ := funext fun t => (hh t).deriv
    rw [this]
    exact hφ
  set c₀ : ℂ := Complex.log (a 0) with hc₀
  have hc : Complex.exp c₀ = a 0 := Complex.exp_log (h0 0)
  -- `a = exp (h + c₀)`: the quotient has derivative zero
  have hF : ∀ t, HasDerivAt (fun t => a t * Complex.exp (-(h t + c₀))) 0 t := by
    intro t
    have h1 : HasDerivAt (fun t => -(h t + c₀)) (-(φ t)) t := ((hh t).add_const c₀).neg
    have h2 := (hda t).hasDerivAt.mul h1.cexp
    have hz : deriv a t * Complex.exp (-(h t + c₀)) +
        a t * (Complex.exp (-(h t + c₀)) * -φ t) = 0 := by
      have hφt : φ t = deriv a t / a t := rfl
      rw [hφt]
      field_simp [h0 t]
      ring
    rw [hz] at h2
    exact h2
  have hconst : ∀ t, a t * Complex.exp (-(h t + c₀)) = 1 := by
    intro t
    have := is_const_of_deriv_eq_zero (𝕜 := ℝ) (f := fun t => a t * Complex.exp (-(h t + c₀)))
      (fun t => (hF t).differentiableAt) (fun t => (hF t).deriv) t 0
    rw [this]
    simp [hhdef, ← hc, ← Complex.exp_add]
  have hexp : ∀ t, a t = Complex.exp (h t + c₀) := by
    intro t
    have := hconst t
    rw [Complex.exp_neg] at this
    field_simp [Complex.exp_ne_zero] at this
    exact this
  -- the increment of `h` over a period is constant
  have hφper : ∀ t, φ (t + 2 * π) = φ t := by
    intro t
    have : deriv a (t + 2 * π) = deriv a t := by
      have e : a = fun t => a (t + 2 * π) := funext fun t => (hper t).symm
      conv_rhs => rw [e]
      rw [deriv_comp_add_const]
    simp only [hφdef, this, hper]
  have hD : ∀ t, HasDerivAt (fun t => h (t + 2 * π) - h t) 0 t := by
    intro t
    have h1 : HasDerivAt (fun t => h (t + 2 * π)) (φ (t + 2 * π)) t := by
      simpa using (hh (t + 2 * π)).comp_add_const t (2 * π)
    have := h1.sub (hh t)
    rwa [hφper, sub_self] at this
  have hDc : ∀ t, h (t + 2 * π) - h t = h (2 * π) - h 0 := by
    intro t
    have := is_const_of_deriv_eq_zero (𝕜 := ℝ) (f := fun t => h (t + 2 * π) - h t)
      (fun t => (hD t).differentiableAt) (fun t => (hD t).deriv) t 0
    simpa using this
  have hd1 : Complex.exp (h (2 * π) - h 0) = 1 := by
    have e1 := hexp (2 * π)
    have e0 := hexp 0
    have hp := hper 0
    rw [zero_add] at hp
    rw [hp, e0] at e1
    have : h (2 * π) - h 0 = (h (2 * π) + c₀) - (h 0 + c₀) := by ring
    rw [this, Complex.exp_sub, ← e1]
    exact div_self (Complex.exp_ne_zero _)
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 hd1
  refine ⟨k, fun t => h t + c₀ - k * t * Complex.I, ?_, ?_, ?_⟩
  · refine (hhs.add contDiff_const).sub ?_
    exact (contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const
  · intro t
    have := hDc t
    rw [hk] at this
    have e : h (t + 2 * π) = h t + k * (2 * π * Complex.I) := by rw [← this]; ring
    beta_reduce
    rw [e]
    push_cast
    ring
  · intro t
    rw [← Complex.exp_add, hexp t]
    congr 1
    ring

/-- A smooth `2π`-periodic frame `(a t, b t)` of the plane that is positively oriented,
`Im (conj (a t) · b t) > 0`, can be deformed through such frames to the rotating frame
`(e^{ikt}, i e^{ikt})`, where `k` is the winding number of `a`.  The deformation `(A u, B u)` is
defined for every real `u`, starts from `(a, b)` at `u = 0` and is the rotating frame at
`u = 1`. -/
theorem exists_frame_twist_of_pos {a b : ℝ → ℂ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hpa : ∀ t, a (t + 2 * π) = a t) (hpb : ∀ t, b (t + 2 * π) = b t)
    (hab : ∀ t, 0 < ((starRingEnd ℂ) (a t) * b t).im) :
    ∃ (k : ℤ) (A B : ℝ → ℝ → ℂ), ContDiff ℝ ∞ (fun x : ℝ × ℝ => A x.1 x.2) ∧
      ContDiff ℝ ∞ (fun x : ℝ × ℝ => B x.1 x.2) ∧ (∀ u t, A u (t + 2 * π) = A u t) ∧
      (∀ u t, B u (t + 2 * π) = B u t) ∧ (∀ u t, 0 < ((starRingEnd ℂ) (A u t) * B u t).im) ∧
      (∀ t, A 0 t = a t) ∧ (∀ t, B 0 t = b t) ∧
      (∀ t, A 1 t = Complex.exp (k * t * Complex.I)) ∧
      ∀ t, B 1 t = Complex.I * Complex.exp (k * t * Complex.I) := by
  have h0 : ∀ t, a t ≠ 0 := fun t h => by
    have := hab t
    rw [h, map_zero, zero_mul, Complex.zero_im] at this
    exact lt_irrefl _ this
  obtain ⟨k, g, hg, hpg, hag⟩ := exists_periodic_log ha h0 hpa
  -- the slope `β = b / a` of the frame has positive imaginary part
  have hβ : ContDiff ℝ ∞ fun t => b t * (a t)⁻¹ := hb.mul (ha.inv h0)
  have hβim : ∀ t, 0 < (b t * (a t)⁻¹).im := by
    intro t
    have e : b t * (a t)⁻¹ = ((Complex.normSq (a t))⁻¹ : ℝ) * ((starRingEnd ℂ) (a t) * b t) := by
      rw [Complex.inv_def]
      push_cast
      ring
    rw [e, Complex.im_ofReal_mul]
    exact mul_pos (inv_pos.2 (Complex.normSq_pos.2 (h0 t))) (hab t)
  have hσ : ContDiff ℝ ∞ fun x : ℝ × ℝ => ((Real.smoothTransition x.1 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp contDiff_fst)
  have hg' : ContDiff ℝ ∞ fun x : ℝ × ℝ => g x.2 := hg.comp contDiff_snd
  have hβ' : ContDiff ℝ ∞ fun x : ℝ × ℝ => b x.2 * (a x.2)⁻¹ := hβ.comp contDiff_snd
  have hk' : ContDiff ℝ ∞ fun x : ℝ × ℝ => Complex.exp (k * x.2 * Complex.I) :=
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).mul contDiff_const).cexp
  have hkper : ∀ t : ℝ, Complex.exp (k * (t + 2 * π : ℝ) * Complex.I) =
      Complex.exp (k * t * Complex.I) := by
    intro t
    have : (k : ℂ) * ((t + 2 * π : ℝ) : ℂ) * Complex.I =
        k * t * Complex.I + k * (2 * π * Complex.I) := by
      push_cast
      ring
    rw [this, Complex.exp_add, Complex.exp_eq_one_iff.2 ⟨k, rfl⟩, mul_one]
  have hA : ContDiff ℝ ∞ fun x : ℝ × ℝ =>
      Complex.exp ((1 - (Real.smoothTransition x.1 : ℂ)) * g x.2) *
        Complex.exp (k * x.2 * Complex.I) :=
    (((contDiff_const.sub hσ).mul hg').cexp).mul hk'
  refine ⟨k, fun u t => Complex.exp ((1 - (Real.smoothTransition u : ℂ)) * g t) *
      Complex.exp (k * t * Complex.I),
    fun u t => Complex.exp ((1 - (Real.smoothTransition u : ℂ)) * g t) *
      Complex.exp (k * t * Complex.I) *
        ((1 - (Real.smoothTransition u : ℂ)) * (b t * (a t)⁻¹) +
          (Real.smoothTransition u : ℂ) * Complex.I),
    hA, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hA.mul (((contDiff_const.sub hσ).mul hβ').add (hσ.mul contDiff_const))
  · intro u t
    simp only [hpg, hkper]
  · intro u t
    simp only [hpg, hkper, hpa, hpb]
  · intro u t
    have hσ0 := Real.smoothTransition.nonneg u
    have hσ1 := Real.smoothTransition.le_one u
    set σ := Real.smoothTransition u
    set E := Complex.exp ((1 - (σ : ℂ)) * g t) * Complex.exp (k * t * Complex.I) with hE
    have hE0 : E ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    have e : (starRingEnd ℂ) E * (E * ((1 - (σ : ℂ)) * (b t * (a t)⁻¹) + (σ : ℂ) * Complex.I)) =
        ((Complex.normSq E : ℝ) : ℂ) *
          ((1 - (σ : ℂ)) * (b t * (a t)⁻¹) + (σ : ℂ) * Complex.I) := by
      rw [← mul_assoc, ← Complex.normSq_eq_conj_mul_self]
    rw [e, Complex.im_ofReal_mul]
    refine mul_pos (Complex.normSq_pos.2 hE0) ?_
    have him : ((1 - (σ : ℂ)) * (b t * (a t)⁻¹) + (σ : ℂ) * Complex.I).im =
        (1 - σ) * (b t * (a t)⁻¹).im + σ := by
      have : (1 - (σ : ℂ)) = ((1 - σ : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.I_im,
        mul_one]
    rw [him]
    have hβt := hβim t
    rcases hσ0.eq_or_lt with h | h
    · rw [← h]
      simpa using hβt
    · have : 0 ≤ (1 - σ) * (b t * (a t)⁻¹).im := mul_nonneg (by linarith) hβt.le
      linarith
  · intro t
    simp [Real.smoothTransition.zero, hag t]
  · intro t
    simp only [Real.smoothTransition.zero, Complex.ofReal_zero, sub_zero, one_mul, zero_mul,
      add_zero, ← hag t]
    field_simp [h0 t]
  · intro t
    simp [Real.smoothTransition.one]
  · intro t
    simp [Real.smoothTransition.one, mul_comm]

/-- Two continuous real functions on the line that are nowhere equal are ordered in the same way
at every point. -/
theorem forall_lt_or_forall_lt {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, f t ≠ g t) : (∀ t, g t < f t) ∨ ∀ t, f t < g t := by
  by_contra hcon
  rw [not_or] at hcon
  push Not at hcon
  obtain ⟨⟨t₁, h₁⟩, t₂, h₂⟩ := hcon
  obtain ⟨x, hx⟩ := intermediate_value_univ₂ hf hg h₁ h₂
  exact h x hx

/-- **Straightening a periodic frame.**  Let `(a t, b t)` be a smooth `2π`-periodic frame of the
plane.  The map of the solid torus that is linear on every disc and sends `1` and `i` to the
frame, `(t, w) ↦ (t, re w · a t + im w · b t)`, is joined by a core family to the twist
`(t, w) ↦ (t, e^{ikt} w)` when the frame is positively oriented, and to the twist of the
reflected discs `(t, w) ↦ (t, e^{ikt} conj w)` when it is negatively oriented. -/
theorem exists_isCoreFamily_frame_twist_sign {a b : ℝ → ℂ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hpa : ∀ t, a (t + 2 * π) = a t) (hpb : ∀ t, b (t + 2 * π) = b t)
    (hab : ∀ t, ((starRingEnd ℂ) (a t) * b t).im ≠ 0) :
    ∃ (Γ : ℝ → ℝ × ℂ → ℝ × ℂ) (k : ℤ) (ε : Bool), Knot.IsCoreFamily Γ ∧
      (∀ p, Γ 0 p = (p.1, (p.2.re : ℂ) * a p.1 + (p.2.im : ℂ) * b p.1)) ∧
      (∀ p, Γ 1 p = (p.1, Complex.exp (k * p.1 * Complex.I) *
        (if ε then p.2 else (starRingEnd ℂ) p.2))) ∧
      (ε = true ↔ ∀ t, 0 < ((starRingEnd ℂ) (a t) * b t).im) := by
  have hcont : Continuous fun t => ((starRingEnd ℂ) (a t) * b t).im :=
    Complex.continuous_im.comp ((Complex.continuous_conj.comp ha.continuous).mul hb.continuous)
  rcases forall_lt_or_forall_lt hcont continuous_const hab with hpos | hneg
  · obtain ⟨k, A, B, hA, hB, hpA, hpB, hAB, hA0, hB0, hA1, hB1⟩ :=
      exists_frame_twist_of_pos ha hb hpa hpb hpos
    refine ⟨_, k, true, isCoreFamily_of_frame hA hB hpA hpB fun u t => (hAB u t).ne', ?_, ?_,
      by simpa using hpos⟩
    · intro p
      rw [hA0, hB0]
    · intro p
      rw [hA1, hB1]
      refine Prod.ext rfl ?_
      simp only [if_true]
      conv_rhs => rw [← Complex.re_add_im p.2]
      ring
  · have hb' : ContDiff ℝ ∞ fun t => -b t := hb.neg
    have hpos' : ∀ t, 0 < ((starRingEnd ℂ) (a t) * -b t).im := by
      intro t
      rw [mul_neg, Complex.neg_im]
      linarith [hneg t]
    obtain ⟨k, A, B, hA, hB, hpA, hpB, hAB, hA0, hB0, hA1, hB1⟩ :=
      exists_frame_twist_of_pos ha hb' hpa (fun t => by simp only [hpb]) hpos'
    have hAB' : ∀ u t, ((starRingEnd ℂ) (A u t) * -B u t).im ≠ 0 := by
      intro u t
      rw [mul_neg, Complex.neg_im]
      linarith [hAB u t]
    have hcore := isCoreFamily_of_frame (a := A) (b := fun u t => -B u t) hA hB.neg hpA
      (fun u t => by simp only [hpB]) hAB'
    refine ⟨_, k, false, hcore, ?_, ?_, ?_⟩
    · intro p
      rw [hA0, hB0, neg_neg]
    · intro p
      rw [hA1, hB1]
      refine Prod.ext rfl ?_
      simp only [Bool.false_eq_true, if_false]
      conv_rhs => rw [← Complex.re_add_im p.2]
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    · simp only [Bool.false_eq_true, false_iff, not_forall, not_lt]
      exact ⟨0, (hneg 0).le⟩

/-- **Straightening a periodic frame.**  For a smooth `2π`-periodic frame `(a t, b t)` of the
plane, the map `(t, w) ↦ (t, re w · a t + im w · b t)` of the solid torus is joined by a core
family to a twist `(t, w) ↦ (t, e^{ikt} w)` or to a twist of the reflected discs
`(t, w) ↦ (t, e^{ikt} conj w)`. -/
theorem exists_isCoreFamily_frame_twist {a b : ℝ → ℂ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hpa : ∀ t, a (t + 2 * π) = a t) (hpb : ∀ t, b (t + 2 * π) = b t)
    (hab : ∀ t, ((starRingEnd ℂ) (a t) * b t).im ≠ 0) :
    ∃ (Γ : ℝ → ℝ × ℂ → ℝ × ℂ) (k : ℤ) (ε : Bool), Knot.IsCoreFamily Γ ∧
      (∀ p, Γ 0 p = (p.1, (p.2.re : ℂ) * a p.1 + (p.2.im : ℂ) * b p.1)) ∧
      ∀ p, Γ 1 p = (p.1, Complex.exp (k * p.1 * Complex.I) *
        (if ε then p.2 else (starRingEnd ℂ) p.2)) := by
  obtain ⟨Γ, k, ε, hΓ, h0, h1, -⟩ := exists_isCoreFamily_frame_twist_sign ha hb hpa hpb hab
  exact ⟨Γ, k, ε, hΓ, h0, h1⟩

end Knot
