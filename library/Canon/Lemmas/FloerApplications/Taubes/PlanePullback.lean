/-
The equation of the hyperboloid plane on the cylinder.
-/
import Canon.Lemmas.FloerApplications.Taubes.CylinderEstimate
import Canon.Lemmas.FloerApplications.Taubes.HyperboloidOperator

/-!
# The plane equation on the cylinder

With `w = exp (2π (s + i t))` the equation `h_x + i h_y + (1 - β) μ conj h = f` becomes
`u_s + i u_t + a conj u = 2π conj w f` with `a = (1 - β) γ`, where `γ = 2π (|w|² / (1 + |w|²))²`
tends to `0` at the bottom and to `2π` at the top.  A section that decays is then bounded by the
right-hand side once the real part at the origin vanishes.

## Main results

* `FarFloer.Taubes.HyperboloidPlane.dbarField_pullback`: the equation.
* `FarFloer.Taubes.HyperboloidPlane.exists_plane_bound`: the bound.
-/

open scoped ContDiff Topology ComplexConjugate
open Set Filter MeasureTheory EmbeddedContact.Hyperboloid

noncomputable section

namespace FarFloer.Taubes.HyperboloidPlane

/-- The function on the cylinder. -/
def pullback (h : ℂ → ℂ) (s t : ℝ) : ℂ := h (phase (-s) (-t))

/-- The weight `|w|² / (1 + |w|²)`. -/
def endWeight (s : ℝ) : ℝ := Real.exp (4 * Real.pi * s) / (1 + Real.exp (4 * Real.pi * s))

theorem norm_cylinderPoint (s t : ℝ) : ‖phase (-s) (-t)‖ = Real.exp (2 * Real.pi * s) := by
  rw [norm_phase]
  ring_nf

theorem normSq_cylinderPoint (s t : ℝ) :
    Complex.normSq (phase (-s) (-t)) = Real.exp (4 * Real.pi * s) := by
  rw [Complex.normSq_eq_norm_sq, norm_cylinderPoint, sq, ← Real.exp_add]
  ring_nf

theorem cylinderPoint_ne_zero (s t : ℝ) : phase (-s) (-t) ≠ 0 := Complex.exp_ne_zero _

theorem exists_cylinderPoint {w : ℂ} (hw : w ≠ 0) : ∃ s t, phase (-s) (-t) = w := by
  refine ⟨Real.log ‖w‖ / (2 * Real.pi), w.arg / (2 * Real.pi), ?_⟩
  conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
  rw [phase, ← Real.exp_log (norm_pos_iff.2 hw), Complex.ofReal_exp, ← Complex.exp_add,
    Real.log_exp]
  congr 1
  have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp
  ring

theorem contDiff_cylinderPoint : ContDiff ℝ ∞ fun q : ℝ × ℝ => phase (-q.1) (-q.2) := by
  unfold phase
  exact Complex.contDiff_exp.comp (contDiff_const.mul
    ((Complex.ofRealCLM.contDiff.comp contDiff_fst.neg).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd.neg).mul contDiff_const)))

theorem isPeriodicField_pullback {h : ℂ → ℂ} (hh : ContDiff ℝ ∞ h) :
    IsPeriodicField (pullback h) := by
  refine ⟨hh.comp contDiff_cylinderPoint, fun s t => ?_⟩
  have e : phase (-s) (-(t + 1)) = phase (-s) (-t) := by
    rw [← phase_add_one (-s) (-(t + 1)), neg_add_rev, neg_add_cancel_comm]
  simp only [pullback, e]

/-- The Cauchy-Riemann derivative on the cylinder. -/
theorem dbarField_pullback {h : ℂ → ℂ} (hh : ContDiff ℝ ∞ h) (s t : ℝ) :
    dbarField (pullback h) s t = ((2 * Real.pi : ℝ) : ℂ) * conj (phase (-s) (-t)) *
      (fderiv ℝ h (phase (-s) (-t)) 1 + Complex.I * fderiv ℝ h (phase (-s) (-t)) Complex.I) := by
  set w := phase (-s) (-t) with hw
  set c : ℂ := ((2 * Real.pi : ℝ) : ℂ) * w
  have hd := (hh.differentiable (by simp) w).hasFDerivAt
  have h1 : HasDerivAt (fun r : ℝ => phase (-r) (-t)) c s := by
    have h := (((hasDerivAt_id s).neg.ofReal_comp).add_const (((-t : ℝ) : ℂ) * Complex.I)).const_mul
      (-((2 * Real.pi : ℝ) : ℂ))
    refine h.cexp.congr_deriv ?_
    simp [c, hw, phase]
    ring
  have h2 : HasDerivAt (fun r : ℝ => phase (-s) (-r)) (c * Complex.I) t := by
    have h := ((((hasDerivAt_id t).neg.ofReal_comp).mul_const Complex.I).const_add
      ((-s : ℝ) : ℂ)).const_mul (-((2 * Real.pi : ℝ) : ℂ))
    refine h.cexp.congr_deriv ?_
    simp [c, hw, phase]
    ring
  have e1 : timeDerivative (pullback h) s t = fderiv ℝ h w c :=
    (hd.comp_hasDerivAt_of_eq s h1 hw).deriv
  have e2 : circleDerivative (pullback h) s t = fderiv ℝ h w (c * Complex.I) :=
    (hd.comp_hasDerivAt_of_eq t h2 hw).deriv
  have key : ∀ x : ℂ, fderiv ℝ h w x =
      (x.re : ℂ) * fderiv ℝ h w 1 + (x.im : ℂ) * fderiv ℝ h w Complex.I := fun x => by
    conv_lhs => rw [show x = x.re • (1 : ℂ) + x.im • Complex.I by apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have hc : ((2 * Real.pi : ℝ) : ℂ) * conj w = (c.re : ℂ) - (c.im : ℂ) * Complex.I := by
    rw [show ((2 * Real.pi : ℝ) : ℂ) * conj w = conj c by simp [c, map_ofNat]]
    apply Complex.ext <;> simp
  rw [dbarField, e1, e2, hc, key c, key (c * Complex.I), Complex.mul_I_re, Complex.mul_I_im]
  push_cast
  linear_combination (c.im : ℂ) * fderiv ℝ h w Complex.I * Complex.I_mul_I

theorem endWeight_mem (s : ℝ) : 0 < endWeight s ∧ endWeight s < 1 := by
  have := Real.exp_pos (4 * Real.pi * s)
  exact ⟨div_pos this (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

theorem contDiff_endWeight : ContDiff ℝ ∞ endWeight := by
  have he : ContDiff ℝ ∞ fun s => Real.exp (4 * Real.pi * s) :=
    (contDiff_const.mul contDiff_id).exp
  exact he.div (contDiff_const.add he) fun s => (add_pos one_pos (Real.exp_pos _)).ne'

/-- On the cylinder the coefficient is real and nonnegative. -/
theorem conj_cylinderPoint_mul_coupling (s t : ℝ) :
    ((2 * Real.pi : ℝ) : ℂ) * conj (phase (-s) (-t)) * coupling (phase (-s) (-t)) =
      ((2 * Real.pi * endWeight s ^ 2 : ℝ) : ℂ) := by
  rw [coupling, normSq_cylinderPoint, mul_assoc, ← mul_assoc (conj _),
    ← Complex.normSq_eq_conj_mul_self,
    normSq_cylinderPoint, ← Complex.ofReal_mul, ← Complex.ofReal_mul, endWeight, div_pow]
  congr 1
  ring

/-- The equation on the cylinder. -/
theorem dbarField_pullback_add {h f : ℂ → ℂ} (hh : ContDiff ℝ ∞ h) {β : ℂ → ℝ}
    (heq : ∀ w, planeEquation h w - (β w : ℂ) * (coupling w * conj (h w)) = f w) (s t : ℝ) :
    dbarField (pullback h) s t +
        ((2 * Real.pi * (1 - β (phase (-s) (-t))) * endWeight s ^ 2 : ℝ) : ℂ) *
          conj (pullback h s t) =
      ((2 * Real.pi : ℝ) : ℂ) * conj (phase (-s) (-t)) * f (phase (-s) (-t)) := by
  rw [dbarField_pullback hh, ← heq, planeEquation, pullback]
  have h1 := conj_cylinderPoint_mul_coupling s t
  push_cast at h1 ⊢
  linear_combination (-(1 - (β (phase (-s) (-t)) : ℂ)) * conj (h (phase (-s) (-t)))) * h1

/-! ### Spaces of decaying functions -/

/-- A smooth function that decays like a negative power of the size. -/
def IsPlaneSection (h : ℂ → ℂ) : Prop :=
  ContDiff ℝ ∞ h ∧ ∃ δ > 0, ∃ C : ℝ, ∀ w, ‖h w‖ ≤ C * Real.exp (-δ * Real.log (size w))

/-- A smooth right-hand side: it decays like a power below minus one of the size. -/
def IsPlaneTarget (f : ℂ → ℂ) : Prop :=
  ContDiff ℝ ∞ f ∧
    ∃ δ > 0, ∃ C : ℝ, ∀ w, ‖f w‖ ≤ C * Real.exp (-δ * Real.log (size w)) / size w

theorem log_size_nonneg (w : ℂ) : 0 ≤ Real.log (size w) := Real.log_nonneg (one_le_size w)

theorem size_cylinderPoint (s t : ℝ) :
    size (phase (-s) (-t)) = Real.sqrt (1 + Real.exp (4 * Real.pi * s)) := by
  rw [size, normSq_cylinderPoint]

theorem le_log_size (s t : ℝ) : 2 * Real.pi * s ≤ Real.log (size (phase (-s) (-t))) := by
  rw [Real.le_log_iff_exp_le (size_pos _), size_cylinderPoint]
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq, ← Real.exp_add]
  ring_nf
  linarith

/-- The bounds that the data of the cylinder need, for a decaying section. -/
theorem IsPlaneSection.limits {h : ℂ → ℂ} (hh : IsPlaneSection h) :
    Tendsto (fun q : ℝ × ℝ => pullback h q.1 q.2) (atBot ×ˢ ⊤) (𝓝 (h 0)) ∧
      Tendsto (fun q : ℝ × ℝ => pullback h q.1 q.2) (atTop ×ˢ ⊤) (𝓝 0) ∧
      ∃ M : ℝ, ∀ s t, ‖pullback h s t‖ ≤ M := by
  obtain ⟨hs, δ, hδ, C, hC⟩ := hh
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC 0)
    simpa [size_zero] using this
  refine ⟨?_, ?_, C, fun s t => (hC _).trans (mul_le_of_le_one_right hC0
    (Real.exp_le_one_iff.2 (by nlinarith [log_size_nonneg (phase (-s) (-t))])))⟩
  · refine (hs.continuous.tendsto 0).comp (squeeze_zero_norm (fun q => (norm_cylinderPoint _ _).le)
      ?_)
    exact Real.tendsto_exp_atBot.comp ((tendsto_id.const_mul_atBot Real.two_pi_pos).comp
      tendsto_fst)
  · have hl : Tendsto (fun q : ℝ × ℝ => C * Real.exp (-δ * (2 * Real.pi * q.1))) (atTop ×ˢ ⊤)
        (𝓝 (C * 0)) :=
      ((Real.tendsto_exp_atBot.comp
        ((tendsto_id.const_mul_atTop Real.two_pi_pos).const_mul_atTop_of_neg
        (neg_neg_of_pos hδ))).comp tendsto_fst).const_mul C
    rw [mul_zero] at hl
    refine squeeze_zero_norm (fun q => (hC _).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 ?_) hC0)) hl
    nlinarith [le_log_size q.1 q.2]

/-! ### The bound -/

/-- **The bound on the plane**, for switches that are complete below `R - ℓ` or have the mass `B`
there. -/
theorem exists_plane_bound {B : ℝ} (hB : 0 < B) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {β : ℂ → ℝ} {R f₁ f₂ : ℝ} {h : ℂ → ℂ}, Continuous β →
      (∀ w, 0 ≤ β w ∧ β w ≤ 1) → 0 ≤ R → (∀ s t, R ≤ s → β (phase (-s) (-t)) = 0) →
      (∀ τ s₀ s₁, s₀ ≤ s₁ → s₁ ≤ R → (∫ s in s₀..s₁, ∫ t in (0 : ℝ)..1,
        2 * Real.pi * (1 - β (phase (-s) (-(t + τ)))) * endWeight s ^ 2) ≤ B) →
      IsPlaneSection h → (h 0).re = 0 →
      (∃ φ : ℝ → ℝ, Continuous φ ∧ (∀ s, φ s ≤ f₂) ∧
        (∀ s₀ s₁, s₀ ≤ s₁ → ∫ s in s₀..s₁, φ s ≤ f₁) ∧
        ∀ s t, 2 * Real.pi * ‖phase (-s) (-t)‖ * ‖planeEquation h (phase (-s) (-t)) -
          (β (phase (-s) (-t)) : ℂ) * (coupling (phase (-s) (-t)) *
            conj (h (phase (-s) (-t))))‖ ≤ φ s) →
      ∀ w, ‖h w‖ ≤ K * (f₁ + f₂) := by
  obtain ⟨K, hK, hKu⟩ := exists_cylinder_bound (2 * Real.pi) hB
    (show (0 : ℝ) < Real.pi / 2 by positivity)
  refine ⟨K, hK, fun {β R f₁ f₂ h} hβc hβ hR hβR hmass hh h0 hsrc w => ?_⟩
  obtain ⟨hbot, htop, M, hM⟩ := hh.limits
  obtain ⟨φ, h1, h2, h3, h4⟩ := hsrc
  have H : CylinderBoundData (2 * Real.pi) B (Real.pi / 2) R f₁ f₂ M (pullback h)
      (fun s t => 2 * Real.pi * (1 - β (phase (-s) (-t))) * endWeight s ^ 2) := by
    refine ⟨isPeriodicField_pullback hh.1, ?_, fun s t => ?_, fun s t => ?_, hmass,
      fun s t hs => ?_, ⟨φ, h1, h2, h3, fun s t => ?_⟩, ⟨h 0, h0, hbot⟩, htop, hM⟩
    · exact (continuous_const.mul (continuous_const.sub
        (hβc.comp contDiff_cylinderPoint.continuous))).mul
          ((contDiff_endWeight.continuous.comp continuous_fst).pow 2)
    · have := (hβ (phase (-s) (-t))).2
      have := sub_nonneg.2 this
      positivity
    · obtain ⟨g0, g1⟩ := hβ (phase (-s) (-t))
      obtain ⟨e0, e1⟩ := endWeight_mem s
      have : (1 - β (phase (-s) (-t))) * endWeight s ^ 2 ≤ 1 :=
        mul_le_one₀ (by linarith) (sq_nonneg _) (by nlinarith)
      nlinarith [Real.pi_pos]
    · rw [hβR s t hs, sub_zero, mul_one]
      have he : 1 / 2 ≤ endWeight s := by
        rw [endWeight, div_le_div_iff₀ two_pos (add_pos one_pos (Real.exp_pos _))]
        have := Real.one_le_exp (show 0 ≤ 4 * Real.pi * s by nlinarith [Real.pi_pos, hR.trans hs])
        linarith
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) he 2, Real.pi_pos]
    · refine le_trans (le_of_eq ?_) (h4 s t)
      rw [dbarField_pullback_add hh.1 (fun _ => rfl), norm_mul, norm_mul, Complex.norm_conj,
        Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le]
  have hb := hKu H
  rcases eq_or_ne w 0 with rfl | hw
  · exact le_of_tendsto hbot.norm (Eventually.of_forall fun q => hb q.1 q.2)
  · obtain ⟨s, t, rfl⟩ := exists_cylinderPoint hw
    exact hb s t

theorem integral_endWeight_le {s₀ s₁ : ℝ} (h : s₀ ≤ s₁) :
    ∫ s in s₀..s₁, endWeight s ≤ 1 + max s₁ 0 := by
  have hd : ∀ s, HasDerivAt (fun s => Real.log (1 + Real.exp (4 * Real.pi * s)) / (4 * Real.pi))
      (endWeight s) s := fun s => by
    refine (((((hasDerivAt_id' s).const_mul (4 * Real.pi)).exp).const_add 1).log
      (by positivity) |>.div_const _).congr_deriv ?_
    rw [endWeight]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (contDiff_endWeight.continuous.intervalIntegrable _ _), ← sub_div,
    div_le_iff₀ (by positivity)]
  set m := max s₁ 0
  have h1 : Real.log (1 + Real.exp (4 * Real.pi * s₁)) ≤ Real.log 2 + 4 * Real.pi * m := by
    rw [← Real.log_exp (4 * Real.pi * m), ← Real.log_mul two_ne_zero (Real.exp_pos _).ne']
    refine Real.log_le_log (by positivity) ?_
    have ha := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_max_left s₁ 0)
      (show 0 ≤ 4 * Real.pi by positivity))
    have hb := Real.one_le_exp (show 0 ≤ 4 * Real.pi * m by
      have := le_max_right s₁ 0; positivity)
    linarith
  have h0 : 0 ≤ Real.log (1 + Real.exp (4 * Real.pi * s₀)) :=
    Real.log_nonneg (by linarith [Real.exp_pos (4 * Real.pi * s₀)])
  nlinarith [Real.pi_gt_three, Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

/-- The mass below a height. -/
theorem mass_le {β : ℂ → ℝ} (hβc : Continuous β) (hβ : ∀ w, 0 ≤ β w ∧ β w ≤ 1) {R τ s₀ s₁ : ℝ}
    (h₀ : s₀ ≤ s₁) (h₁ : s₁ ≤ R) (hR : 0 ≤ R) :
    (∫ s in s₀..s₁, ∫ t in (0 : ℝ)..1,
      2 * Real.pi * (1 - β (phase (-s) (-(t + τ)))) * endWeight s ^ 2) ≤
        2 * Real.pi * (1 + R) := by
  have hc : Continuous fun q : ℝ × ℝ =>
      2 * Real.pi * (1 - β (phase (-q.1) (-(q.2 + τ)))) * endWeight q.1 ^ 2 :=
    (continuous_const.mul (continuous_const.sub (hβc.comp (contDiff_cylinderPoint.continuous.comp
      (continuous_fst.prodMk (continuous_snd.add continuous_const)))))).mul
        ((contDiff_endWeight.continuous.comp continuous_fst).pow 2)
  refine (intervalIntegral.integral_mono_on h₀
    ((continuous_circleIntegral hc).intervalIntegrable _ _)
    ((contDiff_endWeight.continuous.intervalIntegrable _ _).const_mul (2 * Real.pi))
    fun s _ => ?_).trans ?_
  · refine (intervalIntegral.integral_mono_on zero_le_one
      ((hc.comp (Continuous.prodMk_right s)).intervalIntegrable _ _)
      intervalIntegrable_const (g := fun _ => 2 * Real.pi * endWeight s) fun t _ => ?_).trans_eq
        (by simp)
    obtain ⟨g0, g1⟩ := hβ (phase (-s) (-(t + τ)))
    obtain ⟨e0, e1⟩ := endWeight_mem s
    show 2 * Real.pi * (1 - β (phase (-s) (-(t + τ)))) * endWeight s ^ 2 ≤ _
    rw [mul_assoc (2 * Real.pi)]
    refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
    exact (mul_le_of_le_one_left (sq_nonneg _) (by linarith)).trans (by nlinarith)
  · rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ((integral_endWeight_le h₀).trans ?_) Real.two_pi_pos.le
    linarith [max_le h₁ hR]

end FarFloer.Taubes.HyperboloidPlane

end
