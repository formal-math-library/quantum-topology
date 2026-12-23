/-
Two maps of the complex plane around a hole.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PlaneDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Maps of the plane

The first map makes a hole in the plane larger.  The second one is the plane version of the map from
a tube around the circle to a cut cylinder: it sends an annulus to the neighbourhoods of two points
in polar coordinates, and half of a cylinder to a strip.

## Main definitions

* `FurtherProofs.PropertyP.tubeDomain d`: the annulus and the half cylinder, cut open.
* `FurtherProofs.PropertyP.IsTubePlane d γ`: the maps of the tube.

## Main results

* `FurtherProofs.PropertyP.exists_push`: a hole in the plane is made larger.
* `FurtherProofs.PropertyP.exists_isTubePlane`: there is a map of the tube.
-/

open scoped ContDiff ComplexConjugate Topology
open Set

noncomputable section

namespace FurtherProofs.PropertyP

/-- The derivative in terms of the two coordinates. -/
theorem planeDeriv_eq {a b : ℂ → ℝ} {a' b' : ℂ →L[ℝ] ℝ} {w : ℂ} (ha : HasFDerivAt a a' w)
    (hb : HasFDerivAt b b' w) :
    planeDeriv (fun w => ⟨a w, b w⟩) w = !![a' 1, b' 1; a' Complex.I, b' Complex.I] := by
  have h := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp w (ha.prodMk hb)
  have h1 : (fun w => (⟨a w, b w⟩ : ℂ)) =
      (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) ∘ fun w => (a w, b w) := rfl
  rw [planeDeriv, h1, h.fderiv]
  rfl

/-- A smooth step. -/
private theorem exists_step {a b : ℝ} (h : a < b) : ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ Monotone σ ∧
    (∀ x, σ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ≤ a, σ x = 0) ∧ ∀ x, b ≤ x → σ x = 1 := by
  have h0 := sub_pos.2 h
  refine ⟨fun x => Real.smoothTransition ((x - a) / (b - a)),
    Real.smoothTransition.contDiff.comp (by fun_prop), fun x y hxy =>
      Real.smoothTransition.monotone (by gcongr), fun x => ⟨Real.smoothTransition.nonneg _,
        Real.smoothTransition.le_one _⟩, fun x hx => ?_, fun x hx => ?_⟩
  · exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) h0.le)
  · exact Real.smoothTransition.one_of_one_le ((one_le_div h0).2 (by linarith))

/-- **A hole in the plane is made larger**: a map along the rays which is the identity outside a
circle and misses a disc. -/
theorem exists_push {μ R : ℝ} (hμ : 0 < μ) (hR : 4 * μ ≤ R) : ∃ p : ℂ → ℂ,
    (∀ w ≠ 0, ContDiffAt ℝ ∞ p w ∧ μ < ‖p w‖ ∧ (∃ c : ℝ, 0 < c ∧ p w = c • w) ∧
      0 < (planeDeriv p w).det ∧ 0 ≤ (planeDeriv p w).trace) ∧
    InjOn p {0}ᶜ ∧ (∀ w, R ≤ ‖w‖ → p w = w) ∧ ∀ w, ‖w‖ < R → ‖p w‖ < R := by
  have hR2 : 16 * μ ^ 2 ≤ R ^ 2 := by nlinarith
  have hR0 : 0 < R ^ 2 := by nlinarith
  obtain ⟨σ, hσ, hmon, hσ1, hσa, hσb⟩ := exists_step (show R ^ 2 / 2 < R ^ 2 by linarith)
  set Ψ : ℝ → ℝ := fun s => (1 - σ s) * (μ ^ 2 + s / 2) + σ s * s with hΨ
  have hΨc : ContDiff ℝ ∞ Ψ := by fun_prop
  -- the values
  have h1 : ∀ s > 0, μ ^ 2 < Ψ s := fun s hs => by
    rcases le_total s (R ^ 2 / 2) with h | h
    · simp only [hΨ, hσa s h]
      linarith
    · have h2 := hσ1 s
      simp only [hΨ]
      nlinarith [mul_nonneg (sub_nonneg.2 h2.2) (show 0 ≤ s / 2 - 4 * μ ^ 2 by linarith),
        mul_nonneg h2.1 (show 0 ≤ s - 5 * μ ^ 2 by nlinarith), mul_pos hμ hμ]
  have h2 : ∀ s < R ^ 2, Ψ s < R ^ 2 := fun s hs => by
    have h2 := hσ1 s
    simp only [hΨ]
    nlinarith [mul_nonneg (sub_nonneg.2 h2.2) (show 0 ≤ R ^ 2 - (μ ^ 2 + s / 2) by linarith),
      mul_nonneg h2.1 (sub_nonneg.2 hs.le)]
  -- the derivative
  have h3 : ∀ s, ∃ m > 0, HasDerivAt Ψ m s := fun s => by
    have h4 := (hσ.differentiable (by simp) s).hasDerivAt
    refine ⟨-deriv σ s * (μ ^ 2 + s / 2) + (1 - σ s) * (1 / 2) + (deriv σ s * s + σ s * 1), ?_,
      ((h4.const_sub 1).mul (((hasDerivAt_id s).div_const 2).const_add _)).add
        (h4.mul (hasDerivAt_id s))⟩
    have h5 : 0 ≤ deriv σ s := hmon.deriv_nonneg
    have h6 : 0 ≤ deriv σ s * (s / 2 - μ ^ 2) := by
      rcases lt_or_ge s (R ^ 2 / 2) with h | h
      · have h7 : deriv σ s = 0 := by
          have h8 : σ =ᶠ[𝓝 s] fun _ => 0 := by
            filter_upwards [Iio_mem_nhds h] with t ht using hσa t ht.le
          rw [h8.deriv_eq, deriv_const]
        rw [h7, zero_mul]
      · exact mul_nonneg h5 (by linarith)
    have h7 := (hσ1 s).1
    nlinarith
  choose m hm hd using h3
  have h4 : StrictMono Ψ := strictMono_of_deriv_pos fun s => by rw [(hd s).deriv]; exact hm s
  -- the map
  set g : ℝ → ℝ := fun s => √(Ψ s / s) with hg
  have hg0 : ∀ s > 0, 0 < Ψ s / s := fun s hs => div_pos ((pow_pos hμ 2).trans (h1 s hs)) hs
  have hg1 : ∀ s > 0, ContDiffAt ℝ ∞ g s := fun s hs =>
    (hΨc.contDiffAt.div contDiffAt_id hs.ne').sqrt (hg0 s hs).ne'
  have hw0 : ∀ w : ℂ, w ≠ 0 → 0 < w.re ^ 2 + w.im ^ 2 := fun w hw => by
    have := Complex.normSq_pos.2 hw
    rw [Complex.normSq_apply] at this
    linarith
  have hn : ∀ w : ℂ, w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := fun w => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  set p : ℂ → ℂ := fun w => g (w.re ^ 2 + w.im ^ 2) • w with hp
  have hpn : ∀ w ≠ 0, ‖p w‖ ^ 2 = Ψ (‖w‖ ^ 2) := fun w hw => by
    have h5 := hw0 w hw
    rw [hp]
    simp only
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hg]
    simp only
    rw [Real.sq_sqrt (hg0 _ h5).le, ← hn, div_mul_cancel₀ _ h5.ne']
  refine ⟨p, fun w hw => ⟨?_, ?_, ⟨_, Real.sqrt_pos.2 (hg0 _ (hw0 w hw)), rfl⟩, ?_⟩, ?_, ?_, ?_⟩
  · have h5 : ContDiffAt ℝ ∞ (fun w : ℂ => w.re ^ 2 + w.im ^ 2) w :=
      ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).contDiffAt
    exact (ContDiffAt.comp w (hg1 _ (hw0 w hw)) h5).smul contDiffAt_id
  · refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [hpn w hw]
    exact h1 _ (by positivity)
  · set q := w.re ^ 2 + w.im ^ 2 with hq
    have h5 := ((hg1 q (hw0 w hw)).differentiableAt (by simp)).hasDerivAt
    have h6 : 0 < g q := Real.sqrt_pos.2 (hg0 _ (hw0 w hw))
    have h7 : 2 * g q * deriv g q * q + g q ^ 2 = m q := by
      have h8 : HasDerivAt (fun s => g s ^ 2 * s) (2 * g q * deriv g q * q + g q ^ 2) q := by
        simpa using (h5.fun_pow 2).fun_mul (hasDerivAt_id q)
      refine h8.unique ((hd q).congr_of_eventuallyEq ?_)
      filter_upwards [Ioi_mem_nhds (hw0 w hw)] with s hs
      rw [hg]
      simp only
      rw [Real.sq_sqrt (hg0 s hs).le, div_mul_cancel₀ _ (ne_of_gt hs)]
    have hx := Complex.reCLM.hasFDerivAt (x := w)
    have hy := Complex.imCLM.hasFDerivAt (x := w)
    have h8 : HasFDerivAt (fun w : ℂ => g (w.re ^ 2 + w.im ^ 2)) _ w :=
      HasDerivAt.comp_hasFDerivAt (h₂ := g) w h5 (HasFDerivAt.fun_add (hx.pow 2) (hy.pow 2))
    have h9 := planeDeriv_eq (h8.fun_mul hx) (h8.fun_mul hy)
    have h10 : p = fun w => ⟨g (w.re ^ 2 + w.im ^ 2) * w.re, g (w.re ^ 2 + w.im ^ 2) * w.im⟩ :=
      funext fun w => Complex.ext (by simp [p]) (by simp [p])
    have h11 : planeDeriv p w = !![g q + 2 * deriv g q * w.re ^ 2, 2 * deriv g q * w.re * w.im;
        2 * deriv g q * w.re * w.im, g q + 2 * deriv g q * w.im ^ 2] := by
      rw [h10]
      refine h9.trans ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp [← hq] <;> ring
    rw [h11, Matrix.det_fin_two_of, Matrix.trace_fin_two_of]
    constructor
    · refine (hm q).trans_eq (h7.symm.trans ?_)
      rw [hq]
      ring
    · have h12 : g q * (2 * g q + 2 * deriv g q * q) = g q ^ 2 + m q := by rw [← h7]; ring
      have h13 : 0 < 2 * g q + 2 * deriv g q * q :=
        pos_of_mul_pos_right (by rw [h12]; have := hm q; positivity) h6.le
      rw [hq] at h13
      linarith
  · intro w hw w' hw' h
    have h5 : ‖w‖ ^ 2 = ‖w'‖ ^ 2 := h4.injective (by rw [← hpn w hw, ← hpn w' hw', h])
    have h6 : 0 < g (‖w'‖ ^ 2) := Real.sqrt_pos.2 (hg0 _ (by rw [← hn]; exact hw0 w' hw'))
    simp only [hp, hn, h5] at h
    exact smul_right_injective ℂ h6.ne' h
  · intro w hw
    have h5 : R ^ 2 ≤ w.re ^ 2 + w.im ^ 2 := by
      rw [hn]
      exact pow_le_pow_left₀ (by linarith) hw 2
    simp only [hp, hg, hΨ, hσb _ h5]
    rw [sub_self, zero_mul, zero_add, one_mul, div_self (hR0.trans_le h5).ne', Real.sqrt_one,
      one_smul]
  · intro w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · simpa [hp] using hw
    · refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
      rw [hpn w hw0]
      exact h2 _ (pow_lt_pow_left₀ hw (norm_nonneg w) two_ne_zero)

/-- The derivative of the map which is reflected twice. -/
theorem planeDeriv_conj {γ : ℂ → ℂ} {w : ℂ} (h : DifferentiableAt ℝ γ (conj w)) :
    planeDeriv (fun w => conj (γ (conj w))) w = !![planeDeriv γ (conj w) 0 0,
      -planeDeriv γ (conj w) 0 1; -planeDeriv γ (conj w) 1 0, planeDeriv γ (conj w) 1 1] := by
  have h1 : HasFDerivAt (fun w => conj (γ (conj w))) _ w :=
    Complex.conjCLE.hasFDerivAt.comp w (h.hasFDerivAt.comp w Complex.conjCLE.hasFDerivAt)
  rw [planeDeriv, h1.fderiv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeDeriv]

/-- An annulus and a half cylinder, cut open. -/
def tubeDomain (d : ℝ) : Set ℂ := {w | w.im ≠ 0 ∧ (|w.im| < d ∨ 0 < Real.cos w.re)}

/-- The map `γ` sends the annulus to the neighbourhoods of two points, in polar coordinates, and the
half cylinder to a strip. -/
structure IsTubePlane (d : ℝ) (γ : ℂ → ℂ) : Prop where
  periodic (w : ℂ) : γ (w + 2 * Real.pi) = γ w
  contDiffAt {w : ℂ} : w.im ≠ 0 → ContDiffAt ℝ ∞ γ w
  upper {w : ℂ} : w.im ∈ Ioo 0 d →
    γ w = d / 8 * Complex.I * Complex.exp (w.im / d - w.re * Complex.I)
  lower {w : ℂ} : w.im ∈ Ioo (-d) 0 →
    γ w = -(d / 8 * Complex.I * Complex.exp (-(w.im / d) + w.re * Complex.I))
  outer {w : ℂ} : 3 * d / 2 < |w.im| → γ w = Real.sin w.re + w.im * Complex.I
  det_pos {w : ℂ} : w ∈ tubeDomain d → 0 < (planeDeriv γ w).det
  lt_norm {w : ℂ} : w ∈ tubeDomain d → d / 8 < ‖γ w‖
  abs_re_lt {w : ℂ} : w ∈ tubeDomain d → |(γ w).re| < 1
  abs_im_lt {w : ℂ} : w ∈ tubeDomain d → |w.im| < 2 * d → |(γ w).im| < 2 * d
  re_pos {w : ℂ} : w ∈ tubeDomain d → Real.sin w.re ≠ 0 → 0 < (γ w).re * Real.sin w.re
  im_pos {w : ℂ} : w ∈ tubeDomain d → Real.cos w.re ≠ 0 → 0 < w.im * (γ w).im * Real.cos w.re
  upper_trace {w : ℂ} : w ∈ tubeDomain d → 0 < w.im →
    0 ≤ (planeDeriv γ w * complexMatrix (Complex.exp (w.re * Complex.I))).trace
  lower_trace {w : ℂ} : w ∈ tubeDomain d → w.im < 0 →
    0 ≤ (planeDeriv γ w * complexMatrix (Complex.exp (-w.re * Complex.I))).trace
  injective {w w' : ℂ} : w ∈ tubeDomain d → w' ∈ tubeDomain d → 0 < w.im * w'.im → γ w = γ w' →
    Circle.exp w.re = Circle.exp w'.re ∧ w.im = w'.im

/-- The inequalities off the annulus. -/
private theorem tube_inequalities {d x e S T c s : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (hx : d ≤ x)
    (he : e ∈ Ioo (d / 8) d) (hS : S ∈ Icc (0 : ℝ) 1) (hT : 0 ≤ T) (hc : 0 < c)
    (hs : s ^ 2 + c ^ 2 = 1) :
    0 < ((1 - S) * e + S) * c * (((1 - S) * (e / d) - T * e) * c + T * x + S) +
      (1 - S) * e * s * (((1 - S) * (e / d) - T * e + T) * s) ∧
    (d / 8) ^ 2 < (((1 - S) * e + S) * s) ^ 2 + ((1 - S) * e * c + S * x) ^ 2 ∧
    |((1 - S) * e + S) * s| < 1 ∧ (x < 2 * d → |(1 - S) * e * c + S * x| < 2 * d) ∧
    0 < (1 - S) * e + S ∧ 0 < (1 - S) * e * c + S * x ∧
    0 ≤ (1 - S) * e + ((1 - S) * (e / d) - T * e) + S * c ^ 2 + S * c + T * (s ^ 2 + x * c) := by
  obtain ⟨hd0, hd1⟩ := hd
  obtain ⟨he0, he1⟩ := he
  obtain ⟨h7, h7'⟩ := hS
  have hcc : c ≤ 1 := by nlinarith
  have h12 : 0 ≤ 1 - S := sub_nonneg.2 h7'
  have h13 : ∀ p > 0, ∀ q > 0, 0 < (1 - S) * p + S * q := fun p hp q hq => by
    rcases h7.eq_or_lt with h | h
    · rw [← h]
      linarith
    · positivity
  have h14 : 0 < e := by linarith
  have h15 : e * c ≤ e := mul_le_of_le_one_right h14.le hcc
  have h16 := h13 e h14 1 one_pos
  have h17 := h13 (e * c) (by positivity) x (by linarith)
  refine ⟨?_, ?_, ?_, fun h => ?_, by linarith, by linarith, ?_⟩
  · have h18 := h13 (e / d * c) (by positivity) 1 one_pos
    have h19 := mul_pos (mul_pos h16 hc) (add_pos_of_pos_of_nonneg h18
      (mul_nonneg hT (show 0 ≤ x - e * c by linarith)))
    have h20 := mul_nonneg (mul_nonneg h12 h14.le) (mul_nonneg (sq_nonneg s)
      (add_nonneg (mul_nonneg h12 (div_pos h14 hd0).le)
        (mul_nonneg hT (show 0 ≤ 1 - e by linarith))))
    linarith
  · have h18 : e ≤ (1 - S) * e + S := by nlinarith
    have h19 : e * c ≤ (1 - S) * e * c + S * x := by nlinarith
    calc (d / 8) ^ 2 < e ^ 2 := by gcongr
      _ = e ^ 2 * s ^ 2 + (e * c) ^ 2 := by rw [mul_pow, ← mul_add, hs, mul_one]
      _ ≤ _ := by
        rw [mul_pow _ s]
        exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h14.le h18 2) (sq_nonneg s))
          (pow_le_pow_left₀ (by positivity) h19 2)
  · rw [mul_one] at h16
    have h18 : (1 - S) * e + S ≤ 1 := by nlinarith
    rw [← sq_lt_one_iff_abs_lt_one, mul_pow]
    refine (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h16.le h18)).trans_lt ?_
    have h19 := pow_pos hc 2
    linarith
  · have h18 := h13 (2 * d - e * c) (by linarith) (2 * d - x) (by linarith)
    rw [abs_lt]
    constructor <;> linarith
  · have h18 : 0 ≤ s ^ 2 + x * c - e := by nlinarith
    have h19 := mul_nonneg hT h18
    have h20 := mul_nonneg h12 (add_pos h14 (div_pos h14 hd0)).le
    have h21 := mul_nonneg h7 (add_pos (pow_pos hc 2) hc).le
    linarith

/-- The image of a point moves up with the point. -/
private theorem tube_monotone {x x' ε ε' S S' c c' s s' : ℝ} (hx : x < x') (hε : ε < ε')
    (hε0 : 0 < ε) (hS0 : 0 ≤ S) (hS : S ≤ S') (hS1 : S' ≤ 1) (h : S < S' → ε < 1 ∧ ε < x')
    (hc : 0 < c) (hc' : 0 < c') (hs : s ^ 2 + c ^ 2 = 1) (hs' : s' ^ 2 + c' ^ 2 = 1)
    (h0 : ((1 - S) * ε + S) * s = ((1 - S') * ε' + S') * s') :
    (1 - S) * ε * c + S * x < (1 - S') * ε' * c' + S' * x' := by
  have h1 : 0 < (1 - S) * ε + S := by
    rcases hS0.eq_or_lt with h | h
    · rw [← h]
      linarith
    · nlinarith
  have h2 : (1 - S) * ε + S ≤ (1 - S') * ε' + S' := by
    rcases hS.eq_or_lt with h | h3
    · rw [← h]
      nlinarith
    · nlinarith [h h3]
  have h3 : s' ^ 2 ≤ s ^ 2 := by
    have h4 : ((1 - S) * ε + S) ^ 2 * s ^ 2 = ((1 - S') * ε' + S') ^ 2 * s' ^ 2 := by
      rw [← mul_pow, h0, mul_pow]
    refine le_of_mul_le_mul_left (a := ((1 - S) * ε + S) ^ 2) ?_ (by positivity)
    rw [h4]
    gcongr
  have h4 : c ≤ c' := le_of_sq_le_sq (by linarith) hc'.le
  have h5 := mul_nonneg (mul_nonneg (sub_nonneg.2 hS1) (hε0.trans hε).le) (sub_nonneg.2 h4)
  have h6 := mul_nonneg hc.le (mul_nonneg (sub_nonneg.2 hS1) (sub_nonneg.2 hε.le))
  have h7 := mul_nonneg hS0 (sub_nonneg.2 hx.le)
  rcases hS.eq_or_lt with rfl | h8
  · rcases hS1.eq_or_lt with rfl | h8
    · linarith
    · have h9 := mul_pos hc (mul_pos (sub_pos.2 h8) (sub_pos.2 hε))
      linarith
  · have h9 : c * ε ≤ ε := mul_le_of_le_one_left hε0.le (by nlinarith)
    have h10 := mul_pos (sub_pos.2 h8) (show 0 < x' - c * ε by linarith [h h8])
    linarith

/-- The upper half of the map. -/
private theorem exists_upperTube {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) : ∃ γ : ℂ → ℂ,
    (∀ w, γ (w + 2 * Real.pi) = γ w) ∧ ContDiff ℝ ∞ γ ∧
    (∀ w : ℂ, w.im < d → γ w = d / 8 * Complex.I * Complex.exp (w.im / d - w.re * Complex.I)) ∧
    (∀ w : ℂ, 3 * d / 2 < w.im → γ w = Real.sin w.re + w.im * Complex.I) ∧
    (∀ w ∈ tubeDomain d, 0 < w.im → 0 < (planeDeriv γ w).det ∧ d / 8 < ‖γ w‖ ∧ |(γ w).re| < 1 ∧
      (w.im < 2 * d → |(γ w).im| < 2 * d) ∧
      (Real.sin w.re ≠ 0 → 0 < (γ w).re * Real.sin w.re) ∧
      (Real.cos w.re ≠ 0 → 0 < (γ w).im * Real.cos w.re) ∧
      0 ≤ (planeDeriv γ w * complexMatrix (Complex.exp (w.re * Complex.I))).trace) ∧
    ∀ w ∈ tubeDomain d, ∀ w' ∈ tubeDomain d, 0 < w.im → 0 < w'.im → γ w = γ w' →
      Circle.exp w.re = Circle.exp w'.re ∧ w.im = w'.im := by
  obtain ⟨hd0, hd1⟩ := hd
  obtain ⟨σ, hσ, hmon, hσ1, hσa, hσb⟩ := exists_step (show d < 3 * d / 2 by linarith)
  set ε : ℝ → ℝ := fun x => d / 8 * Real.exp (x / d) with hε
  have hε1 : ContDiff ℝ ∞ ε := by fun_prop
  set B : ℝ → ℝ := fun x => (1 - σ x) * ε x with hB
  set γ : ℂ → ℂ := fun w =>
    ⟨(B w.im + σ w.im) * Real.sin w.re, B w.im * Real.cos w.re + σ w.im * w.im⟩ with hγ
  have hεd : ∀ x, HasDerivAt ε (ε x / d) x := fun x => by
    have h := (((hasDerivAt_id x).div_const d).exp).const_mul (d / 8)
    refine h.congr_deriv ?_
    simp only [hε, id]
    ring
  have hσd := fun x => (hσ.differentiable (by simp) x).hasDerivAt
  have hBd : ∀ x, HasDerivAt B (-deriv σ x * ε x + (1 - σ x) * (ε x / d)) x := fun x =>
    ((hσd x).const_sub 1).fun_mul (hεd x)
  -- the derivative
  have h1 : ∀ w : ℂ, planeDeriv γ w = !![(B w.im + σ w.im) * Real.cos w.re,
      -(B w.im * Real.sin w.re); (deriv B w.im + deriv σ w.im) * Real.sin w.re,
      deriv B w.im * Real.cos w.re + deriv σ w.im * w.im + σ w.im] := fun w => by
    have hx := Complex.reCLM.hasFDerivAt (x := w)
    have hy := Complex.imCLM.hasFDerivAt (x := w)
    have a1 : HasFDerivAt (fun w : ℂ => B w.im) _ w :=
      HasDerivAt.comp_hasFDerivAt (h₂ := B) w (hBd w.im).differentiableAt.hasDerivAt hy
    have a2 : HasFDerivAt (fun w : ℂ => σ w.im) _ w :=
      HasDerivAt.comp_hasFDerivAt (h₂ := σ) w (hσd w.im) hy
    have a3 : HasFDerivAt (fun w : ℂ => Real.sin w.re) _ w :=
      HasDerivAt.comp_hasFDerivAt (h₂ := Real.sin) w (Real.hasDerivAt_sin w.re) hx
    have a4 : HasFDerivAt (fun w : ℂ => Real.cos w.re) _ w :=
      HasDerivAt.comp_hasFDerivAt (h₂ := Real.cos) w (Real.hasDerivAt_cos w.re) hx
    refine (planeDeriv_eq ((a1.fun_add a2).fun_mul a3)
      ((a1.fun_mul a4).fun_add (a2.fun_mul hy))).trans ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  -- near the hole
  have h2 : ∀ x < d, σ x = 0 ∧ deriv σ x = 0 := fun x hx => ⟨hσa x hx.le, by
    have h3 : σ =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hx] with t ht using hσa t (le_of_lt ht)
    rw [h3.deriv_eq, deriv_const]⟩
  have hε0 : ∀ x > 0, d / 8 < ε x := fun x hx => by
    have h3 : 1 < Real.exp (x / d) := Real.one_lt_exp_iff.2 (by positivity)
    simp only [hε]
    nlinarith
  have hεm : StrictMono ε := fun x y hxy => by
    simp only [hε]
    gcongr
  have hε2 : ∀ x ≤ 3 * d / 2, ε x < d := fun x hx => by
    have h3 : Real.exp (x / d) ≤ Real.exp 2 := Real.exp_le_exp.2 ((div_le_iff₀ hd0).2 (by linarith))
    have h4 : Real.exp 2 < 8 := by
      have h5 := Real.exp_one_lt_d9
      have h6 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h6]
      nlinarith [Real.exp_pos 1]
    simp only [hε]
    nlinarith
  -- far from it
  have h3 : ∀ x, d ≤ x → ∃ e ∈ Ioo (d / 8) d, (1 - σ x) * ε x = (1 - σ x) * e ∧
      deriv σ x * ε x = deriv σ x * e := fun x hx => by
    rcases le_or_gt x (3 * d / 2) with h | h
    · exact ⟨ε x, ⟨hε0 x (by linarith), hε2 x h⟩, rfl, rfl⟩
    · have h3 : σ =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds h] with t ht using hσb t (le_of_lt ht)
      refine ⟨d / 2, ⟨by linarith, by linarith⟩, ?_, ?_⟩
      · rw [hσb x h.le, sub_self, zero_mul, zero_mul]
      · rw [h3.deriv_eq, deriv_const, zero_mul, zero_mul]
  have hBc : ContDiff ℝ ∞ B := by fun_prop
  clear_value B ε
  have h4 : ∀ w ∈ tubeDomain d, 0 < w.im → 0 < (planeDeriv γ w).det ∧ d / 8 < ‖γ w‖ ∧
      |(γ w).re| < 1 ∧ (w.im < 2 * d → |(γ w).im| < 2 * d) ∧
      (Real.sin w.re ≠ 0 → 0 < (γ w).re * Real.sin w.re) ∧
      (Real.cos w.re ≠ 0 → 0 < (γ w).im * Real.cos w.re) ∧
      0 ≤ (planeDeriv γ w * complexMatrix (Complex.exp (w.re * Complex.I))).trace :=
      fun w hw hw0 => by
    have hs := Real.sin_sq_add_cos_sq w.re
    have h4 : ‖γ w‖ ^ 2 = (γ w).re ^ 2 + (γ w).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have h5 : (planeDeriv γ w * complexMatrix (Complex.exp (w.re * Complex.I))).trace =
        B w.im + deriv B w.im + σ w.im * Real.cos w.re ^ 2 + σ w.im * Real.cos w.re +
          deriv σ w.im * (Real.sin w.re ^ 2 + w.im * Real.cos w.re) := by
      rw [h1, complexMatrix, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Matrix.trace_fin_two]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination (B w.im + deriv B w.im) * hs
    rw [h5, h1, Matrix.det_fin_two_of, (hBd w.im).deriv]
    have h8 : (γ w).re = (B w.im + σ w.im) * Real.sin w.re := rfl
    have h9 : (γ w).im = B w.im * Real.cos w.re + σ w.im * w.im := rfl
    have hs1 := abs_le.1 (Real.abs_sin_le_one w.re)
    have hc1 := abs_le.1 (Real.abs_cos_le_one w.re)
    rcases lt_or_ge w.im d with h | h
    · obtain ⟨h6, h7⟩ := h2 w.im h
      have h10 := hε0 w.im hw0
      have h11 := hε2 w.im (by linarith)
      have h12 : 0 < ε w.im := by linarith
      have h13 : B w.im = ε w.im := by simp [hB, h6]
      rw [h8, h9, h13, h6] at h4
      rw [h8, h9, h6, h7, h13]
      simp only [add_zero, zero_mul, sub_zero, one_mul, neg_zero, zero_add] at h4 ⊢
      refine ⟨?_, ?_, ?_, fun _ => ?_, fun h => ?_, fun h => ?_, by positivity⟩
      · have h14 : ε w.im * Real.cos w.re * (ε w.im / d * Real.cos w.re) -
            -(ε w.im * Real.sin w.re) * (ε w.im / d * Real.sin w.re) = ε w.im ^ 2 / d := by
          linear_combination ε w.im ^ 2 / d * hs
        rw [h14]
        positivity
      · refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
        rw [h4, mul_pow, mul_pow, ← mul_add, hs, mul_one]
        gcongr
      · rw [abs_mul, abs_of_pos h12]
        exact (mul_le_of_le_one_right h12.le (Real.abs_sin_le_one _)).trans_lt (h11.trans hd1)
      · rw [abs_mul, abs_of_pos h12]
        exact (mul_le_of_le_one_right h12.le (Real.abs_cos_le_one _)).trans_lt (by linarith)
      · rw [mul_assoc]
        exact mul_pos h12 (mul_self_pos.2 h)
      · rw [mul_assoc]
        exact mul_pos h12 (mul_self_pos.2 h)
    · obtain ⟨e, ⟨he0, he1⟩, he2, he3⟩ := h3 w.im h
      have hc : 0 < Real.cos w.re := hw.2.resolve_left (by rwa [not_lt, abs_of_pos hw0])
      have h6 : 0 ≤ deriv σ w.im := hmon.deriv_nonneg
      obtain ⟨h7, h7'⟩ := hσ1 w.im
      have h10 : B w.im = (1 - σ w.im) * e := by rw [hB, ← he2]
      have h11 : -deriv σ w.im * ε w.im + (1 - σ w.im) * (ε w.im / d) =
          (1 - σ w.im) * (e / d) - deriv σ w.im * e := by
        linear_combination -he3 + he2 / d
      rw [h8, h9, h10] at h4
      rw [h8, h9, h11, h10]
      obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ :=
        tube_inequalities ⟨hd0, hd1⟩ h ⟨he0, he1⟩ (hσ1 w.im) h6 hc hs
      refine ⟨by linarith, ?_, i3, i4, fun h' => ?_, fun _ => mul_pos i6 hc, i7⟩
      · refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
        rwa [h4]
      · rw [mul_assoc]
        exact mul_pos i5 (mul_self_pos.2 h')
  have h5 : ∀ w ∈ tubeDomain d, ∀ w' ∈ tubeDomain d, 0 < w.im → w.im < w'.im → γ w ≠ γ w' :=
      fun w hw w' hw' h0 h h' => by
    have a1 : (B w.im + σ w.im) * Real.sin w.re = (B w'.im + σ w'.im) * Real.sin w'.re :=
      congrArg Complex.re h'
    have a2 : B w.im * Real.cos w.re + σ w.im * w.im =
        B w'.im * Real.cos w'.re + σ w'.im * w'.im := congrArg Complex.im h'
    have hs := Real.sin_sq_add_cos_sq w.re
    have hs' := Real.sin_sq_add_cos_sq w'.re
    have h0' := h0.trans h
    have h6 := hεm h
    have h7 := hε0 w.im h0
    rcases lt_or_ge w'.im d with h8 | h8
    · simp only [hB, (h2 w.im (h.trans h8)).1, (h2 w'.im h8).1, sub_zero, one_mul, zero_mul,
        add_zero] at a1 a2
      have h9 : ε w.im ^ 2 = ε w'.im ^ 2 := by
        linear_combination (-ε w.im ^ 2) * hs + ε w'.im ^ 2 * hs' +
          (ε w.im * Real.sin w.re + ε w'.im * Real.sin w'.re) * a1 +
          (ε w.im * Real.cos w.re + ε w'.im * Real.cos w'.re) * a2
      nlinarith
    · have hc' : 0 < Real.cos w'.re := hw'.2.resolve_left (by rwa [not_lt, abs_of_pos h0'])
      have h9 : 0 < (γ w').im := pos_of_mul_pos_left ((h4 w' hw' h0').2.2.2.2.2.1 hc'.ne') hc'.le
      have hc : 0 < Real.cos w.re := by
        by_contra hc
        have h10 := hw.2.resolve_right hc
        rw [abs_of_pos h0] at h10
        have h11 : (γ w').im = ε w.im * Real.cos w.re := by
          rw [← h']
          simp [hγ, hB, (h2 _ h10).1]
        rw [h11] at h9
        exact hc (pos_of_mul_pos_right h9 (by linarith))
      simp only [hB] at a1 a2
      refine (tube_monotone h h6 (by linarith) (hσ1 _).1 (hmon h.le) (hσ1 _).2 (fun h10 => ?_) hc
        hc' hs hs' a1).ne a2
      have h11 : w.im < 3 * d / 2 := by
        by_contra h11
        exact (hσ1 w'.im).2.not_gt (by rwa [hσb _ (not_lt.1 h11)] at h10)
      have h12 := hε2 _ h11.le
      exact ⟨by linarith, by linarith⟩
  refine ⟨γ, fun w => ?_, ?_, fun w hw => ?_, fun w hw => ?_, h4, fun w hw w' hw' h0 h0' h => ?_⟩
  · have h4 : (w + 2 * Real.pi).re = w.re + 2 * Real.pi ∧ (w + 2 * Real.pi).im = w.im := by simp
    simp only [hγ, h4.1, h4.2, Real.sin_add_two_pi, Real.cos_add_two_pi]
  · have h4 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((B p.2 + σ p.2) * Real.sin p.1,
        B p.2 * Real.cos p.1 + σ p.2 * p.2) := by fun_prop
    exact (Complex.equivRealProdCLM.symm.contDiff.comp h4).comp Complex.equivRealProdCLM.contDiff
  · have h4 := (h2 w.im hw).1
    have h5 : Complex.exp (w.im / d - w.re * Complex.I) =
        Real.exp (w.im / d) * (Real.cos w.re - Real.sin w.re * Complex.I) := by
      rw [sub_eq_add_neg, Complex.exp_add, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg,
        Complex.sin_neg]
      push_cast
      ring
    rw [h5]
    refine Complex.ext ?_ ?_ <;>
      simp [hγ, hB, h4, hε, -Complex.ofReal_exp, -Complex.ofReal_sin, -Complex.ofReal_cos] <;> ring
  · have h4 := hσb w.im hw.le
    refine Complex.ext ?_ ?_ <;> simp [hγ, hB, h4, -Complex.ofReal_sin]
  · have h6 : w.im = w'.im := by
      rcases lt_trichotomy w.im w'.im with h6 | h6 | h6
      · exact absurd h (h5 w hw w' hw' h0 h6)
      · exact h6
      · exact absurd h.symm (h5 w' hw' w hw h0' h6)
    have a1 : (B w.im + σ w.im) * Real.sin w.re = (B w'.im + σ w'.im) * Real.sin w'.re :=
      congrArg Complex.re h
    have a2 : B w.im * Real.cos w.re + σ w.im * w.im =
        B w'.im * Real.cos w'.re + σ w'.im * w'.im := congrArg Complex.im h
    rw [← h6] at a1 a2
    have h7 : 0 < ε w.im := by linarith [hε0 w.im h0]
    have h8 : Real.sin w.re = Real.sin w'.re := by
      refine mul_left_cancel₀ (ne_of_gt ?_) a1
      rcases (hσ1 w.im).1.eq_or_lt with h | h
      · simpa [hB, ← h] using h7
      · rw [hB]
        exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (hσ1 _).2) h7.le) h
    have h9 : Real.cos w.re = Real.cos w'.re := by
      rcases lt_or_ge w.im d with h | h
      · simpa [hB, (h2 _ h).1, h7.ne'] using a2
      · have hc := hw.2.resolve_left (by rwa [not_lt, abs_of_pos h0])
        have hc' := hw'.2.resolve_left (by rwa [not_lt, abs_of_pos h0', ← h6])
        have h10 : Real.cos w.re ^ 2 = Real.cos w'.re ^ 2 := by
          rw [Real.cos_sq', Real.cos_sq', h8]
        exact (pow_left_inj₀ hc.le hc'.le two_ne_zero).1 h10
    refine ⟨Circle.ext ?_, h6⟩
    rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_sin, h8, h9]

/-- **There is a map of the tube**: near the real axis it turns the angle and the distance into
polar coordinates about a point, far from the axis it is the sine of the angle. -/
theorem exists_isTubePlane {d : ℝ} (hd : d ∈ Ioo 0 1) : ∃ γ, IsTubePlane d γ := by
  obtain ⟨γ, h1, h2, h3, h4, h5, h6⟩ := exists_upperTube hd
  set δ : ℂ → ℂ := fun w => if 0 < w.im then γ w else conj (γ (conj w)) with hδ
  have a1 : ∀ w : ℂ, 0 < w.im → δ =ᶠ[𝓝 w] γ := fun w hw => by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw] with w hw
    exact if_pos hw
  have a2 : ∀ w : ℂ, w.im < 0 → δ =ᶠ[𝓝 w] fun w => conj (γ (conj w)) := fun w hw => by
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hw] with w hw
    exact if_neg (not_lt.2 (le_of_lt hw))
  have a3 : ∀ w ∈ tubeDomain d, conj w ∈ tubeDomain d := fun w hw => by
    simpa [tubeDomain] using hw
  have a4 : ∀ w ∈ tubeDomain d, 0 < (planeDeriv δ w).det ∧ d / 8 < ‖δ w‖ ∧ |(δ w).re| < 1 ∧
      (|w.im| < 2 * d → |(δ w).im| < 2 * d) ∧
      (Real.sin w.re ≠ 0 → 0 < (δ w).re * Real.sin w.re) ∧
      (Real.cos w.re ≠ 0 → 0 < w.im * (δ w).im * Real.cos w.re) ∧
      (0 < w.im → 0 ≤ (planeDeriv δ w * complexMatrix (Complex.exp (w.re * Complex.I))).trace) ∧
      (w.im < 0 →
        0 ≤ (planeDeriv δ w * complexMatrix (Complex.exp (-w.re * Complex.I))).trace) :=
      fun w hw => by
    rcases hw.1.lt_or_gt with h | h
    · have h' : 0 < (conj w).im := by simpa using h
      obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := h5 _ (a3 w hw) h'
      have h7 : planeDeriv δ w = !![planeDeriv γ (conj w) 0 0, -planeDeriv γ (conj w) 0 1;
          -planeDeriv γ (conj w) 1 0, planeDeriv γ (conj w) 1 1] := by
        rw [← planeDeriv_conj (h2.differentiable (by simp) _), planeDeriv, (a2 w h).fderiv_eq,
          planeDeriv]
      have h8 : Complex.exp (-w.re * Complex.I) = conj (Complex.exp (w.re * Complex.I)) := by
        rw [← Complex.exp_conj]
        simp
      rw [(a2 w h).eq_of_nhds, h7, abs_of_neg h, h8]
      simp only [Complex.conj_re, Complex.conj_im, Complex.norm_conj, abs_neg] at i4 i5 i6 i7 ⊢
      refine ⟨?_, i2, i3, i4, i5, fun h' => ?_, fun h' => absurd h' h.not_gt, fun _ => ?_⟩
      · rw [Matrix.det_fin_two] at i1
        rw [Matrix.det_fin_two_of]
        linarith
      · have h9 := mul_pos (neg_pos.2 h) (i6 h')
        linarith
      · refine i7.trans_eq ?_
        simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, complexMatrix]
    · obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := h5 w hw h
      have h7 : planeDeriv δ w = planeDeriv γ w := by
        rw [planeDeriv, (a1 w h).fderiv_eq, planeDeriv]
      rw [(a1 w h).eq_of_nhds, h7, abs_of_pos h]
      exact ⟨i1, i2, i3, i4, i5, fun h' => by rw [mul_assoc]; exact mul_pos h (i6 h'), fun _ => i7,
        fun h' => absurd h' h.not_gt⟩
  refine ⟨δ, fun w => ?_, fun {w} hw => ?_, fun {w} hw => ?_, fun {w} hw => ?_, fun {w} hw => ?_,
    fun hw => (a4 _ hw).1, fun hw => (a4 _ hw).2.1, fun hw => (a4 _ hw).2.2.1,
    fun hw => (a4 _ hw).2.2.2.1, fun hw => (a4 _ hw).2.2.2.2.1, fun hw => (a4 _ hw).2.2.2.2.2.1,
    fun hw => (a4 _ hw).2.2.2.2.2.2.1, fun hw => (a4 _ hw).2.2.2.2.2.2.2,
    fun {w w'} hw hw' h h' => ?_⟩
  · have h7 : (w + 2 * Real.pi).im = w.im := by simp
    have h8 : conj (w + 2 * Real.pi) = conj w + 2 * Real.pi := by simp [map_ofNat]
    simp only [hδ, h7, h8, h1]
  · rcases hw.lt_or_gt with h | h
    · have h7 : ContDiff ℝ ∞ fun w => conj (γ (conj w)) :=
        Complex.conjCLE.contDiff.comp (h2.comp Complex.conjCLE.contDiff)
      exact h7.contDiffAt.congr_of_eventuallyEq (a2 w h)
    · exact h2.contDiffAt.congr_of_eventuallyEq (a1 w h)
  · rw [(a1 w hw.1).eq_of_nhds, h3 w hw.2]
  · rw [(a2 w hw.2).eq_of_nhds, h3 _ (by simpa using (neg_lt.1 hw.1))]
    simp [← Complex.exp_conj, map_ofNat, neg_div]
  · rcases lt_or_ge 0 w.im with h | h
    · rw [(a1 w h).eq_of_nhds, h4 w (by rwa [abs_of_pos h] at hw)]
    · have h' : w.im < 0 := by
        rcases h.eq_or_lt with h | h
        · rw [h, abs_zero] at hw
          linarith [hd.1]
        · exact h
      rw [(a2 w h').eq_of_nhds, h4 _ (by rwa [abs_of_neg h', ← Complex.conj_im] at hw)]
      simp [-Complex.ofReal_sin]
  · rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h, h0⟩ | ⟨h, h0⟩
    · rw [(a1 w h).eq_of_nhds, (a1 w' h0).eq_of_nhds] at h'
      exact h6 w hw w' hw' h h0 h'
    · rw [(a2 w h).eq_of_nhds, (a2 w' h0).eq_of_nhds] at h'
      have h7 := h6 _ (a3 w hw) _ (a3 w' hw') (by simpa using h) (by simpa using h0)
        ((starRingEnd ℂ).injective h')
      simpa using h7

end FurtherProofs.PropertyP
