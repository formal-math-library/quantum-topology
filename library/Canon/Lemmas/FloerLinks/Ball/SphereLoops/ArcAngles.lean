/-
Angles of plane curves in the right half plane and an angle that falls at a nonzero speed.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Angles

The angle of a vector of the plane off the closed negative half axis, and for a curve that leaves
the positive vertical axis to the right and arrives at the negative one an angle that agrees with
that of the curve outside the open interval and falls at a nonzero speed on all of the closed
one.

## Main results

* `FloerLinks.SphereLoops.contDiffOn_angle`, `.hasDerivAt_angle`: smoothness and speed.
* `FloerLinks.SphereLoops.exists_fallingAngle`: the angle.
-/

open scoped ContDiff Topology Real
open Set Filter

noncomputable section

namespace FloerLinks.SphereLoops

/-- The angle of a smooth curve of the plane off the closed negative half axis is smooth. -/
theorem contDiffOn_angle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : E → ℝ}
    {S : Set E} (hu : ContDiffOn ℝ ∞ u S) (hv : ContDiffOn ℝ ∞ v S)
    (h : ∀ x ∈ S, 0 < u x ∨ v x ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => Complex.arg ⟨u x, v x⟩) S := by
  have hz : ContDiffOn ℝ ∞ (fun x => (⟨u x, v x⟩ : ℂ)) S :=
    (Complex.equivRealProdCLM.symm.contDiff).comp_contDiffOn (hu.prodMk hv)
  intro x hx
  have hlog : ContDiffAt ℝ ∞ Complex.log (⟨u x, v x⟩ : ℂ) :=
    (Complex.contDiffAt_log (h x hx : (⟨u x, v x⟩ : ℂ) ∈ Complex.slitPlane)).restrict_scalars ℝ
  exact ((Complex.imCLM.contDiff.contDiffAt.comp _ hlog).comp_contDiffWithinAt x (hz x hx)).congr
    (fun y _ => (Complex.log_im _).symm) (Complex.log_im _).symm

/-- The speed of the angle. -/
theorem hasDerivAt_angle {u v : ℝ → ℝ} {u' v' t : ℝ} (hu : HasDerivAt u u' t)
    (hv : HasDerivAt v v' t) (h : 0 < u t ∨ v t ≠ 0) :
    HasDerivAt (fun s => Complex.arg ⟨u s, v s⟩)
      ((u t * v' - v t * u') / (u t ^ 2 + v t ^ 2)) t := by
  have hz : HasDerivAt (fun s => (⟨u s, v s⟩ : ℂ)) ⟨u', v'⟩ t := by
    have h0 := hu.ofReal_comp.add (hv.ofReal_comp.mul_const Complex.I)
    rw [show (⟨u', v'⟩ : ℂ) = (u' : ℂ) + (v' : ℂ) * Complex.I from
      Complex.ext (by simp) (by simp)]
    refine h0.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    exact Complex.ext (by simp) (by simp)
  have hl : HasDerivAt (fun s => Complex.log ⟨u s, v s⟩) ((⟨u t, v t⟩ : ℂ)⁻¹ * ⟨u', v'⟩) t :=
    (Complex.hasStrictDerivAt_log (h : (⟨u t, v t⟩ : ℂ) ∈ Complex.slitPlane)).hasDerivAt.comp t hz
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hl
  refine (him.congr_of_eventuallyEq
    (Eventually.of_forall fun s => (Complex.log_im _).symm)).congr_deriv ?_
  simp [Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
  ring

/-- On the vertical axis the angle is a right one. -/
theorem angle_of_axis {c : ℝ} (hc : c ≠ 0) :
    Complex.arg ⟨0, c⟩ = if 0 < c then π / 2 else -(π / 2) := by
  split_ifs with h
  · exact Complex.arg_eq_pi_div_two_iff.2 ⟨rfl, h⟩
  · rw [Complex.arg_of_re_nonneg (le_refl (0 : ℝ))]
    have hn : ‖(⟨0, c⟩ : ℂ)‖ = -c := by
      rw [show (⟨0, c⟩ : ℂ) = (c : ℂ) * Complex.I from Complex.ext (by simp) (by simp), norm_mul,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (lt_of_le_of_ne (not_lt.1 h) hc)]
    rw [hn, div_neg, div_self hc, Real.arcsin_neg_one]

/-- **An angle that falls at a nonzero speed.**  The plane curve `(p, q)` goes from the positive
vertical axis through the right half plane to the negative one and lies to the left outside. -/
theorem exists_fallingAngle {p q : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) {a b : ℝ}
    (hab : a < b) (ha : p a = 0) (ha' : 0 < deriv p a) (hqa : q a = 1) (hb : p b = 0)
    (hb' : deriv p b < 0) (hqb : q b = -1) (hpos : ∀ θ ∈ Ioo a b, 0 < p θ) :
    ∃ δ > 0, ∃ γ : ℝ → ℝ, ContDiffOn ℝ ∞ γ (Ioo (a - δ) (b + δ)) ∧
      (∀ θ ∈ Ioo (a - δ) (b + δ), θ ∉ Ioo a b →
        γ θ = Complex.arg ⟨p θ, q θ⟩ ∧ q θ ≠ 0) ∧
      γ a = π / 2 ∧ γ b = -(π / 2) ∧ ∀ θ ∈ Icc a b, deriv γ θ < 0 := by
  set g : ℝ → ℝ := fun θ => Complex.arg ⟨p θ, q θ⟩
  have hga : g a = π / 2 := Complex.arg_eq_pi_div_two_iff.2 ⟨ha, by rw [show (⟨p a, q a⟩ : ℂ).im = q a from rfl, hqa]; norm_num⟩
  have hgb : g b = -(π / 2) := by
    have : g b = Complex.arg ⟨0, -1⟩ := by simp only [g, hb, hqb]
    rw [this, angle_of_axis (by norm_num), if_neg (by norm_num)]
  set S : Set ℝ := {θ | 0 < p θ ∨ q θ ≠ 0}
  have hS : IsOpen S := (isOpen_lt continuous_const hp.continuous).union
    (isOpen_ne_fun hq.continuous continuous_const)
  have hg : ContDiffOn ℝ ∞ g S := contDiffOn_angle hp.contDiffOn hq.contDiffOn fun x hx => hx
  have hgd : ∀ θ ∈ S, HasDerivAt g
      ((p θ * deriv q θ - q θ * deriv p θ) / (p θ ^ 2 + q θ ^ 2)) θ := fun θ h =>
    hasDerivAt_angle ((hp.differentiable (by simp)) θ).hasDerivAt
      ((hq.differentiable (by simp)) θ).hasDerivAt h
  have hdc : ContinuousOn (deriv g) S := hg.continuousOn_deriv_of_isOpen hS (by simp)
  -- zones at the ends where the angle falls and is near a right one
  have zone : ∀ c, c = a ∨ c = b → ∀ᶠ θ in 𝓝 c, θ ∈ S ∧ q θ ≠ 0 ∧ deriv g θ < 0 ∧
      (c = a → 1 < g θ) ∧ (c = b → g θ < -1) := by
    intro c hc
    have hq0 : q c ≠ 0 := by rcases hc with rfl | rfl <;> simp [hqa, hqb]
    have hcS : c ∈ S := Or.inr hq0
    have hneg : deriv g c < 0 := by
      rw [(hgd c hcS).deriv]
      rcases hc with rfl | rfl
      · rw [ha, hqa]; simpa using ha'
      · rw [hb, hqb]; simpa using hb'
    refine (hS.eventually_mem hcS).and ((hq.continuous.continuousAt.eventually_ne hq0).and
      (((hdc.continuousAt (hS.mem_nhds hcS)).eventually (Iio_mem_nhds hneg)).and ?_))
    have hgc := hg.continuousOn.continuousAt (hS.mem_nhds hcS)
    refine eventually_and.2 ⟨?_, ?_⟩
    · by_cases e : c = a
      · subst e
        exact (hgc.eventually (Ioi_mem_nhds (show (1 : ℝ) < g c by
          rw [hga]; linarith [Real.pi_gt_three]))).mono fun θ h _ => h
      · exact Eventually.of_forall fun θ h => absurd h e
    · by_cases e : c = b
      · subst e
        exact (hgc.eventually (Iio_mem_nhds (show g c < (-1 : ℝ) by
          rw [hgb]; linarith [Real.pi_gt_three]))).mono fun θ h _ => h
      · exact Eventually.of_forall fun θ h => absurd h e
  obtain ⟨da, hda, hza⟩ := Metric.eventually_nhds_iff.1 (zone a (Or.inl rfl))
  obtain ⟨db, hdb, hzb⟩ := Metric.eventually_nhds_iff.1 (zone b (Or.inr rfl))
  obtain ⟨δ, hδ, hδa, hδb, hδw⟩ : ∃ δ > 0, 2 * δ < da ∧ 2 * δ < db ∧ 6 * δ < b - a :=
    ⟨min (min (da / 3) (db / 3)) ((b - a) / 7),
      lt_min (lt_min (by positivity) (by positivity)) (by linarith),
      by linarith [(min_le_left (min (da / 3) (db / 3)) ((b - a) / 7)).trans (min_le_left _ _)],
      by linarith [(min_le_left (min (da / 3) (db / 3)) ((b - a) / 7)).trans (min_le_right _ _)],
      by linarith [min_le_right (min (da / 3) (db / 3)) ((b - a) / 7)]⟩
  have za : ∀ θ, a - δ < θ → θ ≤ a + 2 * δ →
      θ ∈ S ∧ q θ ≠ 0 ∧ deriv g θ < 0 ∧ 1 < g θ := fun θ h h' => by
    obtain ⟨h1, h2, h3, h4, -⟩ := hza (y := θ) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    exact ⟨h1, h2, h3, h4 rfl⟩
  have zb : ∀ θ, b - 2 * δ ≤ θ → θ < b + δ →
      θ ∈ S ∧ q θ ≠ 0 ∧ deriv g θ < 0 ∧ g θ < -1 := fun θ h h' => by
    obtain ⟨h1, h2, h3, -, h5⟩ := hzb (y := θ) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    exact ⟨h1, h2, h3, h5 rfl⟩
  have hwS : ∀ θ ∈ Ioo (a - δ) (b + δ), θ ∈ S := fun θ h => by
    rcases le_or_gt θ (a + 2 * δ) with h1 | h1
    · exact (za θ h.1 h1).1
    rcases le_or_gt (b - 2 * δ) θ with h2 | h2
    · exact (zb θ h2 h.2).1
    exact Or.inl (hpos θ ⟨by linarith, by linarith⟩)
  let A : ℝ → ℝ := fun θ => Real.smoothTransition ((θ - (a + δ)) / δ)
  let B : ℝ → ℝ := fun θ => Real.smoothTransition ((θ - (b - 2 * δ)) / δ)
  let ℓ : ℝ → ℝ := fun θ => -((θ - (a + b) / 2) / (b - a))
  have hA : ContDiff ℝ ∞ A := Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)
  have hB : ContDiff ℝ ∞ B := Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)
  have hℓ : ContDiff ℝ ∞ ℓ := ((contDiff_id.sub contDiff_const).div_const _).neg
  have A0 : ∀ θ ≤ a + δ, A θ = 0 := fun θ h => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  have A1 : ∀ θ, a + 2 * δ ≤ θ → A θ = 1 := fun θ h => Real.smoothTransition.one_of_one_le
    (by rw [le_div_iff₀ hδ]; linarith)
  have B0 : ∀ θ ≤ b - 2 * δ, B θ = 0 := fun θ h => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  have B1 : ∀ θ, b - δ ≤ θ → B θ = 1 := fun θ h => Real.smoothTransition.one_of_one_le
    (by rw [le_div_iff₀ hδ]; linarith)
  let γ : ℝ → ℝ := fun θ => (1 - A θ + B θ) * g θ + (A θ - B θ) * ℓ θ
  have hγ : ∀ θ ∈ Ioo (a - δ) (b + δ), θ ≤ a + δ ∨ b - δ ≤ θ → γ θ = g θ := by
    rintro θ - (h | h)
    · simp only [γ, A0 θ h, B0 θ (by linarith)]; ring
    · simp only [γ, B1 θ h, A1 θ (by linarith)]; ring
  refine ⟨δ, hδ, γ, ((((contDiff_const.sub hA).add hB).contDiffOn.mul (hg.mono hwS)).add
    ((hA.sub hB).mul hℓ).contDiffOn), fun θ hθ hn => ?_, ?_, ?_, fun θ hθ => ?_⟩
  · rcases le_or_gt θ a with h | h
    · exact ⟨hγ θ hθ (Or.inl (by linarith)), (za θ hθ.1 (by linarith)).2.1⟩
    · have hb : b ≤ θ := not_lt.1 fun h' => hn ⟨h, h'⟩
      exact ⟨hγ θ hθ (Or.inr (by linarith)), (zb θ (by linarith) hθ.2).2.1⟩
  · rw [hγ a ⟨by linarith, by linarith⟩ (Or.inl (by linarith)), hga]
  · rw [hγ b ⟨by linarith, by linarith⟩ (Or.inr (by linarith)), hgb]
  · have hθS := hwS θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have dA := ((hA.differentiable (by simp)) θ).hasDerivAt
    have dB := ((hB.differentiable (by simp)) θ).hasDerivAt
    have dℓ : HasDerivAt ℓ (-(1 / (b - a))) θ :=
      (((hasDerivAt_id θ).sub_const _).div_const _).neg
    have dg := (hg.differentiableOn (by simp)).differentiableAt (hS.mem_nhds hθS) |>.hasDerivAt
    have hd : deriv γ θ = (1 - A θ + B θ) * deriv g θ + (A θ - B θ) * -(1 / (b - a)) +
        deriv A θ * (ℓ θ - g θ) + deriv B θ * (g θ - ℓ θ) := by
      have hd' : HasDerivAt γ _ θ := (((dA.const_sub 1).add dB).mul dg).add ((dA.sub dB).mul dℓ)
      rw [hd'.deriv]
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    have hA' : 0 ≤ deriv A θ := (Monotone.deriv_nonneg (fun x y h =>
      Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hδ.le)))
    have hB' : 0 ≤ deriv B θ := (Monotone.deriv_nonneg (fun x y h =>
      Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hδ.le)))
    have hk : 0 < 1 / (b - a) := by have : 0 < b - a := sub_pos.2 hab; positivity
    have hℓI : -1 ≤ ℓ θ ∧ ℓ θ ≤ 1 := by
      simp only [ℓ]
      have h1 : (θ - (a + b) / 2) / (b - a) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith [hθ.2]
      have h2 : -1 ≤ (θ - (a + b) / 2) / (b - a) := by
        rw [le_div_iff₀ (by linarith)]; linarith [hθ.1]
      constructor <;> linarith
    have hA1 : A θ ≤ 1 := Real.smoothTransition.le_one _
    have hB1 : B θ ≤ 1 := Real.smoothTransition.le_one _
    have hA0' : 0 ≤ A θ := Real.smoothTransition.nonneg _
    have hB0' : 0 ≤ B θ := Real.smoothTransition.nonneg _
    rw [hd]
    rcases le_or_gt θ (a + 2 * δ) with h1 | h1
    · obtain ⟨-, -, h3, h4⟩ := za θ (by linarith [hθ.1]) h1
      have eB : B θ = 0 := B0 θ (by linarith)
      have dB0 : deriv B θ = 0 := by
        have : B =ᶠ[𝓝 θ] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds (show θ < b - 2 * δ by linarith)] with x hx using B0 x hx.le
        rw [this.deriv_eq, deriv_const]
      rw [eB, dB0]
      rcases hA0'.eq_or_lt with h | h
      · rw [← h]
        nlinarith
      · nlinarith [mul_pos h hk, mul_nonneg (sub_nonneg.2 hA1) (neg_pos.2 h3).le]
    · have eA : A θ = 1 := A1 θ h1.le
      have dA0 : deriv A θ = 0 := by
        have : A =ᶠ[𝓝 θ] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds h1] with x hx using A1 x hx.le
        rw [this.deriv_eq, deriv_const]
      rw [eA, dA0]
      rcases le_or_gt (b - 2 * δ) θ with h2 | h2
      · obtain ⟨-, -, h3, h4⟩ := zb θ h2 (by linarith [hθ.2])
        rcases hB1.eq_or_lt with h | h
        · rw [h]
          nlinarith
        · nlinarith [mul_pos (sub_pos.2 h) hk, mul_nonneg hB0' (neg_pos.2 h3).le]
      · have eB : B θ = 0 := B0 θ h2.le
        have dB0 : deriv B θ = 0 := by
          have : B =ᶠ[𝓝 θ] fun _ => 0 := by
            filter_upwards [Iio_mem_nhds h2] with x hx using B0 x hx.le
          rw [this.deriv_eq, deriv_const]
        rw [eB, dB0]
        linarith

end FloerLinks.SphereLoops

end
