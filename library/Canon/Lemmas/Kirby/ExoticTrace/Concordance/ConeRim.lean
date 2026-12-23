/-
A disc whose radius is that of the parameter near the rim becomes the cone over its boundary there.
-/
import Canon.Lemmas.Kirby.ExoticTrace.Concordance.FingerMove

/-!
# The cone at the rim

Near the rim of a disc whose radius there is that of the parameter, the levels are replaced by
the levels nearer the boundary, by a factor that depends on the radius alone.  The radius is
unchanged, so it still grows, and the disc becomes the cone over its boundary curve.

## Main results

* `Kirby.ExoticTrace.exists_coneRim`: the coned disc.
-/

open Set Metric Function Filter
open scoped Topology ContDiff InnerProductSpace

noncomputable section

namespace Kirby.ExoticTrace

/-- The factor that moves a squared radius `s` near `1` to `1`. -/
def rimFactor (a s : ℝ) : ℝ := 1 + nearCentre a ((s - 1 : ℝ) : ℂ) * ((√s)⁻¹ - 1)

/-- A disc read further out, shrunk back to its radius. -/
def coneMap (d : ℂ → EuclideanSpace ℝ (Fin 4)) (a : ℝ) (z : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  (rimFactor a (‖z‖ ^ 2))⁻¹ • d (rimFactor a (‖z‖ ^ 2) • z)

variable {a : ℝ} {z : ℂ} {d : ℂ → EuclideanSpace ℝ (Fin 4)}

theorem contDiffAt_rimFactor {s : ℝ} (hs : 0 < s) : ContDiffAt ℝ ∞ (rimFactor a) s :=
  contDiffAt_const.add (((contDiff_nearCentre a).comp
    (Complex.ofRealCLM.contDiff.comp (contDiff_id.sub contDiff_const))).contDiffAt.mul
      (((Real.contDiffAt_sqrt hs.ne').inv (Real.sqrt_ne_zero'.2 hs)).sub contDiffAt_const))

theorem rimFactor_eq_one (ha : 0 < a) {s : ℝ} (hs : a ≤ (s - 1) ^ 2) : rimFactor a s = 1 := by
  rw [rimFactor, nearCentre_eq_zero ha (by rwa [Complex.norm_real, Real.norm_eq_abs, sq_abs]),
    zero_mul, add_zero]

theorem rimFactor_eq_inv (ha : 0 < a) (hz : (‖z‖ ^ 2 - 1) ^ 2 ≤ a / 2) :
    rimFactor a (‖z‖ ^ 2) = ‖z‖⁻¹ := by
  rw [rimFactor, nearCentre_eq_one ha (by rwa [Complex.norm_real, Real.norm_eq_abs, sq_abs]),
    Real.sqrt_sq (norm_nonneg z)]
  ring

/-- The factor moves the radius towards `1`. -/
theorem rimFactor_mul_norm (hz : z ≠ 0) :
    ∃ t ∈ Icc (0 : ℝ) 1, rimFactor a (‖z‖ ^ 2) * ‖z‖ = (1 - t) * ‖z‖ + t := by
  refine ⟨nearCentre a ((‖z‖ ^ 2 - 1 : ℝ) : ℂ),
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_⟩
  have := norm_ne_zero_iff.2 hz
  rw [rimFactor, Real.sqrt_sq (norm_nonneg z)]
  field_simp
  ring

theorem abs_norm_rimFactor_smul_sub_one_le (hz : z ≠ 0) :
    |‖rimFactor a (‖z‖ ^ 2) • z‖ - 1| ≤ |‖z‖ - 1| := by
  obtain ⟨t, ⟨h0, h1⟩, e⟩ := rimFactor_mul_norm (a := a) hz
  have hpos : 0 < rimFactor a (‖z‖ ^ 2) * ‖z‖ := by
    rw [e]
    rcases h1.eq_or_lt with rfl | h
    · simp
    · have := mul_pos (sub_pos.2 h) (norm_pos_iff.2 hz)
      linarith
  rw [norm_smul, Real.norm_of_nonneg ((pos_iff_pos_of_mul_pos hpos).2 (norm_pos_iff.2 hz)).le, e,
    show (1 - t) * ‖z‖ + t - 1 = (1 - t) * (‖z‖ - 1) by ring, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)

theorem rimFactor_pos (hz : z ≠ 0) : 0 < rimFactor a (‖z‖ ^ 2) := by
  obtain ⟨t, ⟨h0, h1⟩, e⟩ := rimFactor_mul_norm (a := a) hz
  refine (mul_pos_iff_of_pos_right (norm_pos_iff.2 hz)).1 ?_
  rw [e]
  rcases h1.eq_or_lt with rfl | h
  · simp
  · have := mul_pos (sub_pos.2 h) (norm_pos_iff.2 hz)
    linarith

theorem contDiffAt_coneMap (hd : ContDiff ℝ ∞ d) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (coneMap d a) z := by
  have hf : ContDiffAt ℝ ∞ (fun y : ℂ => rimFactor a (‖y‖ ^ 2)) z :=
    (contDiffAt_rimFactor (by positivity)).comp z (contDiff_norm_sq ℝ).contDiffAt
  exact (hf.inv (rimFactor_pos hz).ne').smul
    (hd.contDiffAt.comp z (hf.smul contDiffAt_id))

/-- In the collar the cone keeps the radius. -/
theorem norm_coneMap {η : ℝ} (hnorm : ∀ z, |‖z‖ - 1| ≤ η → ‖d z‖ = ‖z‖) (hz : z ≠ 0)
    (hη : |‖z‖ - 1| ≤ η) : ‖coneMap d a z‖ = ‖z‖ := by
  have hpos := rimFactor_pos (a := a) hz
  rw [coneMap, norm_smul, hnorm _ ((abs_norm_rimFactor_smul_sub_one_le hz).trans hη), norm_smul,
    norm_inv, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 hpos.ne'), one_mul]

/-- Where the radius is kept, it grows, and a direction that the cone kills is tangent to the
circle. -/
theorem inner_fderiv_eq {F : ℂ → EuclideanSpace ℝ (Fin 4)} (hF : DifferentiableAt ℝ F z)
    (hn : ∀ᶠ y in 𝓝 z, ‖F y‖ = ‖y‖) (v : ℂ) : ⟪F z, fderiv ℝ F z v⟫_ℝ = ⟪z, v⟫_ℝ := by
  have h1 : HasFDerivAt (fun y => ‖F y‖ ^ 2) _ z := hF.hasFDerivAt.norm_sq
  have h2 : HasFDerivAt (fun y : ℂ => ‖y‖ ^ 2) _ z := (hasFDerivAt_id (𝕜 := ℝ) z).norm_sq
  have he : (fun y => ‖F y‖ ^ 2) =ᶠ[𝓝 z] fun y => ‖y‖ ^ 2 := hn.mono fun y hy => by simp [hy]
  have h := DFunLike.congr_fun (h1.unique (h2.congr_of_eventuallyEq he)) v
  simp at h ⊢
  linarith

/-- In the collar the cone is immersed where the disc is. -/
theorem injective_fderiv_coneMap (hd : ContDiff ℝ ∞ d) {η : ℝ}
    (hnorm : ∀ z, |‖z‖ - 1| ≤ η → ‖d z‖ = ‖z‖) (hz : z ≠ 0) (hη : |‖z‖ - 1| < η)
    (hdd : Injective (fderiv ℝ d (rimFactor a (‖z‖ ^ 2) • z))) :
    Injective (fderiv ℝ (coneMap d a) z) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hn : ∀ᶠ y in 𝓝 z, ‖coneMap d a y‖ = ‖y‖ := by
    filter_upwards [isOpen_ne.mem_nhds hz, (continuous_norm.sub continuous_const).abs.continuousAt
      |>.eventually_lt continuousAt_const hη] with y hy hy'
      using norm_coneMap hnorm hy (le_of_lt hy')
  have hperp : ⟪z, v⟫_ℝ = 0 := by
    rw [← inner_fderiv_eq ((contDiffAt_coneMap hd hz).differentiableAt (by simp)) hn, hv,
      inner_zero_right]
  have hpos := rimFactor_pos (a := a) hz
  set ν := fun y : ℂ => rimFactor a (‖y‖ ^ 2)
  have hs : HasDerivAt (rimFactor a) _ (‖z‖ ^ 2) :=
    ((contDiffAt_rimFactor (by positivity)).differentiableAt (by simp)).hasDerivAt
  have h2 : HasFDerivAt (fun y : ℂ => ‖y‖ ^ 2) _ z := (hasFDerivAt_id (𝕜 := ℝ) z).norm_sq
  have hν : HasFDerivAt ν _ z := hs.comp_hasFDerivAt (f := fun y : ℂ => ‖y‖ ^ 2) z h2
  have hν0 : fderiv ℝ ν z v = 0 := by
    rw [hν.fderiv]
    simp [hperp]
  have hν' := hν.differentiableAt.hasFDerivAt
  have hi : HasFDerivAt (fun y => (ν y)⁻¹) _ z := (hasDerivAt_inv hpos.ne').comp_hasFDerivAt z hν'
  have hm : HasFDerivAt (fun y => ν y • y) _ z := hν'.smul (hasFDerivAt_id (𝕜 := ℝ) z)
  have h : HasFDerivAt (coneMap d a) _ z :=
    hi.fun_smul (((hd.differentiable (by simp)) (ν z • z)).hasFDerivAt.comp (f := fun y => ν y • y)
      z hm)
  rw [h.fderiv] at hv
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hν0, zero_smul, smul_zero,
    add_zero, map_smul, smul_smul] at hv
  rw [inv_mul_cancel₀ hpos.ne', one_smul] at hv
  exact hdd (hv.trans (map_zero _).symm)

/-- **The cone at the rim.** -/
theorem exists_coneRim (hd : ContDiff ℝ ∞ d) (hdi : InjOn d (closedBall 0 1))
    (hdd : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ d z))
    (hdin : ∀ z, ‖z‖ < 1 → ‖d z‖ < 1) {η : ℝ} (hη : 0 < η) (hη1 : η < 1)
    (hnorm : ∀ z, |‖z‖ - 1| ≤ η → ‖d z‖ = ‖z‖) :
    ∃ (F : ℂ → EuclideanSpace ℝ (Fin 4)) (ε : ℝ), 0 < ε ∧ ε < 1 ∧ ContDiff ℝ ∞ F ∧
      InjOn F (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ F z)) ∧
      (∀ z, ‖z‖ < 1 → ‖F z‖ < 1) ∧
      (∀ z, |‖z‖ - 1| ≤ ε → F z = ‖z‖ • d (‖z‖⁻¹ • z)) ∧ F =ᶠ[𝓝 0] d ∧
      ∀ z, ‖z‖ < 1 → 0 < ⟪F z, fderiv ℝ F z z⟫_ℝ ∨ F =ᶠ[𝓝 z] d := by
  classical
  obtain ⟨w, hw, hwm⟩ := (isCompact_closedBall (0 : ℂ) (1 - η)).exists_isMaxOn
    ⟨0, mem_closedBall_self (by linarith)⟩ hd.continuous.norm.continuousOn
  have hw1 : 0 < 1 - ‖d w‖ :=
    sub_pos.2 (hdin w (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hw) (by linarith)))
  set η₂ := min (η / 2) ((1 - ‖d w‖) / 2) with hη₂def
  have hη₂ : 0 < η₂ := by positivity
  have hη₂η : η₂ < η := (min_le_left _ _).trans_lt (by linarith)
  have hη₂w : ‖d w‖ < 1 - η₂ := by
    linarith [min_le_right (η / 2) ((1 - ‖d w‖) / 2)]
  set a := η₂ ^ 2 with hadef
  have ha : 0 < a := by positivity
  set F := fun z => if |‖z‖ - 1| < η then coneMap d a z else d z with hFdef
  have hne : ∀ z : ℂ, |‖z‖ - 1| ≤ η → z ≠ 0 := fun z hz e => by
    rw [e, norm_zero] at hz
    norm_num at hz
    linarith
  have hout : ∀ z, η₂ ≤ |‖z‖ - 1| → F z = d z := fun z hz => by
    simp only [F]
    split_ifs
    · have h1 : a ≤ (‖z‖ ^ 2 - 1) ^ 2 := by
        rw [hadef, show (‖z‖ ^ 2 - 1) ^ 2 = (|‖z‖ - 1| * (‖z‖ + 1)) ^ 2 by
          rw [mul_pow, sq_abs, ← mul_pow]; ring]
        gcongr
        nlinarith [norm_nonneg z, abs_nonneg (‖z‖ - 1)]
      simp [coneMap, rimFactor_eq_one ha h1]
    · rfl
  have hin : ∀ z, |‖z‖ - 1| < η → F =ᶠ[𝓝 z] coneMap d a := fun z hz => by
    filter_upwards [(continuous_norm.sub continuous_const).abs.continuousAt.eventually_lt
      continuousAt_const hz] with y hy
    exact if_pos hy
  have hev : ∀ z, η₂ < |‖z‖ - 1| → F =ᶠ[𝓝 z] d := fun z hz => by
    filter_upwards [continuousAt_const.eventually_lt
      ((continuous_norm.sub continuous_const).abs.continuousAt (x := z)) hz] with y hy
    exact hout y (le_of_lt hy)
  have hFn : ∀ z, |‖z‖ - 1| ≤ η → ‖F z‖ = ‖z‖ := fun z hz => by
    simp only [F]
    split_ifs
    · exact norm_coneMap hnorm (hne z hz) hz
    · exact hnorm z hz
  have hFs : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun z => by
    rcases lt_or_ge |‖z‖ - 1| η with h | h
    · exact (contDiffAt_coneMap hd (hne z h.le)).congr_of_eventuallyEq (hin z h)
    · exact hd.contDiffAt.congr_of_eventuallyEq (hev z (hη₂η.trans_le h))
  have hT : ∀ z : ℂ, ‖z‖ ≤ 1 → |‖z‖ - 1| ≤ η →
      rimFactor a (‖z‖ ^ 2) • z ∈ closedBall (0 : ℂ) 1 := fun z hz hη' => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (rimFactor_pos (hne z hη')).le]
    obtain ⟨t, ⟨h0, h1⟩, e⟩ := rimFactor_mul_norm (a := a) (hne z hη')
    rw [e]
    nlinarith
  refine ⟨F, min η₂ (η₂ / 5), by positivity, by linarith [min_le_left η₂ (η₂ / 5)], hFs,
    fun z hz y hy e => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, ?_, fun z hz => ?_⟩
  · have hz1 := mem_closedBall_zero_iff.1 hz
    have hy1 := mem_closedBall_zero_iff.1 hy
    have hinner : ∀ z y : ℂ, ‖z‖ ≤ 1 → ‖y‖ ≤ 1 → |‖z‖ - 1| < η₂ → η < |‖y‖ - 1| →
        F z ≠ F y := fun z y hz1 hy1 h1 h2 e => by
      have hn := congrArg norm e
      rw [hFn z (by linarith), hout y (by linarith)] at hn
      have hy' : ‖y‖ ≤ 1 - η := by
        rw [abs_of_nonpos (by linarith)] at h2
        linarith
      have := isMaxOn_iff.1 hwm y (mem_closedBall_zero_iff.2 hy')
      linarith [(abs_lt.1 h1).1]
    rcases lt_or_ge |‖z‖ - 1| η₂ with h1 | h1 <;> rcases lt_or_ge |‖y‖ - 1| η₂ with h2 | h2
    rotate_right
    · rw [hout z h1, hout y h2] at e
      exact hdi hz hy e
    all_goals
      have hz' : |‖z‖ - 1| ≤ η := not_lt.1 fun h => by
        first
          | exact absurd h1 (not_lt.2 (hη₂η.le.trans h.le))
          | exact hinner y z hy1 hz1 h2 h e.symm
      have hy' : |‖y‖ - 1| ≤ η := not_lt.1 fun h => by
        first
          | exact absurd h2 (not_lt.2 (hη₂η.le.trans h.le))
          | exact hinner z y hz1 hy1 h1 h e
      have hr : ‖z‖ = ‖y‖ := by rw [← hFn z hz', e, hFn y hy']
      have hz0 := hne z hz'
      have key : ∀ x : ℂ, |‖x‖ - 1| ≤ η → F x = coneMap d a x := fun x hx => by
        rcases hx.lt_or_eq with h | h
        · exact if_pos h
        · rw [hout x (by linarith)]
          have h1 : a ≤ (‖x‖ ^ 2 - 1) ^ 2 := by
            rw [hadef, show (‖x‖ ^ 2 - 1) ^ 2 = (|‖x‖ - 1| * (‖x‖ + 1)) ^ 2 by
              rw [mul_pow, sq_abs, ← mul_pow]; ring, h]
            gcongr
            nlinarith [norm_nonneg x]
          simp [coneMap, rimFactor_eq_one ha h1]
      rw [key z hz', key y hy', coneMap, coneMap, ← hr] at e
      have e' := smul_right_injective _ (inv_ne_zero (rimFactor_pos hz0).ne') e
      exact smul_right_injective ℂ (rimFactor_pos hz0).ne'
        (hdi (hT z hz1 hz') (by have := hT y hy1 hy'; rwa [← hr] at this) e')
  · rcases lt_or_ge |‖z‖ - 1| η with h | h
    · rw [(hin z h).fderiv_eq]
      exact injective_fderiv_coneMap hd hnorm (hne z h.le) h
        (hdd _ (hT z (mem_closedBall_zero_iff.1 hz) h.le))
    · rw [(hev z (hη₂η.trans_le h)).fderiv_eq]
      exact hdd z hz
  · rcases le_or_gt |‖z‖ - 1| η with h | h
    · rwa [hFn z h]
    · rw [hout z (by linarith)]
      exact hdin z hz
  · have h4 : |‖z‖ - 1| ≤ η₂ / 5 := hz.trans (min_le_right _ _)
    have hzη : |‖z‖ - 1| < η := by linarith
    rw [show F z = coneMap d a z from if_pos hzη, coneMap, rimFactor_eq_inv ha, inv_inv]
    rw [hadef, show (‖z‖ ^ 2 - 1) ^ 2 = (|‖z‖ - 1| * (‖z‖ + 1)) ^ 2 by
      rw [mul_pow, sq_abs, ← mul_pow]; ring]
    calc (|‖z‖ - 1| * (‖z‖ + 1)) ^ 2 ≤ (η₂ / 5 * 3) ^ 2 := by
          gcongr
          linarith [(abs_le.1 h4).2]
      _ ≤ η₂ ^ 2 / 2 := by nlinarith
  · exact hev 0 (by rw [norm_zero]; norm_num; linarith)
  · rcases lt_or_ge |‖z‖ - 1| η with h | h
    · left
      have hn : ∀ᶠ y in 𝓝 z, ‖F y‖ = ‖y‖ := by
        filter_upwards [(continuous_norm.sub continuous_const).abs.continuousAt.eventually_lt
          continuousAt_const h] with y hy using hFn y (le_of_lt hy)
      rw [inner_fderiv_eq (hFs.differentiable (by simp) z) hn, real_inner_self_eq_norm_sq]
      exact pow_pos (norm_pos_iff.2 (hne z h.le)) 2
    · exact Or.inr (hev z (hη₂η.trans_le h))

end Kirby.ExoticTrace
