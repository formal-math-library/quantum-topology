/-
The disc of the model of a cancellation, and dividing by the equation of a disc.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Cancel.Model
import Canon.Other.Proofs.Lemmas.Analysis.ParametricIntegral
import Canon.Other.Proofs.Lemmas.Knot.Alexander.PlaneDiscs
import Canon.Other.Proofs.Lemmas.Knot.Alexander.PlaneLevel

/-!
# The disc of the model

The negative values of the top section of the model left of the saddle form a disc bounded by
zeros. A function which vanishes on a circle, and neither inside nor to second order on it, is a
multiple of the equation of the circle by a smooth function without zeros on the disc.

## Main results

* `HandleCalculus.Gamma4.exists_disc_quotient`
* `HandleCalculus.Gamma4.exists_modelDisc_chart`
-/

noncomputable section

open Set Filter Function Metric Bornology
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

/-! ## Dividing by the equation of a disc -/

/-- Division by the equation of the unit circle. -/
theorem exists_circle_quotient {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ u ∈ sphere (0 : ℂ) 1, f u = 0) (hin : ∀ u ∈ ball (0 : ℂ) 1, f u ≠ 0)
    (hreg : ∀ u ∈ sphere (0 : ℂ) 1, fderiv ℝ f u ≠ 0) :
    ∃ Λ : ℂ → ℝ, ContDiff ℝ ∞ Λ ∧ (∀ u, f u = (‖u‖ ^ 2 - 1) * Λ u) ∧
      ∀ u ∈ closedBall (0 : ℂ) 1, Λ u ≠ 0 := by
  have hS : ContDiff ℝ ∞ fun u : ℂ => ‖u‖ ^ 2 := contDiff_norm_sq ℝ
  let den : ℂ → ℝ := fun u => ‖u‖ ^ 2 + Real.smoothTransition (4 * (1 / 2 - ‖u‖ ^ 2))
  have hden : ∀ u, 0 < den u := fun u => by
    rcases eq_or_ne (‖u‖ ^ 2) 0 with h | h
    · simp only [den, h, zero_add]
      exact Real.smoothTransition.pos_of_pos (by norm_num)
    · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (sq_nonneg _) (Ne.symm h))
        (Real.smoothTransition.nonneg _)
  let k : ℂ → ℝ := fun u => (Real.sqrt (den u))⁻¹
  have hk : ContDiff ℝ ∞ k :=
    ((hS.add (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_const.sub hS)))).sqrt fun u => (hden u).ne').inv
      fun u => (Real.sqrt_pos.2 (hden u)).ne'
  have hkden : ∀ u, ‖u‖ ^ 2 * k u + 1 ≠ 0 := fun u => by
    have : 0 ≤ ‖u‖ ^ 2 * k u := mul_nonneg (sq_nonneg _) (inv_nonneg.2 (Real.sqrt_nonneg _))
    linarith
  let v : ℂ → ℂ := fun u => (k u / (‖u‖ ^ 2 * k u + 1)) • u
  have hv : ContDiff ℝ ∞ v := (hk.div ((hS.mul hk).add contDiff_const) hkden).smul contDiff_id
  have hkr : ∀ u : ℂ, 1 / 2 ≤ ‖u‖ ^ 2 → k u = ‖u‖⁻¹ := fun u hu => by
    simp only [k, den, Real.smoothTransition.zero_of_nonpos
      (by linarith : 4 * (1 / 2 - ‖u‖ ^ 2) ≤ 0), add_zero, Real.sqrt_sq (norm_nonneg u)]
  let Q : ℂ → ℝ := fun u =>
    ∫ τ in (0 : ℝ)..1, fderiv ℝ f (k u • u + τ • (u - k u • u)) (v u)
  have hQ : ContDiff ℝ ∞ Q := contDiff_infty.2 fun n => Canon.contDiff_integral_unitInterval
    (F := fun z : ℂ × ℝ => fderiv ℝ f (k z.1 • z.1 + z.2 • (z.1 - k z.1 • z.1)) (v z.1)) n
    (((hf.fderiv_right (by simp)).comp (((hk.comp contDiff_fst).smul contDiff_fst).add
      (contDiff_snd.smul (contDiff_fst.sub ((hk.comp contDiff_fst).smul contDiff_fst))))).clm_apply
      (hv.comp contDiff_fst))
  have hfQ : ∀ u : ℂ, 1 / 2 ≤ ‖u‖ ^ 2 → f u = (‖u‖ ^ 2 - 1) * Q u := fun u hu => by
    have hn : ‖u‖ ≠ 0 := fun h => by rw [h] at hu; norm_num at hu
    have h1 : f (k u • u) = 0 := h0 _ <| by
      rw [mem_sphere_zero_iff_norm, norm_smul, hkr u hu, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    have e : u - k u • u = (‖u‖ ^ 2 - 1) • v u := by
      have hd := hkden u
      simp only [v, smul_smul]
      rw [hkr u hu] at hd ⊢
      conv_lhs => enter [1]; rw [← one_smul ℝ u]
      rw [← sub_smul]
      congr 1
      field_simp
      ring
    have h2 := Canon.smul_hadamardSlope hf (k u • u) 1 (u - k u • u)
    rw [one_smul, one_smul, add_sub_cancel, h1, sub_zero] at h2
    rw [← h2, Canon.hadamardSlope, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp only [mul_one]
    rw [← smul_eq_mul, ← map_smul, ← e]
  let ψ : ℂ → ℝ := fun u => Real.smoothTransition (4 * (‖u‖ ^ 2 - 1 / 2))
  have hψ : ContDiff ℝ ∞ ψ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (hS.sub contDiff_const))
  let Λ : ℂ → ℝ := fun u => ψ u * Q u + (1 - ψ u) * (f u / (‖u‖ ^ 2 - 1))
  have hfac : ∀ u, f u = (‖u‖ ^ 2 - 1) * Λ u := fun u => by
    simp only [Λ]
    rcases eq_or_ne (‖u‖ ^ 2 - 1) 0 with h | h
    · rw [h, zero_mul, h0 u (mem_sphere_zero_iff_norm.2 <| (sq_eq_sq₀ (norm_nonneg u)
        zero_le_one).1 (by linarith))]
    rcases le_or_gt (‖u‖ ^ 2) (1 / 2) with hu | hu
    · simp only [ψ, Real.smoothTransition.zero_of_nonpos
        (by linarith : 4 * (‖u‖ ^ 2 - 1 / 2) ≤ 0)]
      field_simp
      ring
    · rw [hfQ u hu.le]
      field_simp
      ring
  refine ⟨Λ, contDiff_iff_contDiffAt.2 fun u => ?_, hfac, fun u hu h => ?_⟩
  · rcases lt_or_ge (‖u‖ ^ 2) 1 with hu | hu
    · exact (hψ.mul hQ).contDiffAt.add ((contDiffAt_const.sub hψ.contDiffAt).mul
        (hf.contDiffAt.div (hS.sub contDiff_const).contDiffAt (sub_ne_zero.2 hu.ne)))
    · refine (hψ.mul hQ).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_const.eventually_lt hS.continuous.continuousAt
        (show (3 / 4 : ℝ) < ‖u‖ ^ 2 by linarith)] with y hy
      simp only [Λ, ψ, Real.smoothTransition.one_of_one_le
        (by linarith : (1 : ℝ) ≤ 4 * (‖y‖ ^ 2 - 1 / 2)), sub_self, zero_mul, add_zero]
  · have hz : f u = 0 := by rw [hfac, h, mul_zero]
    rcases (mem_closedBall_zero_iff.1 hu).lt_or_eq with hlt | heq
    · exact hin u (mem_ball_zero_iff.2 hlt) hz
    · refine hreg u (mem_sphere_zero_iff_norm.2 heq) ?_
      have hΛ : DifferentiableAt ℝ Λ u := by
        refine ((hψ.mul hQ).contDiffAt.congr_of_eventuallyEq ?_).differentiableAt (by simp)
        filter_upwards [continuousAt_const.eventually_lt hS.continuous.continuousAt
          (show (3 / 4 : ℝ) < ‖u‖ ^ 2 by rw [heq]; norm_num)] with y hy
        simp only [Λ, ψ, Real.smoothTransition.one_of_one_le
          (by linarith : (1 : ℝ) ≤ 4 * (‖y‖ ^ 2 - 1 / 2)), sub_self, zero_mul, add_zero]
      rw [show f = fun y => (‖y‖ ^ 2 - 1) * Λ y from funext hfac,
        fderiv_fun_mul ((hS.differentiable (by simp) u).sub_const 1) hΛ, h, heq]
      simp

/-- **Division by the equation of a disc.** -/
theorem exists_disc_quotient (ψ : ℂ ≃ₘ[ℝ] ℂ) {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ v ∈ ψ '' sphere 0 1, f v = 0) (hin : ∀ v ∈ ψ '' ball 0 1, f v ≠ 0)
    (hreg : ∀ v ∈ ψ '' sphere 0 1, fderiv ℝ f v ≠ 0) :
    ∃ Λ : ℂ → ℝ, ContDiff ℝ ∞ Λ ∧ (∀ v, f v = (‖ψ.symm v‖ ^ 2 - 1) * Λ v) ∧
      ∀ v ∈ ψ '' closedBall 0 1, Λ v ≠ 0 := by
  obtain ⟨Λ, hΛ, hfac, hne⟩ := exists_circle_quotient (hf.comp ψ.contDiff)
    (fun u hu => h0 _ (mem_image_of_mem ψ hu)) (fun u hu => hin _ (mem_image_of_mem ψ hu))
    fun u hu h => hreg _ (mem_image_of_mem ψ hu) <| by
      have e : f = (f ∘ ψ) ∘ ψ.symm := funext fun v => (congrArg f (ψ.apply_symm_apply v)).symm
      rw [e, fderiv_comp _ (by rw [ψ.symm_apply_apply]; exact
        (hf.comp ψ.contDiff).differentiable (by simp) u)
        (ψ.symm.contDiff.differentiable (by simp) _), ψ.symm_apply_apply, h,
        ContinuousLinearMap.zero_comp]
  refine ⟨fun v => Λ (ψ.symm v), hΛ.comp ψ.symm.contDiff, fun v => ?_, fun v hv => ?_⟩
  · have := hfac (ψ.symm v)
    simpa using this
  · obtain ⟨u, hu, rfl⟩ := hv
    simpa using hne u hu

/-! ## The disc of the model -/

/-- The negative values of the top section left of the saddle, with their boundary. -/
def modelDisc : Set ℂ :=
  {w | modelSection (1 / 100) w ≤ 0 ∧ w.re ≤ 0}

/-- Across the axis the sections grow with the distance from it. -/
theorem modelSection_le_of_sq_im_le {s : ℝ} (hs : |s| ≤ 1 / 100) {a b : ℂ} (hre : a.re = b.re)
    (him : a.im ^ 2 ≤ b.im ^ 2) : modelSection s a ≤ modelSection s b := by
  let G : ℝ → ℝ := fun V => V + s * bumpProfile (b.re ^ 2 + V)
  have hd : ∀ V, HasDerivAt G (1 + s * deriv bumpProfile (b.re ^ 2 + V)) V := fun V => by
    have h := ((contDiff_bumpProfile.differentiable (by simp) _).hasDerivAt.comp V
      ((hasDerivAt_id' V).const_add (b.re ^ 2))).const_mul s
    simpa [G, comp_def] using (hasDerivAt_id' V).fun_add h
  have hmono : Monotone G := monotone_of_deriv_nonneg (fun V => (hd V).differentiableAt)
    fun V => by
      rw [(hd V).deriv]
      linarith [(abs_lt.1 (abs_mul_deriv_bumpProfile_lt hs (b.re ^ 2 + V))).1]
  have := hmono him
  simp only [G, modelSection, saddleBump_eq_bumpProfile, sq_norm_eq_re_im, hre] at this ⊢
  linarith

/-- The sections are at least their values on the axis. -/
theorem modelSection_re_le {s : ℝ} (hs : |s| ≤ 1 / 100) (w : ℂ) :
    modelSection s (w.re : ℂ) ≤ modelSection s w :=
  modelSection_le_of_sq_im_le hs (Complex.ofReal_re _) (by simp [sq_nonneg])

/-- The values on the axis. -/
theorem modelSection_ofReal (s x : ℝ) :
    modelSection s (x : ℂ) = axisProfile x + s * saddleBump (x : ℂ) := by
  simp [modelSection]

/-- Left of `-1` the bump is no longer there. -/
theorem saddleBump_ofReal_of_le {x : ℝ} (h : x ≤ -1) : saddleBump (x : ℂ) = 0 :=
  saddleBump_eq_zero (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [neg_le_abs x])

/-- Left of the nose every section is positive. -/
theorem modelSection_pos_of_lt {s : ℝ} (hs : |s| ≤ 1 / 100) {w : ℂ} (h : w.re < -(5 / 2)) :
    0 < modelSection s w := by
  refine lt_of_lt_of_le ?_ (modelSection_re_le hs w)
  rw [modelSection_ofReal, saddleBump_ofReal_of_le (by linarith), mul_zero, add_zero]
  exact axisProfile_pos h

/-- Between the branches the top section is positive. -/
theorem modelSection_pos_of_strip {w : ℂ} (h1 : -(1 / 10) < w.re) (h2 : w.re < 1 / 10) :
    0 < modelSection (1 / 100) w := by
  obtain ⟨g, -, -, hg, -, hsign⟩ := exists_branch
  obtain ⟨e0, e1⟩ := hsign w (by linarith)
  have h : |w.re| < g w.im := (abs_lt.2 ⟨h1, h2⟩).trans_le (hg _).2.1
  exact lt_of_le_of_ne (not_lt.1 fun h' => lt_asymm h (e1.1 h')) fun h' => h.ne (e0.1 h'.symm)

/-- The disc lies left of `-1/10`. -/
theorem re_le_of_mem_modelDisc {w : ℂ} (h : w ∈ modelDisc) : w.re ≤ -(1 / 10) := by
  by_contra! h'
  linarith [modelSection_pos_of_strip h' (by linarith [h.2]), h.1]

/-- The disc lies right of the nose. -/
theorem le_re_of_mem_modelDisc {w : ℂ} (h : w ∈ modelDisc) : -(5 / 2) ≤ w.re := by
  by_contra! h'
  linarith [modelSection_pos_of_lt (s := 1 / 100) (by norm_num) h', h.1]

/-- The top section is negative on the axis inside the disc. -/
theorem modelSection_axis_neg {x : ℝ} (h1 : -(5 / 2) < x) (h2 : x < -(1 / 10)) :
    modelSection (1 / 100) (x : ℂ) < 0 := by
  rcases le_or_gt x (-1) with h | h
  · rw [modelSection_ofReal, saddleBump_ofReal_of_le h, mul_zero, add_zero]
    exact axisProfile_neg h1 (by linarith)
  · obtain ⟨g, -, hg0, -, -, hsign⟩ := exists_branch
    refine (hsign (x : ℂ) (by simp; linarith)).2.2 ?_
    rw [Complex.ofReal_im, hg0, Complex.ofReal_re, lt_abs]
    right
    linarith

/-- The zeros on the boundary of the disc are regular. -/
theorem fderiv_modelSection_ne_zero_of_mem {w : ℂ} (h : w ∈ modelDisc)
    (h0 : modelSection (1 / 100) w = 0) : fderiv ℝ (modelSection (1 / 100)) w ≠ 0 := fun hd => by
  have hb := abs_lt.1 (abs_mul_deriv_bumpProfile_lt (s := 1 / 100) (by norm_num) (‖w‖ ^ 2))
  have hI := fderiv_modelSection_I (1 / 100) w
  rw [hd, zero_apply] at hI
  have him : w.im = 0 := by
    rcases mul_eq_zero.1 hI.symm with h | h <;> linarith
  have hw : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [him])
  rw [hw] at h0
  rcases (le_re_of_mem_modelDisc h).lt_or_eq with hlt | heq
  · rcases (re_le_of_mem_modelDisc h).lt_or_eq with hlt' | heq'
    · exact (modelSection_axis_neg hlt hlt').ne h0
    · have := eq_zero_of_fderiv_modelSection (by norm_num) (by rw [heq']; norm_num) hd
      rw [this] at heq'
      simp at heq'
  · have h1 := fderiv_modelSection_one (1 / 100) w
    rw [hd, ← heq, deriv_axisProfile_neg_five_halves, zero_apply] at h1
    nlinarith

/-- Near a zero at which the differential is not zero there are values of both signs. -/
theorem exists_near_signs {f : ℂ → ℝ} {x : ℂ} (hx : f x = 0)
    (hd : fderiv ℝ f x ≠ 0) {U : Set ℂ} (hU : U ∈ 𝓝 x) :
    (∃ y ∈ U, f y < 0) ∧ ∃ y ∈ U, 0 < f y := by
  constructor <;> by_contra! h
  · exact hd (IsLocalMin.fderiv_eq_zero (eventually_of_mem hU fun y hy => by rw [hx]; exact h y hy))
  · exact hd (IsLocalMax.fderiv_eq_zero (eventually_of_mem hU fun y hy => by rw [hx]; exact h y hy))

/-- A curve in the plane with continuous coordinates is continuous. -/
theorem continuous_mk {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun t => (⟨a t, b t⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.comp (ha.prodMk hb)

/-- **The disc of the model is a disc.** -/
theorem exists_modelDisc_chart : ∃ R : ℂ ≃ₘ[ℝ] ℂ, R '' closedBall 0 1 = modelDisc ∧
    R '' sphere 0 1 = {w | modelSection (1 / 100) w = 0 ∧ w.re ≤ 0} := by
  set cap : ℂ → ℝ := fun w =>
    Real.smoothTransition (20 * w.re + 2) * (2 * (1 + w.re ^ 2)) with hcap
  set F : ℂ → ℝ := fun w => modelSection (1 / 100) w + cap w with hFdef
  have hcap0 : ∀ w, 0 ≤ cap w := fun w =>
    mul_nonneg (Real.smoothTransition.nonneg _) (by positivity)
  have hcapc : ContDiff ℝ ∞ cap :=
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul Complex.reCLM.contDiff).add contDiff_const)).mul
      (contDiff_const.mul (contDiff_const.add (Complex.reCLM.contDiff.pow 2)))
  have hF : ContDiff ℝ ∞ F := (contDiff_modelSection _).add hcapc
  have hFeq : ∀ w : ℂ, w.re ≤ -(1 / 10) → F w = modelSection (1 / 100) w := fun w hw => by
    simp [hFdef, hcap, Real.smoothTransition.zero_of_nonpos (by linarith : 20 * w.re + 2 ≤ 0)]
  have hright : ∀ w : ℂ, -(1 / 20) ≤ w.re → 2 ≤ F w := fun w hw => by
    have h := (modelSection_re_le (s := 1 / 100) (by norm_num) w)
    rw [modelSection_ofReal, axisProfile_of_ge (by linarith)] at h
    simp only [hFdef, hcap, Real.smoothTransition.one_of_one_le
      (by linarith : (1 : ℝ) ≤ 20 * w.re + 2)]
    nlinarith [(saddleBump_mem_Icc (w.re : ℂ)).1, sq_nonneg w.re]
  have hFpos : ∀ w : ℂ, -(1 / 10) < w.re → 0 < F w := fun w hw => by
    rcases le_or_gt (-(1 / 20)) w.re with h | h
    · linarith [hright w h]
    · exact add_pos_of_pos_of_nonneg (modelSection_pos_of_strip hw (by linarith)) (hcap0 w)
  have hD : {w | F w ≤ 0} = modelDisc := Set.ext fun w => by
    constructor
    · intro (h : F w ≤ 0)
      have hw : w.re ≤ -(1 / 10) := not_lt.1 fun h' => (hFpos w h').not_ge h
      exact ⟨hFeq w hw ▸ h, by linarith⟩
    · intro h
      show F w ≤ 0
      rw [hFeq w (re_le_of_mem_modelDisc h)]
      exact h.1
  set K := {w | F w = 0} with hKdef
  have hK0 : K = {w | modelSection (1 / 100) w = 0 ∧ w.re ≤ 0} := Set.ext fun w => by
    constructor
    · intro (h : F w = 0)
      have hw : w.re ≤ -(1 / 10) := not_lt.1 fun h' => (hFpos w h').ne' h
      exact ⟨hFeq w hw ▸ h, by linarith⟩
    · intro h
      show F w = 0
      rw [hFeq w (re_le_of_mem_modelDisc ⟨h.1.le, h.2⟩)]
      exact h.1
  have hbd : IsBounded {w | F w ≤ 0} := by
    rw [hD]
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := 6)).subset fun w h => ?_
    have h1 := le_re_of_mem_modelDisc h
    have h2 := re_le_of_mem_modelDisc h
    have h3 : w.im ^ 2 + axisProfile w.re + 1 / 100 * saddleBump w ≤ 0 := h.1
    rw [mem_closedBall_zero_iff]
    nlinarith [sq_norm_eq_re_im w, norm_nonneg w, neg_sq_le_axisProfile w.re,
      (saddleBump_mem_Icc w).1]
  have hK : IsCompact K := isCompact_of_isClosed_isBounded
    (isClosed_eq hF.continuous continuous_const) (hbd.subset fun w (h : F w = 0) => h.le)
  have hreg : ∀ w ∈ K, fderiv ℝ F w ≠ 0 := fun w hw => by
    rw [hK0] at hw
    obtain ⟨h0, hre⟩ := hw
    have hm : w ∈ modelDisc := ⟨h0.le, hre⟩
    have hc : cap w = 0 := by
      simp [hcap, Real.smoothTransition.zero_of_nonpos
        (by linarith [re_le_of_mem_modelDisc hm] : 20 * w.re + 2 ≤ 0)]
    have hmin : IsLocalMin cap w := Eventually.of_forall fun y => by rw [hc]; exact hcap0 y
    rw [hFdef, fderiv_fun_add ((contDiff_modelSection _).differentiable (by simp) _)
      (hcapc.differentiable (by simp) _), hmin.fderiv_eq_zero, add_zero]
    exact fderiv_modelSection_ne_zero_of_mem hm h0
  obtain ⟨n, ψ, -, hψK⟩ := Canon.Alexander.exists_circles isOpen_univ hK (subset_univ _)
    hF.contDiffOn (fun w _ => Iff.rfl) hreg
  -- the zero at the nose gives a circle
  have hnose : ((-(5 / 2) : ℝ) : ℂ) ∈ K := by
    show F _ = 0
    rw [hFeq _ (by simp; norm_num), modelSection_ofReal, axisProfile_neg_five_halves,
      saddleBump_ofReal_of_le (by norm_num), mul_zero, add_zero]
  rw [← hψK, mem_iUnion] at hnose
  obtain ⟨i, -⟩ := hnose
  have hsK : ψ i '' sphere 0 1 ⊆ K := hψK ▸ subset_iUnion (fun j => ψ j '' sphere 0 1) i
  -- negative values are connected
  set N := {w | F w < 0}
  have hNmem : ∀ w ∈ N, w.re ∈ Ioo (-(5 / 2)) (-(1 / 10)) := fun w (hw : F w < 0) => by
    have hle : w.re ≤ -(1 / 10) := not_lt.1 fun h => lt_asymm (hFpos w h) hw
    have hneg : modelSection (1 / 100) (w.re : ℂ) < 0 :=
      (modelSection_re_le (by norm_num) w).trans_lt (hFeq w hle ▸ hw)
    refine ⟨not_le.1 fun h => ?_, lt_of_le_of_ne hle fun h => ?_⟩
    · rw [modelSection_ofReal, saddleBump_ofReal_of_le (by linarith), mul_zero, add_zero] at hneg
      rcases h.lt_or_eq with h | h
      · linarith [axisProfile_pos h]
      · rw [h, axisProfile_neg_five_halves] at hneg
        linarith
    · rw [h, modelSection_ofReal, axisProfile_of_ge (by norm_num),
        saddleBump_eq_one (by simp; norm_num)] at hneg
      norm_num at hneg
  have haxis : ∀ x ∈ Ioo (-(5 / 2) : ℝ) (-(1 / 10)), (x : ℂ) ∈ N := fun x hx => by
    show F x < 0
    rw [hFeq _ (by simp; linarith [hx.2])]
    exact modelSection_axis_neg hx.1 hx.2
  have hm1 : ((-1 : ℝ) : ℂ) ∈ N := haxis _ ⟨by norm_num, by norm_num⟩
  have hNconn : IsPreconnected N := isPreconnected_of_forall ((-1 : ℝ) : ℂ) fun w hw => by
    refine ⟨(fun t : ℝ => (⟨w.re, t * w.im⟩ : ℂ)) '' Icc 0 1 ∪
      (fun x : ℝ => (x : ℂ)) '' Ioo (-(5 / 2)) (-(1 / 10)), union_subset ?_ ?_,
      .inr ⟨-1, ⟨by norm_num, by norm_num⟩, rfl⟩,
      .inl ⟨1, right_mem_Icc.2 zero_le_one, by simp⟩, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      have hle := (hNmem w hw).2.le
      show F (⟨w.re, t * w.im⟩ : ℂ) < 0
      rw [hFeq (⟨w.re, t * w.im⟩ : ℂ) hle]
      have hw' : modelSection (1 / 100) w < 0 := hFeq w hle ▸ (show F w < 0 from hw)
      refine (modelSection_le_of_sq_im_le (by norm_num) (a := (⟨w.re, t * w.im⟩ : ℂ)) (b := w)
        rfl ?_).trans_lt hw'
      simp only [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ ht.1 ht.2)
    · rintro _ ⟨x, hx, rfl⟩
      exact haxis x hx
    · refine IsPreconnected.union (w.re : ℂ) ⟨0, left_mem_Icc.2 zero_le_one, ?_⟩
        ⟨w.re, hNmem w hw, rfl⟩ ?_
        (isPreconnected_Ioo.image _ Complex.continuous_ofReal.continuousOn)
      · exact Complex.ext (by simp) (by simp)
      · exact isPreconnected_Icc.image _ (continuous_mk continuous_const
          (continuous_id.mul continuous_const)).continuousOn
  -- positive values are connected and not bounded
  set P := {w | 0 < F w}
  have hhigh : ∀ w : ℂ, 100 ≤ w.im ^ 2 → 0 < F w := fun w hw => by
    rcases lt_or_ge (-(1 / 10)) w.re with h | h
    · exact hFpos w h
    · by_contra! hle
      have hm : w ∈ modelDisc := hD ▸ hle
      have h3 : w.im ^ 2 + axisProfile w.re + 1 / 100 * saddleBump w ≤ 0 := hm.1
      nlinarith [neg_sq_le_axisProfile w.re, le_re_of_mem_modelDisc hm, (saddleBump_mem_Icc w).1]
  have hleft : ∀ t : ℝ, 0 < F ⟨-5, t⟩ := fun t => by
    rw [hFeq _ (by norm_num)]
    exact modelSection_pos_of_lt (by norm_num) (by norm_num)
  have hPconn : IsPreconnected P := isPreconnected_of_forall (⟨-5, 0⟩ : ℂ) fun w hw => by
    set σ : ℝ := if 0 ≤ w.im then 1 else -1 with hσ
    have hσ2 : σ ^ 2 = 1 := by rw [hσ]; split_ifs <;> norm_num
    have hσi : 0 ≤ σ * w.im := by rw [hσ]; split_ifs <;> linarith
    have hσσ : σ * (σ * w.im) = w.im := by rw [← mul_assoc, ← sq, hσ2, one_mul]
    refine ⟨(fun t : ℝ => (⟨w.re, σ * t⟩ : ℂ)) '' Ici (σ * w.im) ∪
      ((fun x : ℝ => (⟨x, σ * (σ * w.im + 10)⟩ : ℂ)) '' univ ∪
        (fun t : ℝ => (⟨-5, t⟩ : ℂ)) '' univ), union_subset ?_ (union_subset ?_ ?_),
      .inr (.inr ⟨0, trivial, rfl⟩),
      .inl ⟨σ * w.im, self_mem_Ici, Complex.ext rfl hσσ⟩, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      show 0 < modelSection _ _ + cap _
      have he : cap (⟨w.re, σ * t⟩ : ℂ) = cap w := rfl
      rw [he]
      refine lt_of_lt_of_le (show 0 < modelSection (1 / 100) w + cap w from hw)
        (add_le_add_left ?_ _)
      refine modelSection_le_of_sq_im_le (by norm_num) rfl ?_
      show w.im ^ 2 ≤ (σ * t) ^ 2
      rw [mul_pow, hσ2, one_mul, show w.im ^ 2 = (σ * w.im) ^ 2 by rw [mul_pow, hσ2, one_mul]]
      exact pow_le_pow_left₀ hσi ht 2
    · rintro _ ⟨x, -, rfl⟩
      refine hhigh _ ?_
      simp only [mul_pow, hσ2, one_mul]
      nlinarith
    · rintro _ ⟨t, -, rfl⟩
      exact hleft t
    · refine IsPreconnected.union (⟨w.re, σ * (σ * w.im + 10)⟩ : ℂ)
        ⟨σ * w.im + 10, mem_Ici.2 (by linarith), rfl⟩ (.inl ⟨w.re, trivial, rfl⟩)
        (isPreconnected_Ici.image _ (continuous_mk continuous_const
          (continuous_const.mul continuous_id)).continuousOn) ?_
      exact IsPreconnected.union (⟨-5, σ * (σ * w.im + 10)⟩ : ℂ) ⟨-5, trivial, rfl⟩
        ⟨_, trivial, rfl⟩
        (isPreconnected_univ.image _ (continuous_mk continuous_id continuous_const).continuousOn)
        (isPreconnected_univ.image _ (continuous_mk continuous_const continuous_id).continuousOn)
  have hPb : ¬ IsBounded P := fun hb => by
    have hu : univ ⊆ {w | F w ≤ 0} ∪ P := fun w _ => le_or_gt (F w) 0
    exact NormedSpace.unbounded_univ ℝ ℂ ((hbd.union hb).subset hu)
  have hPout : P ⊆ ψ i '' (closedBall 0 1)ᶜ :=
    (Canon.Alexander.subset_disc_or_compl (ψ i) hPconn (disjoint_left.2 fun w hw hw' =>
      (show 0 < F w from hw).ne' (hsK hw'))).resolve_left fun h =>
      hPb (((isCompact_closedBall (0 : ℂ) 1).image (ψ i).continuous).isBounded.subset
        (h.trans (image_mono ball_subset_closedBall)))
  have hopen : IsOpen (ψ i '' ball 0 1) := (ψ i).toHomeomorph.isOpenMap _ isOpen_ball
  have hball : ψ i '' ball 0 1 ⊆ N := fun w hw => by
    have hle : ∀ y ∈ ψ i '' ball 0 1, F y ≤ 0 := fun y hy => not_lt.1 fun h =>
      disjoint_left.1 ((disjoint_image_iff (ψ i).injective).2
        (disjoint_compl_right.mono_left ball_subset_closedBall)) hy (hPout h)
    refine lt_of_le_of_ne (hle w hw) fun h => ?_
    obtain ⟨y, hy, hy'⟩ := (exists_near_signs h (hreg w h)
      (hopen.mem_nhds hw)).2
    linarith [hle y hy]
  have hN : ψ i '' ball 0 1 = N := hball.antisymm <|
    (Canon.Alexander.subset_disc_or_compl (ψ i) hNconn (disjoint_left.2 fun w hw hw' =>
      (show F w < 0 from hw).ne (hsK hw'))).resolve_right fun h =>
      disjoint_left.1 ((disjoint_image_iff (ψ i).injective).2
        (disjoint_compl_right.mono_left ball_subset_closedBall))
        (mem_image_of_mem _ (mem_ball_self one_pos))
        (h (hball (mem_image_of_mem _ (mem_ball_self one_pos))))
  have hclosed : ψ i '' closedBall 0 1 = {w | F w ≤ 0} := by
    refine subset_antisymm ?_ fun w (hw : F w ≤ 0) => ?_
    · rintro _ ⟨u, hu, rfl⟩
      rcases (mem_closedBall_zero_iff.1 hu).lt_or_eq with h | h
      · exact (show F _ < 0 from hball ⟨u, mem_ball_zero_iff.2 h, rfl⟩).le
      · exact (show F _ = 0 from hsK ⟨u, mem_sphere_zero_iff_norm.2 h, rfl⟩).le
    · rcases hw.lt_or_eq with h | h
      · exact image_mono ball_subset_closedBall (hN ▸ (show w ∈ N from h))
      · rw [← ((isCompact_closedBall (0 : ℂ) 1).image (ψ i).continuous).isClosed.closure_eq,
          mem_closure_iff_nhds]
        intro U hU
        obtain ⟨y, hy, hy'⟩ := (exists_near_signs h (hreg w h) hU).1
        exact ⟨y, hy, image_mono ball_subset_closedBall (hN ▸ (show y ∈ N from hy'))⟩
  refine ⟨ψ i, hclosed.trans hD, ?_⟩
  rw [← closedBall_sdiff_ball, image_sdiff (f := (ψ i : ℂ → ℂ)) (ψ i).injective, hclosed, hN, ← hK0]
  ext w
  simp only [N, K, Set.mem_sdiff, mem_ofPred_eq, not_lt]
  exact ⟨fun h => h.1.antisymm h.2, fun h => ⟨h.le, h.ge⟩⟩

end HandleCalculus.Gamma4

end
