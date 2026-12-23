/-
Discs in the planes over the lines of the Reeb flow.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Ends
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.PhragmenLindelof

/-!
# Discs in a plane over a line of the flow

A disc that is tangent to the planes over the lines of the Reeb flow lies in one of these planes.
If no three points of the link are on the line, then its boundary is over the two ends of one chord,
all its punctures are at this chord, and it is the cylinder over the chord: in the coordinate of the
strip it is a holomorphic function that differs from the identity by a bounded function, real on the
edges.

## Main definitions

* `KnotContact.LinkDisc.position`: the place of a point of the disc along the line.

## Main results

* `KnotContact.exists_line`: a holomorphic map tangent to the planes lies in one of them.
* `KnotContact.exists_eq_ofReal`: bounded holomorphic functions of the strip that are real on its
  edges are constant.
* `KnotContact.LinkDisc.eq_cylinder_of_mem_reebPlane`: a disc in a plane is a cylinder.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

/-! ### Maps tangent to the planes -/

/-- A cylindrical structure on the plane over a line of the flow. -/
theorem IsCylindrical.apply_reebPlane (hJ : IsCylindrical J) {x : Phase} (hx : x.2 ≠ 0) (a b : ℝ) :
    J x (a • x.2, b • x.2) = ((b * ‖x.2‖⁻¹) • x.2, -(a * ‖x.2‖) • x.2) := by
  have h1 : J x (0, x.2) = (‖x.2‖⁻¹ • x.2, 0) := hJ.apply_radial x hx
  have h2 : J x (x.2, 0) = -(‖x.2‖ • ((0, x.2) : Phase)) := by
    have h3 := hJ.apply_apply x hx (0, x.2)
    have h4 : ((‖x.2‖⁻¹ • x.2, 0) : Phase) = ‖x.2‖⁻¹ • (x.2, 0) := by simp
    rw [h1, h4, map_smul] at h3
    rw [← smul_neg, ← h3, smul_inv_smul₀ (norm_ne_zero_iff.2 hx)]
  have h3 : ((a • x.2, b • x.2) : Phase) = a • (x.2, 0) + b • (0, x.2) := by simp
  rw [h3, map_add, map_smul, map_smul, h1, h2]
  simp [mul_smul]

/-- A holomorphic map with one derivative in the plane has both derivatives there. -/
theorem exists_fderiv_of_mem_reebPlane (hJ : IsCylindrical J) {u : ℂ → Phase} {z : ℂ}
    (hne : (u z).2 ≠ 0) (hol : fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z Complex.I) = 0)
    (h : fderiv ℝ u z Complex.I ∈ reebPlane (u z)) :
    ∃ a b : ℝ, fderiv ℝ u z Complex.I = (a • (u z).2, b • (u z).2) ∧
      fderiv ℝ u z 1 = (-(b * ‖(u z).2‖⁻¹) • (u z).2, (a * ‖(u z).2‖) • (u z).2) := by
  obtain ⟨a, b, hab⟩ := mem_reebPlane.1 h
  refine ⟨a, b, hab, ?_⟩
  rw [eq_neg_of_add_eq_zero_left hol, hab, hJ.apply_reebPlane hne]
  simp

/-- The derivative of the logarithm of the norm where the vector grows along itself. -/
theorem hasFDerivAt_log_norm {v : ℂ → Space} {z : ℂ} (hv : DifferentiableAt ℝ v z) (h0 : v z ≠ 0) :
    ∃ l : ℂ →L[ℝ] ℝ, HasFDerivAt (fun y => Real.log ‖v y‖) l z ∧
      ∀ (ζ : ℂ) (b : ℝ), fderiv ℝ v z ζ = b • v z → l ζ = b := by
  have h1 : DifferentiableAt ℝ (fun x : Space => ‖x‖) (v z) :=
    (contDiffAt_norm ℝ h0).differentiableAt one_ne_zero
  refine ⟨_, (h1.hasFDerivAt.comp z hv.hasFDerivAt).log (norm_ne_zero_iff.2 h0), fun ζ b h => ?_⟩
  rw [smul_apply, ContinuousLinearMap.comp_apply, h, map_smul, h1.fderiv_norm_self, smul_eq_mul,
    smul_eq_mul, mul_left_comm]
  exact (congrArg (b * ·) (inv_mul_cancel₀ (norm_ne_zero_iff.2 h0))).trans (mul_one b)

/-- A holomorphic map tangent to the planes over the lines of the flow lies in one of them. -/
theorem exists_line (hJ : IsCylindrical J) {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    {u : ℂ → Phase} (hu : HolomorphicCurve.IsHolomorphicOn J u Ω) (hne : ∀ z ∈ Ω, (u z).2 ≠ 0)
    (h0 : ∀ z ∈ Ω, fderiv ℝ u z Complex.I ∈ reebPlane (u z)) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) :
    ∃ e q : Space, ‖e‖ = 1 ∧
      ∀ z ∈ Ω, (u z).2 = ‖(u z).2‖ • e ∧ (u z).1 - ⟪(u z).1, e⟫ • e = q := by
  have hd (z : ℂ) (hz : z ∈ Ω) : HasFDerivAt u (fderiv ℝ u z) z :=
    ((hu.1.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hall (z : ℂ) (hz : z ∈ Ω) (ζ : ℂ) :
      ∃ a b : ℝ, fderiv ℝ u z ζ = (a • (u z).2, b • (u z).2) := by
    obtain ⟨a, b, hI, h1⟩ := exists_fderiv_of_mem_reebPlane hJ (hne z hz) (hu.2 z hz) (h0 z hz)
    have : ζ = ζ.re • (1 : ℂ) + ζ.im • Complex.I := by simp [Complex.re_add_im]
    refine ⟨ζ.re * -(b * ‖(u z).2‖⁻¹) + ζ.im * a, ζ.re * (a * ‖(u z).2‖) + ζ.im * b, ?_⟩
    conv_lhs => rw [this, map_add, map_smul, map_smul, hI, h1]
    simp [add_smul, mul_smul]
  have hE : ∀ z ∈ Ω, HasFDerivAt (fun y => Real.exp (-Real.log ‖(u y).2‖) • (u y).2)
      (0 : ℂ →L[ℝ] Space) z := fun z hz => by
    obtain ⟨l, hl, hl'⟩ := hasFDerivAt_log_norm (hd z hz).snd.differentiableAt (hne z hz)
    refine (hl.neg.exp.smul (hd z hz).snd).congr_fderiv ?_
    ext1 ζ
    obtain ⟨a, b, h⟩ := hall z hz ζ
    have hb : l ζ = b := hl' ζ b (by rw [(hd z hz).snd.fderiv]; exact congrArg Prod.snd h)
    simp [h, hb, smul_smul]
  have hexp (z : ℂ) (hz : z ∈ Ω) : Real.exp (-Real.log ‖(u z).2‖) = ‖(u z).2‖⁻¹ := by
    rw [Real.exp_neg, Real.exp_log (norm_pos_iff.2 (hne z hz))]
  have hdir (z : ℂ) (hz : z ∈ Ω) : (u z).2 = ‖(u z).2‖ • (‖(u z₀).2‖⁻¹ • (u z₀).2) := by
    have := hΩ.is_const_of_fderiv_eq_zero hΩc
      (fun y hy => (hE y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hE y hy).fderiv) hz hz₀
    simp only [hexp z hz, hexp z₀ hz₀] at this
    rw [← this, smul_inv_smul₀ (norm_ne_zero_iff.2 (hne z hz))]
  set e : Space := ‖(u z₀).2‖⁻¹ • (u z₀).2 with he
  have he1 : ‖e‖ = 1 := by
    rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne z₀ hz₀))]
  have hQ : ∀ z ∈ Ω, HasFDerivAt (fun y => (u y).1 - ⟪(u y).1, e⟫ • e) (0 : ℂ →L[ℝ] Space) z :=
    fun z hz => by
      refine ((hd z hz).fst.sub
        (((hd z hz).fst.inner ℝ (hasFDerivAt_const e z)).smul_const e)).congr_fderiv ?_
      ext1 ζ
      obtain ⟨a, b, h⟩ := hall z hz ζ
      have hp : ⟪(u z).2, e⟫ • e = (u z).2 := by
        have : ⟪(u z).2, e⟫ = ‖(u z).2‖ := by
          conv_lhs => rw [hdir z hz]
          rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he1, one_pow, mul_one]
        rw [this]
        exact (hdir z hz).symm
      simp [h, real_inner_smul_left, mul_smul, hp]
  exact ⟨e, _, he1, fun z hz => ⟨hdir z hz, hΩ.is_const_of_fderiv_eq_zero hΩc
    (fun y hy => (hQ y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hQ y hy).fderiv) hz hz₀⟩⟩

/-- The strip coordinate of a holomorphic map to a plane over a line of the flow is holomorphic. -/
theorem differentiableAt_cylinderCoordinate (hJ : IsCylindrical J) {u : ℂ → Phase} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) (hne : (u z).2 ≠ 0)
    (hol : fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z Complex.I) = 0)
    (h : fderiv ℝ u z Complex.I ∈ reebPlane (u z)) {x : Phase} (hx : ‖x.2‖ = 1)
    (hp : (u z).2 = ‖(u z).2‖ • x.2) (T : ℝ) :
    DifferentiableAt ℂ (fun y => cylinderCoordinate x T (u y)) z := by
  obtain ⟨a, b, hI, h1⟩ := exists_fderiv_of_mem_reebPlane hJ hne hol h
  have hd2 := hu.hasFDerivAt.snd
  obtain ⟨l, hl, hl'⟩ := hasFDerivAt_log_norm hd2.differentiableAt hne
  have hi : ⟪(u z).2, x.2⟫ = ‖(u z).2‖ := by
    conv_lhs => rw [hp]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hx, one_pow, mul_one]
  have hm := (hu.hasFDerivAt.fst.sub_const x.1).inner ℝ (hasFDerivAt_const x.2 z)
  have hF := ((Complex.ofRealCLM.hasFDerivAt.comp z hl).add
    ((Complex.ofRealCLM.hasFDerivAt.comp z hm).mul_const Complex.I)).const_mul
      (((Real.pi / T : ℝ)) : ℂ)
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨hF.differentiableAt, ?_⟩
  have hlI : l Complex.I = b := hl' _ _ (by rw [hd2.fderiv]; exact congrArg Prod.snd hI)
  have hl1 : l 1 = a * ‖(u z).2‖ := hl' _ _ (by rw [hd2.fderiv]; exact congrArg Prod.snd h1)
  have e : fderiv ℝ (fun y => cylinderCoordinate x T (u y)) z = _ := hF.fderiv
  have h2 : ‖(u z).2‖⁻¹ * ‖(u z).2‖ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)
  rw [e]
  simp [hlI, hl1, hI, h1, real_inner_smul_left, hi, mul_assoc, h2]
  linear_combination (Real.pi / T * b : ℂ) * Complex.I_sq

/-! ### The ends -/

/-- On the line of the flow through the two ends of a chord there are no other points. -/
theorem HasSimpleLines.eq_zero_or_eq {A : Set Phase} (hA : HasSimpleLines A) {x : Phase} {T s : ℝ}
    (hT : 0 < T) (hx : x ∈ A) (hT' : reebFlow T x ∈ A) (hs : reebFlow s x ∈ A) :
    s = 0 ∨ s = T := by
  rcases lt_trichotomy s 0 with h | h | h
  · have hflow (t : ℝ) : reebFlow (t - s) (reebFlow s x) = reebFlow t x := by
      simp [reebFlow, add_assoc, ← add_smul]
    have h0 : reebFlow 0 x = x := by simp [reebFlow]
    have := hA _ hs (0 - s) (T - s) (by linarith) (by linarith) (by rwa [hflow, h0])
      (by rwa [hflow])
    linarith
  · exact Or.inl h
  · exact Or.inr (hA x hx s T h hT hs hT')

/-- Near its end a map is close to the cylinder. -/
theorem IsAsymptoticToCylinder.exists_forall_le {u U : ℂ → Phase} {x σ : ℝ}
    (h : IsAsymptoticToCylinder u x σ U) :
    ∃ a : ℝ, 0 < a ∧ ∀ ε > 0, ∃ R : ℝ, ∀ w ∈ endStrip, R ≤ σ * w.re →
      ‖(u (x + Complex.exp w)).1 - (U w).1‖ ≤ ε ∧
        ‖‖(U w).2‖⁻¹ • ((u (x + Complex.exp w)).2 - a • (U w).2)‖ ≤ ε := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨δ, hδ, C, R, hR⟩ := h 0
  refine ⟨a, ha, fun ε hε => ?_⟩
  have ht : Tendsto (fun r : ℝ => C * Real.exp (-δ * r)) atTop (𝓝 (C * 0)) :=
    (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul C
  rw [mul_zero] at ht
  obtain ⟨R', hR'⟩ := eventually_atTop.1 (ht.eventually_le_const hε)
  refine ⟨max R R', fun w hw hr => ?_⟩
  have h1 := (hR w hw ((le_max_left _ _).trans hr)).trans (hR' _ ((le_max_right _ _).trans hr))
  rw [norm_iteratedFDerivWithin_zero] at h1
  exact ⟨(norm_fst_le _).trans h1, (norm_snd_le _).trans h1⟩

/-- The chord at an end of a map to the plane over a line of the flow lies on this line. -/
theorem line_of_isAsymptotic {u : ℂ → Phase} {x σ : ℝ} (hσ : σ ≠ 0) {c : LinkChord K p} {b : Bool}
    (h : IsAsymptoticToCylinder u x σ (c.cylinder b)) {e q : Space} (he : ‖e‖ = 1) {R₀ : ℝ}
    (hu : ∀ w ∈ endStrip, R₀ ≤ σ * w.re →
      (u (x + Complex.exp w)).2 = ‖(u (x + Complex.exp w)).2‖ • e ∧
        (u (x + Complex.exp w)).1 - ⟪(u (x + Complex.exp w)).1, e⟫ • e = q) :
    c.start.2 = e ∧ c.start.1 - ⟪c.start.1, e⟫ • e = q ∧
      ∀ ε > 0, ∃ R, ∀ w ∈ endStrip, R ≤ σ * w.re →
        |⟪(u (x + Complex.exp w)).1, e⟫ - (⟪c.start.1, e⟫ +
          (bif b then Real.pi - w.im else w.im) / Real.pi * c.length)| ≤ ε := by
  have hc := c.norm_start
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  obtain ⟨a, ha, h⟩ := h.exists_forall_le
  have h1 (w : ℂ) : (c.cylinder b w).1 = c.start.1 +
      ((bif b then Real.pi - w.im else w.im) / Real.pi * c.length) • c.start.2 := by
    cases b <;> simp [LinkChord.cylinder, flowCylinder]
  have h2 (w : ℂ) : ∃ r : ℝ, 0 < r ∧ (c.cylinder b w).2 = r • c.start.2 :=
    ⟨Real.exp (c.length / Real.pi * (bif b then Real.pi * Complex.I - w else w).re),
      Real.exp_pos _, rfl⟩
  have hex (R : ℝ) : ∃ w ∈ endStrip, R ≤ σ * w.re :=
    ⟨(R / σ : ℝ), by simp [endStrip, Real.pi_pos.le], by
      rw [Complex.ofReal_re, mul_div_cancel₀ _ hσ]⟩
  have hdir : c.start.2 = e := by
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨R, hR⟩ := h (a * ε / 2) (by positivity)
    obtain ⟨w, hw, hr⟩ := hex (max R R₀)
    have h3 := (hR w hw ((le_max_left _ _).trans hr)).2
    have h4 := (hu w hw ((le_max_right _ _).trans hr)).1
    obtain ⟨r, hr0, h5⟩ := h2 w
    set k := r⁻¹ * ‖(u (x + Complex.exp w)).2‖
    have h6 : ‖k • e - a • c.start.2‖ ≤ a * ε / 2 := by
      refine le_of_eq_of_le (congrArg _ ?_) h3
      rw [h5, norm_smul, hc, mul_one, Real.norm_of_nonneg hr0.le, smul_sub, smul_comm r⁻¹ a,
        inv_smul_smul₀ hr0.ne', mul_smul, ← h4]
    have h7 : |k - a| ≤ a * ε / 2 := by
      have := abs_norm_sub_norm_le (k • e) (a • c.start.2)
      rw [norm_smul, norm_smul, he, hc, mul_one, mul_one, Real.norm_of_nonneg ha.le,
        Real.norm_of_nonneg (by positivity)] at this
      exact this.trans h6
    have h8 : ‖a • (c.start.2 - e)‖ ≤ a * ε := by
      have : a • (c.start.2 - e) = (k - a) • e - (k • e - a • c.start.2) := by
        rw [smul_sub, sub_smul]
        abel
      rw [this]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, he, mul_one, Real.norm_eq_abs]
      linarith
    rw [norm_smul, Real.norm_of_nonneg ha.le] at h8
    exact (dist_eq_norm _ _).trans_le (le_of_mul_le_mul_left h8 ha)
  refine ⟨hdir, eq_of_forall_dist_le fun ε hε => ?_, fun ε hε => ?_⟩
  · obtain ⟨R, hR⟩ := h (ε / 2) (by positivity)
    obtain ⟨w, hw, hr⟩ := hex (max R R₀)
    have h3 := (hR w hw ((le_max_left _ _).trans hr)).1
    have h4 := (hu w hw ((le_max_right _ _).trans hr)).2
    set y := (u (x + Complex.exp w)).1 - (c.cylinder b w).1 with hy
    have h5 : c.start.1 - ⟪c.start.1, e⟫ • e - q = ⟪y, e⟫ • e - y := by
      rw [← h4, hy, h1, hdir]
      simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hee, sub_smul, add_smul,
        mul_one]
      abel
    rw [dist_eq_norm, h5]
    refine (norm_sub_le _ _).trans ?_
    have := norm_inner_le_norm (𝕜 := ℝ) y e
    rw [he, mul_one] at this
    rw [norm_smul, he, mul_one]
    linarith
  · obtain ⟨R, hR⟩ := h ε hε
    refine ⟨R, fun w hw hr => ?_⟩
    have h3 := abs_real_inner_le_norm ((u (x + Complex.exp w)).1 - (c.cylinder b w).1) e
    rw [he, mul_one] at h3
    replace h3 := h3.trans (hR w hw hr).1
    rwa [inner_sub_left, h1, hdir, inner_add_left, real_inner_smul_left, hee, mul_one] at h3

/-- The strip goes to the upper half plane. -/
theorem exp_im_nonneg {w : ℂ} (hw : w ∈ endStrip) : 0 ≤ (Complex.exp w).im := by
  rw [Complex.exp_im]
  exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hw.1 hw.2)

theorem log_mem_endStrip {z : ℂ} (hz : 0 ≤ z.im) : Complex.log z ∈ endStrip :=
  ⟨by rwa [Complex.log_im, Complex.arg_nonneg_iff], Complex.log_im_le_pi z⟩

/-- Near an end the strip goes to the punctured half plane. -/
theorem exists_mem_puncturedHalf {n : ℕ} (x : Fin n → ℝ) (x₀ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ R : ℝ, ∀ w ∈ endStrip, R ≤ σ * w.re → (x₀ + Complex.exp w : ℂ) ∈ puncturedHalf x := by
  have hinj : Function.Injective fun r : ℝ => Real.exp (r / σ) := fun a b h =>
    (div_left_inj' hσ).1 (Real.exp_injective h)
  have h : ∀ᶠ r : ℝ in atTop, ∀ i, Real.exp (r / σ) ≠ |x i - x₀| := eventually_all.2 fun i =>
    (hinj.tendsto_cofinite.eventually (eventually_cofinite_ne _)).filter_mono atTop_le_cofinite
  obtain ⟨R, hR⟩ := eventually_atTop.1 h
  refine ⟨R, fun w hw hr => ⟨by simpa using exp_im_nonneg hw, fun i hi => hR _ hr i ?_⟩⟩
  rw [mul_div_cancel_left₀ _ hσ, ← Complex.norm_exp, eq_sub_of_add_eq' hi, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]

theorem closure_strip : closure (Complex.im ⁻¹' Ioo 0 Real.pi) = endStrip := by
  rw [Complex.closure_preimage_im, closure_Ioo Real.pi_ne_zero.symm]
  rfl

/-- A function that is holomorphic in the strip, real on its edges and of bounded imaginary part
near its ends is a real constant. -/
theorem exists_eq_ofReal {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F (Complex.im ⁻¹' Ioo 0 Real.pi))
    (h0 : ∀ w, w.im = 0 → (F w).im = 0) (h1 : ∀ w, w.im = Real.pi → (F w).im = 0) {C R : ℝ}
    (hC : ∀ w ∈ endStrip, R ≤ |w.re| → |(F w).im| ≤ C) : ∃ c : ℝ, ∀ w ∈ endStrip, F w = c := by
  have key (ε : ℝ) (hε : |ε| = 1) (w : ℂ) (hw : w ∈ endStrip) : ε * (F w).im ≤ 0 := by
    have hn (w : ℂ) : ‖Complex.exp (-(ε * Complex.I) * F w)‖ = Real.exp (ε * (F w).im) := by
      rw [Complex.norm_exp]
      simp
    have := PhragmenLindelof.horizontal_strip (a := 0) (b := Real.pi) (C := 1) (z := w)
      (f := fun w => Complex.exp (-(ε * Complex.I) * F w)) ?_
      ⟨0, div_pos Real.pi_pos (by rw [sub_zero]; exact Real.pi_pos), 0, ?_⟩
      (fun w hw => by rw [hn, h0 w hw, mul_zero, Real.exp_zero])
      (fun w hw => by rw [hn, h1 w hw, mul_zero, Real.exp_zero]) hw.1 hw.2
    · rwa [hn, Real.exp_le_one_iff] at this
    · exact ⟨(hF.1.const_mul _).cexp, (continuousOn_const.mul hF.2).cexp⟩
    · refine Asymptotics.IsBigO.of_bound (Real.exp C) ?_
      rw [eventually_inf_principal]
      refine ((eventually_ge_atTop R).comap _).mono fun w hr hw => ?_
      rw [hn, zero_mul, Real.exp_zero, norm_one, mul_one, Real.exp_le_exp]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, hε, one_mul]
      exact hC w ⟨hw.1.le, hw.2.le⟩ hr
  have him (w : ℂ) (hw : w ∈ endStrip) : (F w).im = 0 :=
    le_antisymm (by simpa using key 1 (by simp) w hw) (by simpa using key (-1) (by simp) w hw)
  have ho : IsOpen (Complex.im ⁻¹' Ioo 0 Real.pi) := isOpen_Ioo.preimage Complex.continuous_im
  obtain ⟨c, hc⟩ := (hF.1.analyticOnNhd ho).eq_const_add_im_mul_I_of_re_eq_const (c₀ := 0)
    (fun w hw => him w ⟨hw.1.le, hw.2.le⟩) ho ⟨⟨(Real.pi / 2 : ℝ) * Complex.I, by
      simp [Real.pi_pos]⟩,
        ((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt Real.pi)).isPreconnected⟩
  refine ⟨c, fun w hw => ?_⟩
  rw [← closure_strip] at hw
  refine (EqOn.of_subset_closure (s := Complex.im ⁻¹' Ioo 0 Real.pi) (f := F)
    (g := fun _ => (c : ℂ)) (fun w hw => ?_) hF.2 continuousOn_const subset_closure subset_rfl) hw
  simpa using hc w hw

/-- Two points on a line with the direction `e`. -/
theorem add_inner_smul_eq {e v v' : Space} (h : v - ⟪v, e⟫ • e = v' - ⟪v', e⟫ • e) :
    v' + ⟪v - v', e⟫ • e = v := by
  rw [inner_sub_left, sub_smul, add_sub_left_comm, ← h, add_sub_cancel]

/-! ### Discs -/

namespace LinkDisc

/-- The place of a point of the disc along the line of the chord at infinity. -/
def position (D : LinkDisc K p J) (z : ℂ) : ℝ :=
  ⟪(D.toFun z).1 - D.top.start.1, D.top.start.2⟫

variable {D : LinkDisc K p J} (hl : HasSimpleLines (unitConormal K ∪ unitFibre p))
  (h0 : ∀ z ∈ puncturedHalf D.puncture,
    fderivWithin ℝ D.toFun upperHalf z Complex.I ∈ reebPlane (D.toFun z))

theorem fderivWithin_upperHalf (u : ℂ → Phase) {z : ℂ} (hz : 0 < z.im) :
    fderivWithin ℝ u upperHalf z = fderiv ℝ u z :=
  fderivWithin_of_mem_nhds (mem_of_superset
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)
      fun z (h : 0 < z.im) => h.le)

theorem mem_puncturedHalf_of_pos {n : ℕ} (x : Fin n → ℝ) {z : ℂ} (hz : 0 < z.im) :
    z ∈ puncturedHalf x :=
  ⟨hz.le, fun i hi => by simp [hi] at hz⟩

include h0

/-- A disc tangent to the planes lies in the plane over the line of its chord at infinity. -/
theorem line_of_mem_reebPlane {z : ℂ} (hz : z ∈ puncturedHalf D.puncture) :
    (D.toFun z).2 = ‖(D.toFun z).2‖ • D.top.start.2 ∧
      (D.toFun z).1 - ⟪(D.toFun z).1, D.top.start.2⟫ • D.top.start.2 =
        D.top.start.1 - ⟪D.top.start.1, D.top.start.2⟫ • D.top.start.2 := by
  have hΩ : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hsub : {z : ℂ | 0 < z.im} ⊆ puncturedHalf D.puncture := fun z hz =>
    mem_puncturedHalf_of_pos _ hz
  obtain ⟨e, q, he, hl⟩ := exists_line D.cylindrical hΩ (convex_halfSpace_im_gt 0).isPreconnected
    (u := D.toFun) ⟨D.contDiffOn.mono hsub, fun z hz => by
      rw [← fderivWithin_upperHalf _ hz]
      exact D.holomorphic z (hsub hz)⟩ (fun z hz => D.fibre_ne_zero z (hsub hz))
    (fun z hz => by
      rw [← fderivWithin_upperHalf _ hz]
      exact h0 z (hsub hz)) (z₀ := Complex.I) (by simp)
  have hc : ContinuousOn D.toFun (puncturedHalf D.puncture) := D.contDiffOn.continuousOn
  have hcl : puncturedHalf D.puncture ⊆ closure {z : ℂ | 0 < z.im} := fun z hz => by
    rw [Complex.closure_setOfPred_lt_im]
    exact hz.1
  have h1 : EqOn (fun z => (D.toFun z).2) (fun z => ‖(D.toFun z).2‖ • e)
      (puncturedHalf D.puncture) :=
    EqOn.of_subset_closure (fun z hz => (hl z hz).1) hc.snd (hc.snd.norm.smul continuousOn_const)
      hsub hcl
  have h2 : EqOn (fun z => (D.toFun z).1 - ⟪(D.toFun z).1, e⟫ • e) (fun _ => q)
      (puncturedHalf D.puncture) :=
    EqOn.of_subset_closure (fun z hz => (hl z hz).2)
      (hc.fst.sub (ContinuousOn.smul (f := fun z => ⟪(D.toFun z).1, e⟫)
        (hc.fst.inner continuousOn_const) continuousOn_const)) continuousOn_const hsub hcl
  obtain ⟨R, hR⟩ := exists_mem_puncturedHalf D.puncture 0 one_ne_zero
  obtain ⟨rfl, h3, -⟩ := line_of_isAsymptotic one_ne_zero D.asymptotic_top he
    fun w hw hr => ⟨h1 (hR w hw hr), h2 (hR w hw hr)⟩
  exact ⟨h1 hz, (h2 hz).trans h3.symm⟩

theorem reebFlow_position {z : ℂ} (hz : z ∈ puncturedHalf D.puncture) :
    reebFlow (D.position z) D.top.start = ((D.toFun z).1, D.top.start.2) :=
  Prod.ext (add_inner_smul_eq (line_of_mem_reebPlane h0 hz).2) rfl

/-- The strip coordinate of the disc is holomorphic. -/
theorem differentiableAt_coordinate {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (fun z => cylinderCoordinate D.top.start D.top.length (D.toFun z)) z := by
  have hm := mem_puncturedHalf_of_pos D.puncture hz
  have hn : puncturedHalf D.puncture ∈ 𝓝 z := mem_of_superset
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)
      fun _ => mem_puncturedHalf_of_pos D.puncture
  have hfd := fderivWithin_upperHalf D.toFun hz
  exact differentiableAt_cylinderCoordinate D.cylindrical
    ((D.contDiffOn.contDiffAt hn).differentiableAt (by simp)) (D.fibre_ne_zero z hm)
    (by rw [← hfd]; exact D.holomorphic z hm) (by rw [← hfd]; exact h0 z hm) D.top.norm_start
    (line_of_mem_reebPlane h0 hm).1 _

include hl

/-- The boundary of the disc is over the two ends of the chord at infinity. -/
theorem position_eq_or_eq {t : ℝ} (ht : ∀ i, t ≠ D.puncture i) :
    D.position t = 0 ∨ D.position t = D.top.length := by
  have hz : (t : ℂ) ∈ puncturedHalf D.puncture :=
    ⟨by simp, fun i hi => ht i (Complex.ofReal_injective hi)⟩
  refine hl.eq_zero_or_eq D.top.length_pos D.top.start_mem D.top.finish_mem ?_
  rw [reebFlow_position h0 hz]
  rcases D.boundary t ht with ⟨hne, s, hs, hp⟩ | ⟨hp, -⟩
  · refine Or.inl ⟨s, hs, D.top.norm_start, ?_⟩
    rw [(line_of_mem_reebPlane h0 hz).1, real_inner_smul_left] at hp
    exact (mul_eq_zero.1 hp).resolve_left (norm_ne_zero_iff.2 hne)
  · exact Or.inr ⟨hp, D.top.norm_start⟩

/-- Between two punctures the boundary stays over one end of the chord. -/
theorem position_eq_position {S : Set ℝ} (hS : S.OrdConnected)
    (hx : ∀ t ∈ S, ∀ i, t ≠ D.puncture i) {t t' : ℝ} (ht : t ∈ S) (ht' : t' ∈ S) :
    D.position t = D.position t' := by
  have hm : MapsTo ((↑) : ℝ → ℂ) S (puncturedHalf D.puncture) := fun t ht =>
    ⟨by simp, fun i hi => hx t ht i (Complex.ofReal_injective hi)⟩
  have hc : ContinuousOn (fun t : ℝ => D.position t) S :=
    ((D.contDiffOn.continuousOn.comp Complex.continuous_ofReal.continuousOn hm).fst.sub
      continuousOn_const).inner continuousOn_const
  exact hS.isPreconnected.constant_of_mapsTo (toFinite {0, D.top.length}).isDiscrete hc
    (fun t ht => position_eq_or_eq hl h0 (hx t ht)) ht ht'

/-- The chord at every end of the disc is the chord at infinity. -/
theorem chord_eq_top {x σ : ℝ} (hσ : σ ≠ 0) {c : LinkChord K p} {b : Bool}
    (h : IsAsymptoticToCylinder D.toFun x σ (c.cylinder b)) : c = D.top ∧
      ∀ ε > 0, ∃ R, ∀ w ∈ endStrip, R ≤ σ * w.re → |D.position (x + Complex.exp w) -
        (bif b then Real.pi - w.im else w.im) / Real.pi * D.top.length| ≤ ε := by
  obtain ⟨R, hR⟩ := exists_mem_puncturedHalf D.puncture x hσ
  obtain ⟨h1, h2, h3⟩ := line_of_isAsymptotic hσ h D.top.norm_start
    fun w hw hr => line_of_mem_reebPlane h0 (hR w hw hr)
  have h4 := add_inner_smul_eq h2
  have h5 := hl.eq_zero_or_eq (s := ⟪c.start.1 - D.top.start.1, D.top.start.2⟫) D.top.length_pos
    D.top.start_mem D.top.finish_mem (by
      rw [reebFlow, h4, ← h1]
      exact c.start_mem)
  have h6 := hl.eq_zero_or_eq (s := ⟪c.start.1 - D.top.start.1, D.top.start.2⟫ + c.length)
    D.top.length_pos D.top.start_mem D.top.finish_mem (by
      rw [reebFlow, add_smul, ← add_assoc, h4, ← h1]
      exact c.finish_mem)
  have h7 : ⟪c.start.1 - D.top.start.1, D.top.start.2⟫ = 0 ∧ c.length = D.top.length := by
    have := c.length_pos
    have := D.top.length_pos
    rcases h5 with h5 | h5 <;> rcases h6 with h6 | h6 <;> constructor <;> linarith
  have h8 : c = D.top := LinkChord.ext (Prod.ext (by rw [← h4, h7.1, zero_smul, add_zero]) h1) h7.2
  refine ⟨h8, fun ε hε => (h3 ε hε).imp fun R hR w hw hr => ?_⟩
  have := hR w hw hr
  rwa [h8, ← sub_sub, ← inner_sub_left] at this

/-- The ends of the chord on the two sides of a puncture. -/
theorem position_near {x σ : ℝ} (hσ : σ ≠ 0) {c : LinkChord K p} {b : Bool}
    (h : IsAsymptoticToCylinder D.toFun x σ (c.cylinder b)) :
    ∃ R : ℝ, ∀ r, R ≤ σ * r →
      D.position (x + Real.exp r : ℝ) = (bif b then D.top.length else 0) ∧
        D.position (x - Real.exp r : ℝ) = bif b then 0 else D.top.length := by
  obtain ⟨R, hR⟩ := (chord_eq_top hl h0 hσ h).2 (D.top.length / 3) (by linarith [D.top.length_pos])
  obtain ⟨R', hR'⟩ := exists_mem_puncturedHalf D.puncture x hσ
  have key {w : ℂ} (hw : w ∈ endStrip) (hr : max R R' ≤ σ * w.re) {t a : ℝ}
      (ht : (x + Complex.exp w : ℂ) = t) (ha : a = 0 ∨ a = D.top.length)
      (hb : (bif b then Real.pi - w.im else w.im) / Real.pi * D.top.length = a) :
      D.position t = a := by
    have h1 := hR w hw ((le_max_left _ _).trans hr)
    have h2 := hR' w hw ((le_max_right _ _).trans hr)
    rw [ht] at h1 h2
    rw [hb, abs_le] at h1
    have := D.top.length_pos
    rcases position_eq_or_eq hl h0 (t := t) (fun i hi => h2.2 i (congrArg _ hi)) with h | h <;>
      rcases ha with ha | ha <;> linarith [h1.1, h1.2]
  refine ⟨max R R', fun r hr => ⟨key (w := r) ⟨by simp, by simp [Real.pi_pos.le]⟩ hr (by simp)
    (by cases b <;> simp) (by cases b <;> simp), key (w := r + Real.pi * Complex.I)
      ⟨by simp [Real.pi_pos.le], by simp⟩ (by simpa using hr) ?_ (by cases b <;> simp)
      (by cases b <;> simp)⟩⟩
  rw [Complex.exp_add, Complex.exp_pi_mul_I]
  push_cast
  ring

/-- The disc has one finite puncture, and this is negative. -/
theorem arity_eq_one (hD : D.IsDifferentialShape ∨ D.IsProductShape) :
    D.arity = 1 ∧ D.IsDifferentialShape := by
  have hT := D.top.length_pos
  obtain ⟨R, hR⟩ := position_near hl h0 one_ne_zero D.asymptotic_top
  have hi (i : Fin D.arity) := position_near hl h0 (neg_ne_zero.2 one_ne_zero) (D.asymptotic i)
  have hneg : D.IsDifferentialShape := hD.resolve_right fun ⟨_, _, hp, _⟩ => by
    obtain ⟨R', hR'⟩ := hi ⟨D.arity - 1, by omega⟩
    obtain ⟨r, hr, hr'⟩ := ((Real.tendsto_exp_atTop.eventually_gt_atTop
      (D.puncture ⟨D.arity - 1, by omega⟩)).and (eventually_ge_atTop R)).exists
    have h1 := position_eq_position hl h0
      (ordConnected_Ioi (a := D.puncture ⟨D.arity - 1, by omega⟩)) (fun t ht j hj => ?_)
      (lt_add_of_pos_right _ (Real.exp_pos (-R'))) (hr.trans_eq (zero_add _).symm)
    · rw [(hR' _ (by simp)).1, (hR r (by simpa using hr')).1, hp] at h1
      exact hT.ne' h1
    · rw [hj] at ht
      have h2 := Fin.lt_def.1 (D.puncture_strictMono.lt_iff_lt.1 ht)
      have := j.2
      simp only at h2
      omega
  refine ⟨?_, hneg⟩
  rcases lt_trichotomy D.arity 1 with h | h | h
  · have h1 := position_eq_position hl h0 ordConnected_univ
      (fun t _ i => absurd i.2 (by omega)) (mem_univ (0 + Real.exp R)) (mem_univ (0 - Real.exp R))
    rw [(hR R (by simp)).1, (hR R (by simp)).2] at h1
    exact absurd h1 hT.ne
  · exact h
  · obtain ⟨R₀, hR₀⟩ := hi ⟨0, by omega⟩
    obtain ⟨R₁, hR₁⟩ := hi ⟨1, h⟩
    have h2 : D.puncture ⟨0, by omega⟩ < D.puncture ⟨1, h⟩ :=
      D.puncture_strictMono (by simp [Fin.lt_def])
    obtain ⟨r, hr, hr₀, hr₁⟩ := ((Real.tendsto_exp_atBot.eventually_lt_const (sub_pos.2 h2)).and
      ((eventually_le_atBot (-R₀)).and (eventually_le_atBot (-R₁)))).exists
    have h3 := Real.exp_pos r
    have h1 := position_eq_position hl h0 (ordConnected_Ioo (a := D.puncture ⟨0, by omega⟩)
      (b := D.puncture ⟨1, h⟩)) (fun t ht i hi => ?_)
      (t := D.puncture ⟨0, by omega⟩ + Real.exp r) (t' := D.puncture ⟨1, h⟩ - Real.exp r)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    · rw [(hR₀ r (by linarith)).1, (hR₁ r (by linarith)).2, hneg, hneg] at h1
      exact absurd h1 hT.ne
    · rw [hi] at ht
      have h4 := Fin.lt_def.1 (D.puncture_strictMono.lt_iff_lt.1 ht.1)
      have h5 := Fin.lt_def.1 (D.puncture_strictMono.lt_iff_lt.1 ht.2)
      simp only at h4 h5
      omega

section Cylinder

variable {i : Fin D.arity} (hi : ∀ j, j = i) (hneg : D.isPositive i = false)

include hi

omit hl h0 in
theorem mem_puncturedHalf_of_unique {w : ℂ} (hw : w ∈ endStrip) :
    (D.puncture i + Complex.exp w : ℂ) ∈ puncturedHalf D.puncture :=
  ⟨by simpa using exp_im_nonneg hw, fun j hj => by simp [hi j] at hj⟩

include hneg

/-- The two boundary arcs of a disc with one puncture. -/
theorem position_arcs (r : ℝ) : D.position (D.puncture i + Real.exp r : ℝ) = 0 ∧
    D.position (D.puncture i - Real.exp r : ℝ) = D.top.length := by
  obtain ⟨R, hR⟩ := position_near hl h0 (neg_ne_zero.2 one_ne_zero) (D.asymptotic i)
  have h := hR (-R) (by simp)
  rw [hneg] at h
  exact ⟨(position_eq_position hl h0 (ordConnected_Ioi (a := D.puncture i))
    (fun t ht j => by rw [hi j]; exact (ne_of_lt ht).symm) (lt_add_of_pos_right _ (Real.exp_pos r))
    (lt_add_of_pos_right _ (Real.exp_pos (-R)))).trans h.1,
    (position_eq_position hl h0 (ordConnected_Iio (a := D.puncture i))
    (fun t ht j => by rw [hi j]; exact ne_of_lt ht) (sub_lt_self _ (Real.exp_pos r))
    (sub_lt_self _ (Real.exp_pos (-R)))).trans h.2⟩

/-- Near its ends a disc with one puncture is not far from the chord. -/
theorem exists_abs_position_le : ∃ R, ∀ w ∈ endStrip, R ≤ |w.re| →
    |D.position (D.puncture i + Complex.exp w)| ≤ D.top.length + 1 := by
  have hT := D.top.length_pos
  have hle {t : ℝ} {w : ℂ} (hw : w ∈ endStrip) (h : |t - w.im / Real.pi * D.top.length| ≤ 1) :
      |t| ≤ D.top.length + 1 := by
    have h1 : |w.im / Real.pi * D.top.length| ≤ D.top.length := by
      rw [abs_of_nonneg (mul_nonneg (div_nonneg hw.1 Real.pi_pos.le) hT.le)]
      exact mul_le_of_le_one_left hT.le ((div_le_one Real.pi_pos).2 hw.2)
    linarith [abs_sub_abs_le_abs_sub t (w.im / Real.pi * D.top.length)]
  obtain ⟨R₁, hR₁⟩ := (chord_eq_top hl h0 (neg_ne_zero.2 one_ne_zero) (D.asymptotic i)).2 1 one_pos
  obtain ⟨R₂, hR₂⟩ := (chord_eq_top hl h0 one_ne_zero D.asymptotic_top).2 1 one_pos
  rw [hneg] at hR₁
  refine ⟨max R₁ (Real.log (Real.exp R₂ + |D.puncture i|)), fun w hw hr => ?_⟩
  rcases le_total w.re 0 with h | h
  · rw [abs_of_nonpos h] at hr
    exact hle hw (hR₁ w hw (by linarith [(le_max_left _ _).trans hr]))
  · rw [abs_of_nonneg h] at hr
    have h2 : Real.exp R₂ ≤ ‖(D.puncture i + Complex.exp w : ℂ)‖ := by
      have h3 := (Real.log_le_iff_le_exp (by positivity)).1 ((le_max_right _ _).trans hr)
      have h4 := norm_sub_le (D.puncture i + Complex.exp w : ℂ) (D.puncture i)
      rw [add_sub_cancel_left, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs] at h4
      linarith
    have h5 : (D.puncture i + Complex.exp w : ℂ) ≠ 0 :=
      norm_pos_iff.1 ((Real.exp_pos _).trans_le h2)
    have h6 := log_mem_endStrip (mem_puncturedHalf_of_unique hi hw).1
    have h7 := hR₂ _ h6 (by
      rw [one_mul, Complex.log_re]
      exact (Real.le_log_iff_exp_le (norm_pos_iff.2 h5)).2 h2)
    rw [Complex.exp_log h5, Complex.ofReal_zero, zero_add] at h7
    exact hle h6 h7

/-- The coordinate of a disc with one puncture is that of the strip up to a constant. -/
theorem exists_coordinate_eq : ∃ c : ℝ, ∀ w ∈ endStrip,
    cylinderCoordinate D.top.start D.top.length (D.toFun (D.puncture i + Complex.exp w)) =
      c + w := by
  have hT := D.top.length_pos
  have hm {w : ℂ} (hw : w ∈ endStrip) := mem_puncturedHalf_of_unique hi hw
  obtain ⟨R, hR⟩ := exists_abs_position_le hl h0 hi hneg
  set F : ℂ → ℂ := fun w =>
    cylinderCoordinate D.top.start D.top.length (D.toFun (D.puncture i + Complex.exp w)) - w
  have him (w : ℂ) : (F w).im =
      Real.pi / D.top.length * D.position (D.puncture i + Complex.exp w) - w.im := by
    simp only [F]
    rw [cylinderCoordinate, Complex.sub_im, Complex.im_ofReal_mul]
    simp [position]
  have hu : ContinuousOn (fun w => D.toFun (D.puncture i + Complex.exp w)) endStrip :=
    D.contDiffOn.continuousOn.comp
      (continuous_const.add Complex.continuous_exp).continuousOn fun w => hm
  have hF : DiffContOnCl ℂ F (Complex.im ⁻¹' Ioo 0 Real.pi) := by
    refine ⟨fun w hw => ((DifferentiableAt.comp w (differentiableAt_coordinate h0 ?_)
      (Complex.differentiableAt_exp.const_add _)).sub differentiableAt_id).differentiableWithinAt,
      ?_⟩
    · rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.exp_im]
      exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hw.1 hw.2)
    · rw [closure_strip]
      exact (continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn
        (hu.snd.norm.log fun w hw => norm_ne_zero_iff.2 (D.fibre_ne_zero _ (hm hw)))).add
        ((Complex.continuous_ofReal.comp_continuousOn
          ((hu.fst.sub continuousOn_const).inner continuousOn_const)).mul
            continuousOn_const))).sub continuousOn_id
  have h1 (w : ℂ) (hw : w.im = 0) : (F w).im = 0 := by
    have h : w = w.re := Complex.ext rfl (by simpa using hw)
    have h' : (D.puncture i + Complex.exp w : ℂ) = (D.puncture i + Real.exp w.re : ℝ) := by
      conv_lhs => rw [h]
      simp
    rw [him, h', (position_arcs hl h0 hi hneg _).1, hw, mul_zero, sub_zero]
  have h2 (w : ℂ) (hw : w.im = Real.pi) : (F w).im = 0 := by
    have h : w = w.re + Real.pi * Complex.I := Complex.ext (by simp) (by simpa using hw)
    have h' : (D.puncture i + Complex.exp w : ℂ) = (D.puncture i - Real.exp w.re : ℝ) := by
      conv_lhs => rw [h, Complex.exp_add, Complex.exp_pi_mul_I]
      push_cast
      ring
    rw [him, h', (position_arcs hl h0 hi hneg _).2, hw, div_mul_cancel₀ _ hT.ne', sub_self]
  have h3 (w : ℂ) (hw : w ∈ endStrip) (hr : R ≤ |w.re|) :
      |(F w).im| ≤ Real.pi / D.top.length * (D.top.length + 1) + Real.pi := by
    rw [him]
    refine (abs_sub _ _).trans (add_le_add ?_ ((abs_of_nonneg hw.1).trans_le hw.2))
    rw [abs_mul, abs_of_pos (div_pos Real.pi_pos hT)]
    exact mul_le_mul_of_nonneg_left (hR w hw hr) (div_pos Real.pi_pos hT).le
  exact (exists_eq_ofReal hF h1 h2 h3).imp fun c hc w hw => eq_add_of_sub_eq (hc w hw)

end Cylinder

omit hl h0

/-- **Discs in a plane**: if no three points of the link are on one line of the Reeb flow, then a
disc in the plane over a line is the cylinder over a chord. -/
theorem eq_cylinder_of_mem_reebPlane (D : LinkDisc K p J)
    (hl : HasSimpleLines (unitConormal K ∪ unitFibre p))
    (hD : D.IsDifferentialShape ∨ D.IsProductShape)
    (h0 : ∀ z ∈ puncturedHalf D.puncture,
      fderivWithin ℝ D.toFun upperHalf z Complex.I ∈ reebPlane (D.toFun z)) :
    ∃ i : Fin D.arity, D.arity = 1 ∧ D.isPositive i = false ∧ D.chord i = D.top ∧ ∃ a > 0,
      ∀ z ∈ puncturedHalf D.puncture,
        D.toFun z = scaleFibre a (D.top.cylinder false (Complex.log (z - D.puncture i))) := by
  obtain ⟨h1, hneg⟩ := arity_eq_one hl h0 hD
  have hT := D.top.length_pos
  obtain ⟨i, hi⟩ : ∃ i : Fin D.arity, ∀ j, j = i :=
    ⟨⟨0, by omega⟩, fun j => Fin.ext (by have := j.2; simp only; omega)⟩
  obtain ⟨c, hc⟩ := exists_coordinate_eq hl h0 hi (hneg i)
  refine ⟨i, h1, hneg i, (chord_eq_top hl h0 (neg_ne_zero.2 one_ne_zero) (D.asymptotic i)).1,
    Real.exp (D.top.length / Real.pi * c), Real.exp_pos _, fun z hz => ?_⟩
  have h2 := hc _ (log_mem_endStrip (z := z - D.puncture i) (by simpa using hz.1))
  rw [Complex.exp_log (sub_ne_zero.2 (hz.2 i)), add_sub_cancel] at h2
  set w := Complex.log (z - D.puncture i)
  have hre := congrArg Complex.re h2
  have him := congrArg Complex.im h2
  rw [cylinderCoordinate, Complex.re_ofReal_mul] at hre
  rw [cylinderCoordinate, Complex.im_ofReal_mul] at him
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
    zero_add] at hre him
  have h3 : D.position z = w.im / Real.pi * D.top.length := by
    rw [← him, position]
    field_simp
  have h4 : ‖(D.toFun z).2‖ = Real.exp (D.top.length / Real.pi * c) *
      Real.exp (D.top.length / Real.pi * w.re) := by
    rw [← Real.exp_add, ← mul_add, ← hre, ← Real.exp_log (norm_pos_iff.2 (D.fibre_ne_zero z hz)),
      Real.log_exp]
    congr 1
    field_simp
  refine Prod.ext ?_ ?_
  · have h5 := reebFlow_position h0 hz
    rw [h3] at h5
    exact (congrArg Prod.fst h5).symm
  · rw [(line_of_mem_reebPlane h0 hz).1, h4, mul_smul]
    rfl

end LinkDisc

end KnotContact
