/-
The strip between two chords that are born together.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.FoldPotential
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.StripCoordinates

/-!
# The strip between two chords that are born together

Near a fold there is, for a structure for which the coordinates of the lines are holomorphic,
exactly one strip from the longer chord to the shorter one.

## Main results

* `KnotContact.LineFamily.IsFold.exists_isDisc`: there is a strip.
* `KnotContact.LineFamily.IsFold.exists_eq_of_isDisc`: there is one only.
-/

open Set Metric
open scoped ContDiff

noncomputable section

namespace KnotContact.LineFamily

variable {F : LineFamily} {L : Set Phase} {J : Phase → Phase →L[ℝ] Phase} {r b ϱ a ε : ℝ}
  {h : ℝ → ℝ}

/-- The lens is in the domain of the coordinates. -/
theorem IsFold.lensMap_mem_ball (hF : F.IsFold L r b ϱ a ε h) (ha : 0 < a) {w : ℂ}
    (hw : w ∈ endStrip) : ((lensMap ϱ a w, 0) : ℂ × ℂ) ∈ ball 0 r := by
  have haϱ := hF.lt.trans hF.lt_radius
  obtain ⟨h1, h2, h3⟩ := (lensMap_spec ha haϱ).2.1 w hw
  rw [mem_ball_zero_iff, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
  refine lt_of_le_of_lt (abs_le_of_sq_le_sq' ?_ ha.le).2 hF.lt
  have h4 := abs_lt.1 h1
  have h5 : (lensMap ϱ a w).re ^ 2 ≤ a ^ 2 := by nlinarith [h4.1, h4.2]
  have h6 := Real.sq_sqrt (show 0 ≤ ϱ ^ 2 - a ^ 2 by nlinarith)
  have h7 := Real.sq_sqrt (show 0 ≤ ϱ ^ 2 - (lensMap ϱ a w).re ^ 2 by nlinarith)
  have h8 := Real.sqrt_le_sqrt (show ϱ ^ 2 - a ^ 2 ≤ ϱ ^ 2 - (lensMap ϱ a w).re ^ 2 by linarith)
  have h9 := Real.sqrt_nonneg (ϱ ^ 2 - a ^ 2)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [arcHeight] at h3
  nlinarith

/-- A map of the strip whose coordinates tend to those of a cylinder tends to the cylinder. -/
theorem IsContact.exists_isExpDecaying (hF : F.IsContact r b) {σ T c : ℝ} {ζ₀ : ℂ × ℂ}
    (hζ₀ : ζ₀ ∈ ball 0 r) {ζ : ℂ → ℂ × ℂ} {G : ℂ → ℂ} (hζ : ContDiffOn ℝ ∞ ζ endStrip)
    (hG : ContDiffOn ℝ ∞ G endStrip) (hm : ∀ w ∈ endStrip, ζ w ∈ ball 0 r)
    (hζd : IsExpDecaying σ fun w => ζ w - ζ₀)
    (hGd : IsExpDecaying σ fun w => G w - ((T / Real.pi : ℝ) * w + c)) :
    ∃ s : ℝ, 0 < s ∧ IsExpDecaying σ fun w =>
      ((F.chart (ζ w, G w)).1 - (flowCylinder (F.point ζ₀ 0 1) T w).1,
        ‖(flowCylinder (F.point ζ₀ 0 1) T w).2‖⁻¹ • ((F.chart (ζ w, G w)).2 -
          s • (flowCylinder (F.point ζ₀ 0 1) T w).2)) := by
  have h1 : ContDiffOn ℝ ∞ (fun w => ζ w - ζ₀) endStrip := hζ.sub contDiffOn_const
  have h2 : ContDiffOn ℝ ∞ (fun w => G w - ((T / Real.pi : ℝ) * w + c)) endStrip :=
    hG.sub ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn
  refine ⟨Real.exp c, Real.exp_pos c, isExpDecaying_of_comp (isExpDecaying_prodMk hζd hGd h1 h2)
    (h1.prodMk h2) (V := {y | ζ₀ + y.1 ∈ ball 0 r}) (R := 0)
    (isOpen_ball.preimage (continuous_const.add continuous_fst)) (by simpa using hζ₀)
    (Φ := fun q => (F.base (ζ₀ + q.2.1) - F.base ζ₀ + (q.2.2.im + q.1 / Real.pi * T) •
      F.direction (ζ₀ + q.2.1) - (q.1 / Real.pi * T) • F.direction ζ₀,
        Real.exp (c + q.2.2.re) • F.direction (ζ₀ + q.2.1) - Real.exp c • F.direction ζ₀))
    ?_ (by simp) fun w hw _ => ⟨by simpa using hm w hw, ?_⟩⟩
  · have h3 : ContDiffOn ℝ ∞ (fun q : ℝ × (ℂ × ℂ) × ℂ =>
        (F.base (ζ₀ + q.2.1), F.direction (ζ₀ + q.2.1))) (univ ×ˢ {y | ζ₀ + y.1 ∈ ball 0 r}) :=
      hF.contDiffOn.comp (contDiff_const.add contDiff_snd.fst).contDiffOn fun q hq => hq.2
    have h4 : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℂ) × ℂ => q.1 / Real.pi * T :=
      (contDiff_fst.div_const _).mul contDiff_const
    have h5 : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℂ) × ℂ => q.2.2.im :=
      Complex.imCLM.contDiff.comp contDiff_snd.snd
    have h6 : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℂ) × ℂ => q.2.2.re :=
      Complex.reCLM.contDiff.comp contDiff_snd.snd
    exact (((h3.fst.sub contDiffOn_const).add ((h5.add h4).contDiffOn.smul h3.snd)).sub
      (h4.smul contDiff_const).contDiffOn).prodMk
        (((contDiff_const.add h6).exp.contDiffOn.smul h3.snd).sub contDiffOn_const)
  · have h3 := hF.norm_direction ζ₀ hζ₀
    have h4 := Real.exp_pos (T / Real.pi * w.re)
    have h5 : T / Real.pi * w.im = w.im / Real.pi * T := by ring
    have h6 : c + ((G w).re - (T / Real.pi * w.re + c)) = (G w).re - T / Real.pi * w.re := by ring
    simp only [chart, point, flowCylinder, norm_smul, h3]
    simp [h5, h6, smul_sub, smul_smul, Real.exp_sub]
    refine ⟨by abel, ?_⟩
    rw [mul_comm (Real.exp c), inv_mul_cancel_left₀ h4.ne', inv_mul_eq_div]

/-- **The strip at a fold.** -/
theorem IsFold.exists_isDisc (hF : F.IsFold L r b ϱ a ε h) (ha : 0 < a) (hJ : IsCylindrical J)
    (hs : F.IsSplit J r b) :
    ∃ u : ℂ → Phase, IsDisc L J (fun _ : Fin 1 => 0) u (flowCylinder (F.point (a, 0) 0 1) (h a))
        (fun _ => flowCylinder (F.point (-a, 0) 0 1) (h (-a))) ∧
      ∀ z ∈ upperHalf, z ≠ 0 → ∃ z' ∈ Ioo (-r) (b + r), ∃ t : ℝ, 0 < t ∧
        u z = F.point (lensMap ϱ a (Complex.log z), 0) z' t := by
  obtain ⟨G, hG, hGi, hGe, hGb, hGd⟩ := hF.exists_potential ha
  obtain ⟨⟨U, hU, hUs, hd⟩, hbox, hlow, hup, -, hdec1, hdec2⟩ :=
    lensMap_spec ha (hF.lt.trans hF.lt_radius)
  have hFc := hF.toIsContact
  have hls : ContDiffOn ℝ ∞ (lensMap ϱ a) endStrip :=
    ((hd.contDiffOn hU).restrict_scalars ℝ).mono hUs
  set p : ℂ → (ℂ × ℂ) × ℂ := fun w => ((lensMap ϱ a w, 0), G w) with hp
  have hps : ContDiffOn ℝ ∞ p endStrip := (hls.prodMk contDiffOn_const).prodMk hG
  have hend {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : ∃ c : ℝ, 0 < c ∧ IsExpDecaying σ fun w =>
      ((F.chart (p w)).1 - (flowCylinder (F.point ((σ * a : ℝ), 0) 0 1) (h (σ * a)) w).1,
        ‖(flowCylinder (F.point ((σ * a : ℝ), 0) 0 1) (h (σ * a)) w).2‖⁻¹ • ((F.chart (p w)).2 -
          c • (flowCylinder (F.point ((σ * a : ℝ), 0) 0 1) (h (σ * a)) w).2)) := by
    obtain ⟨c, hc⟩ := hGd σ hσ
    refine hFc.exists_isExpDecaying (c := c) ?_ (hls.prodMk contDiffOn_const) hG
      (fun w hw => hF.lensMap_mem_ball ha hw) ?_ hc
    · rw [mem_ball_zero_iff, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _),
        Complex.norm_real]
      refine lt_of_eq_of_lt ?_ hF.lt
      rcases hσ with rfl | rfl <;> simp [ha.le]
    · have h1 : IsExpDecaying σ fun w => lensMap ϱ a w - (σ * a : ℝ) := by
        rcases hσ with rfl | rfl
        · simpa using hdec1
        · simpa using hdec2
      exact isExpDecaying_of_comp h1 (hls.sub contDiffOn_const) isOpen_univ (mem_univ _)
        (Φ := fun q => (q.2, 0)) (R := 0) (by fun_prop) (by simp) fun w _ _ => ⟨mem_univ _, by simp⟩
  refine ⟨fun z => F.chart (p (halfLog z)), isDisc_of_strip hJ.apply_apply
    (hFc.contDiffOn_chart.comp hps fun w hw => ⟨hF.lensMap_mem_ball ha hw, mem_univ _⟩)
    (fun w hw => smul_ne_zero (Real.exp_pos _).ne'
      (hFc.direction_ne_zero (hF.lensMap_mem_ball ha hw)))
    (fun w hw => ?_) (fun x => ?_) (fun x => ?_) (by simpa using hend (Or.inl rfl))
    (by simpa using hend (Or.inr rfl)), fun z hz hz0 => ?_⟩
  · have hb := hF.lensMap_mem_ball ha hw
    have h1 : HasFDerivWithinAt p _ endStrip w :=
      (((hd.differentiableAt (hU.mem_nhds (hUs hw))).hasDerivAt.hasFDerivAt.restrictScalars
        ℝ).hasFDerivWithinAt.prodMk (hasFDerivWithinAt_const (0 : ℂ) w endStrip)).prodMk
          ((hG w hw).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have h2 := (((hFc.contDiffOn_chart.contDiffAt (x := p w)
      ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨hb, mem_univ _⟩)).differentiableAt
        (by simp)).hasFDerivAt).comp_hasFDerivWithinAt w h1
    rw [h2.fderivWithin (uniqueDiffOn_endStrip w hw)]
    refine (hFc.add_apply_eq_zero_iff hJ hs hb (hGi w hw) _ _).2 ⟨?_, by simpa using hGe w hw⟩
    simp [← mul_assoc]
  · refine (hF.mem_iff _ (hF.lensMap_mem_ball ha ?_) _ (hGi _ ?_) _ (Real.exp_pos _)).2
      (Or.inl ⟨hlow x, rfl, (hGb x).1⟩) <;> simp [endStrip, Real.pi_pos.le]
  · refine (hF.mem_iff _ (hF.lensMap_mem_ball ha ?_) _ (hGi _ ?_) _ (Real.exp_pos _)).2
      (Or.inr ⟨hup x, by simp, by simp [(hGb x).2]⟩) <;> simp [endStrip, Real.pi_pos.le]
  · have h1 : halfLog z = Complex.log z := by
      have h2 := log_mem_endStrip hz
      conv_lhs => rw [← Complex.exp_log hz0]
      exact halfLog_exp h2.1 h2.2
    exact ⟨_, hGi _ (halfLog_mem_endStrip hz), _, Real.exp_pos _, by rw [← h1]; rfl⟩

/-- A position that is never between two sheets stays on one of them. -/
theorem forall_eq_zero_or_forall_lt {z : ℝ → ℝ} (hz : Continuous z) (hr : 0 < r)
    (h : ∀ y, z y = 0 ∨ r < z y) : (∀ y, z y = 0) ∨ ∀ y, r < z y := by
  by_contra! hc
  obtain ⟨⟨y₁, h1⟩, y₂, h2⟩ := hc
  have h3 := (h y₁).resolve_left h1
  have h4 := (h y₂).resolve_right (not_lt.2 h2)
  obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge hz (c := r / 2) ⟨y₂, by linarith⟩
    ⟨y₁, by linarith⟩
  rcases h y with h5 | h5 <;> linarith

/-- **The edges of a strip at a fold**: the lower one is on the lower sheet and the upper one on the
upper sheet. -/
theorem IsFold.edges (hF : F.IsFold L r b ϱ a ε h) {p : ℂ → (ℂ × ℂ) × ℂ}
    (hp : ContinuousOn p endStrip)
    (hpm : ∀ w ∈ endStrip, (p w).1 ∈ ball 0 r ∧ (p w).2.im ∈ Ioo (-r) (b + r))
    (h0 : ∀ y : ℝ, F.chart (p y) ∈ L) (h1 : ∀ y : ℝ, F.chart (p (y + Real.pi * Complex.I)) ∈ L)
    {T : ℝ} (hT : 2 * r - r / 4 < T) {R : ℝ}
    (hR : ∀ w ∈ endStrip, w.re ≤ R → |(p w).2.im - w.im / Real.pi * T| < r / 2) :
    (∀ y : ℝ, (p y).1.1.im = 0 ∧ (p y).1.2.im = 0 ∧ (p y).2.im = 0) ∧
      ∀ y : ℝ, (p (y + Real.pi * Complex.I)).1.1.im =
        arcHeight ϱ a (p (y + Real.pi * Complex.I)).1.1.re ∧
        (p (y + Real.pi * Complex.I)).1.2.im = ε * (p (y + Real.pi * Complex.I)).1.2.re ∧
        (p (y + Real.pi * Complex.I)).2.im = h (p (y + Real.pi * Complex.I)).1.1.re +
          ε * (p (y + Real.pi * Complex.I)).1.2.re ^ 2 / 2 := by
  have hr := hF.pos
  have hm0 (y : ℝ) : (y : ℂ) ∈ endStrip := by simp [endStrip, Real.pi_pos.le]
  have hm1 (y : ℝ) : (y + Real.pi * Complex.I : ℂ) ∈ endStrip := by simp [endStrip, Real.pi_pos.le]
  have hlt {ζ : ℂ × ℂ} (hζ : ζ ∈ ball 0 r) : r < h ζ.1.re + ε * ζ.2.re ^ 2 / 2 := by
    rw [mem_ball_zero_iff] at hζ
    have h2 := abs_lt.1 (hF.abs_sub_lt ζ.1.re (abs_lt.1 (((Complex.abs_re_le_norm _).trans
      (norm_fst_le ζ)).trans_lt hζ)))
    have h3 := ((Complex.abs_re_le_norm _).trans (norm_snd_le ζ)).trans_lt hζ
    have h4 : |ε * ζ.2.re ^ 2 / 2| ≤ r / 2 := by
      rw [abs_div, abs_mul, hF.abs_eq_one, one_mul, abs_of_pos (two_pos (α := ℝ)), abs_pow]
      nlinarith [abs_nonneg ζ.2.re, hF.lt_one]
    linarith [abs_le.1 h4, hF.lt_length]
  have key {w : ℂ} (hw : w ∈ endStrip) (hL : F.chart (p w) ∈ L) :=
    (hF.mem_iff _ (hpm w hw).1 _ (hpm w hw).2 _ (Real.exp_pos _)).1 hL
  have hedge {e : ℝ → ℂ} (he : Continuous e) (hm : ∀ y, e y ∈ endStrip)
      (hL : ∀ y, F.chart (p (e y)) ∈ L) :
      (∀ y, (p (e y)).2.im = 0) ∨ ∀ y, r < (p (e y)).2.im := by
    refine forall_eq_zero_or_forall_lt (Complex.continuous_im.comp
      (hp.comp_continuous he hm).snd) hr fun y => ?_
    rcases key (hm y) (hL y) with h2 | h2
    · exact Or.inl h2.2.2
    · exact Or.inr (h2.2.2 ▸ hlt (hpm _ (hm y)).1)
  have hlow := (hedge Complex.continuous_ofReal hm0 h0).resolve_right fun h2 => by
    have h3 := abs_lt.1 (hR R (hm0 R) (by simp))
    rw [Complex.ofReal_im, zero_div, zero_mul, sub_zero] at h3
    linarith [h2 R]
  have hup := (hedge (e := fun y => y + Real.pi * Complex.I) (by fun_prop) hm1 h1).resolve_left
    fun h2 => by
      have h3 := abs_lt.1 (hR (R + Real.pi * Complex.I) (hm1 R) (by simp))
      rw [h2 R] at h3
      simp [Real.pi_ne_zero] at h3
      linarith
  refine ⟨fun y => ?_, fun y => ?_⟩
  · rcases key (hm0 y) (h0 y) with h2 | h2
    · exact h2
    · linarith [hlow y, hlt (hpm _ (hm0 y)).1, h2.2.2]
  · rcases key (hm1 y) (h1 y) with h2 | h2
    · linarith [hup y, h2.2.2]
    · exact h2

/-- After a translation of the strip the line of a disc at a fold is that of the lens. -/
theorem IsFold.exists_potential_of_isDisc (hF : F.IsFold L r b ϱ a ε h) (ha : 0 < a)
    (hJ : IsCylindrical J) (hs : F.IsSplit J r b) {x : ℝ} {u : ℂ → Phase}
    (hu : IsDisc L J (fun _ : Fin 1 => x) u (flowCylinder (F.point (a, 0) 0 1) (h a))
      fun _ => flowCylinder (F.point (-a, 0) 0 1) (h (-a)))
    (hur : ∀ z ∈ upperHalf, z ≠ x → u z ∈ F.region r b) :
    ∃ (τ : ℝ) (G : ℂ → ℂ), ContinuousOn G endStrip ∧
      (∀ w ∈ endStrip, (G w).im ∈ Ioo (-r) (b + r) ∧
        F.chart ((lensMap ϱ a w, 0), G w) = u (x + Complex.exp (w - τ))) ∧
      (∀ y : ℝ, (G y).im = 0 ∧
        (G (y + Real.pi * Complex.I)).im = h (lensMap ϱ a (y + Real.pi * Complex.I)).re) ∧
      ∀ w ∈ Complex.im ⁻¹' Ioo 0 Real.pi, ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt G D w ∧
        D 1 + Complex.I * D Complex.I =
          Complex.I * (F.slope (lensMap ϱ a w, 0) (deriv (lensMap ϱ a) w, 0) +
            Complex.I * F.slope (lensMap ϱ a w, 0) (Complex.I * deriv (lensMap ϱ a) w, 0)) := by
  have hr := hF.pos
  obtain ⟨p, hps, hpm, hpe⟩ := hF.toIsContact.exists_coordinates_of_isDisc hJ hs hu hur
  have hball {s : ℝ} (hs : |s| < r) : ((s : ℂ), (0 : ℂ)) ∈ ball 0 r := by
    rw [mem_ball_zero_iff, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), Complex.norm_real]
    exact hs
  have hT {s : ℝ} (hs : |s| < r) : 2 * r - r / 4 < h s ∧ Icc 0 (h s) ⊆ Ioo (-r) (b + r) := by
    have h1 := abs_lt.1 (hF.abs_sub_lt s (abs_lt.1 hs))
    exact ⟨by linarith [hF.lt_length], fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  have ha1 : |a| < r := by rw [abs_of_pos ha]; exact hF.lt
  have ha2 : |-a| < r := by rwa [abs_neg]
  have hbot := hu.asymptotic 0
  have htop := hu.asymptotic_top
  rw [← Complex.ofReal_neg] at hbot
  obtain ⟨R, hR⟩ := hF.toIsContact.exists_forall_lt (hball ha2) (hT ha2).2
    (by linarith [(hT ha2).1]) hbot (half_pos hr)
  obtain ⟨-, -, hL0, hL1⟩ := hu.strip hJ.apply_apply
  have hm0 (y : ℝ) : (y : ℂ) ∈ endStrip := by simp [endStrip, Real.pi_pos.le]
  have hm1 (y : ℝ) : (y + Real.pi * Complex.I : ℂ) ∈ endStrip := by simp [endStrip, Real.pi_pos.le]
  obtain ⟨hlow, hup⟩ := hF.edges hps.continuousOn (fun w hw => ⟨(hpm w hw).1, (hpm w hw).2.1⟩)
    (fun y => (hpm _ (hm0 y)).2.2 ▸ hL0 y) (fun y => (hpm _ (hm1 y)).2.2 ▸ hL1 y) (hT ha2).1
    (R := -R) fun w hw hr => (hR w hw (by linarith) _ (hpm w hw).1 (hpm w hw).2.1 (hpm w hw).2.2).2
  have hbot' := hF.toIsContact.tendsto_bot (hball ha2) (by linarith [(hT ha2).1]) (hT ha2).2 hpm
    hbot
  have htop' := hF.toIsContact.tendsto_top (hball ha1) (by linarith [(hT ha1).1]) (hT ha1).2 hpm
    htop
  have hD {w : ℂ} (hw : w ∈ endStrip) :=
    ((hps w hw).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hu1 {w : ℂ} (hw : w ∈ endStrip) := uniqueDiffOn_endStrip w hw
  have h1 : DifferentiableOn ℂ (fun w => (p w).1.1) (interior endStrip) := fun w hw =>
    (differentiableAt_of_dbar hps.fst.fst (mem_interior_iff_mem_nhds.1 hw) (by
      rw [(hD (interior_subset hw)).fst.fst.fderivWithin (hu1 (interior_subset hw))]
      exact congrArg Prod.fst (hpe w (interior_subset hw)).1)).differentiableWithinAt
  have h2 : DifferentiableOn ℂ (fun w => (p w).1.2) (interior endStrip) := fun w hw =>
    (differentiableAt_of_dbar hps.fst.snd (mem_interior_iff_mem_nhds.1 hw) (by
      rw [(hD (interior_subset hw)).fst.snd.fderivWithin (hu1 (interior_subset hw))]
      exact congrArg Prod.snd (hpe w (interior_subset hw)).1)).differentiableWithinAt
  have h3 : ∀ w ∈ endStrip, (p w).1.2 = 0 := eq_zero_of_slope hF.abs_eq_one
    hps.continuousOn.fst.snd h2 (fun y => (hlow y).2.1) (fun y => (hup y).2.1) htop'.snd_nhds
    hbot'.snd_nhds
  obtain ⟨t, ht⟩ := exists_eq_lensMap ha (hF.lt.trans hF.lt_radius) hps.fst.fst h1
    (fun w hw => (((Complex.abs_re_le_norm _).trans (norm_fst_le (p w).1)).trans_lt
      (mem_ball_zero_iff.1 (hpm w hw).1)).trans hF.lt_radius) (fun y => (hlow y).1)
    (fun y => (hup y).1) htop'.fst_nhds (by simpa using hbot'.fst_nhds)
  have hmt {w : ℂ} (hw : w ∈ endStrip) : w - t ∈ endStrip := by simpa [endStrip] using hw
  have hpt {w : ℂ} (hw : w ∈ endStrip) : (p (w - t)).1 = (lensMap ϱ a w, 0) :=
    Prod.ext (by rw [ht _ (hmt hw), sub_add_cancel]) (h3 _ (hmt hw))
  refine ⟨t, fun w => (p (w - t)).2, hps.continuousOn.snd.comp (by fun_prop) fun w hw => hmt hw,
    fun w hw => ⟨(hpm _ (hmt hw)).2.1, ?_⟩, fun y => ⟨?_, ?_⟩, fun w hw => ?_⟩
  · rw [← hpt hw]
    exact (hpm _ (hmt hw)).2.2
  · simpa using (hlow (y - t)).2.2
  · have h4 := (hup (y - t)).2.2
    have h5 : ((y - t : ℝ) + Real.pi * Complex.I : ℂ) = y + Real.pi * Complex.I - t := by
      push_cast
      ring
    rw [h5, hpt (hm1 y)] at h4
    simpa using h4
  · have hw' : w ∈ endStrip := ⟨hw.1.le, hw.2.le⟩
    have h4 : endStrip ∈ nhds (w - t) := endStrip_mem_nhds (by simpa using hw)
    have h5 : HasFDerivAt (fun w => p (w - t)) _ w :=
      ((hD (hmt hw')).hasFDerivAt h4).comp w ((hasFDerivAt_id w).sub_const (t : ℂ))
    rw [ContinuousLinearMap.comp_id] at h5
    obtain ⟨U, hU, hUs, hd⟩ := (lensMap_spec ha (hF.lt.trans hF.lt_radius)).1
    have h6 := h5.fst.unique ((((hd.differentiableAt (hU.mem_nhds
      (hUs hw'))).hasDerivAt.hasFDerivAt.restrictScalars ℝ).prodMk
        (hasFDerivAt_const (0 : ℂ) w)).congr_of_eventuallyEq (by
          filter_upwards [endStrip_mem_nhds hw] with v hv using hpt hv))
    have h7 (v : ℂ) : (fderivWithin ℝ p endStrip (w - t) v).1 = (v * deriv (lensMap ϱ a) w, 0) := by
      simpa using congrArg (fun L => L v) h6
    have h8 := (hpe _ (hmt hw')).2
    rw [hpt hw', h7, h7, one_mul] at h8
    exact ⟨_, h5.snd, h8⟩

/-- **There is only one strip at a fold**, up to the symmetries of the domain and of the target. -/
theorem IsFold.exists_eq_of_isDisc (hF : F.IsFold L r b ϱ a ε h) (ha : 0 < a) (hJ : IsCylindrical J)
    (hs : F.IsSplit J r b) {x x' : ℝ} {u u' : ℂ → Phase}
    (hu : IsDisc L J (fun _ : Fin 1 => x) u (flowCylinder (F.point (a, 0) 0 1) (h a))
      fun _ => flowCylinder (F.point (-a, 0) 0 1) (h (-a)))
    (hu' : IsDisc L J (fun _ : Fin 1 => x') u' (flowCylinder (F.point (a, 0) 0 1) (h a))
      fun _ => flowCylinder (F.point (-a, 0) 0 1) (h (-a)))
    (hur : ∀ z ∈ upperHalf, z ≠ x → u z ∈ F.region r b)
    (hur' : ∀ z ∈ upperHalf, z ≠ x' → u' z ∈ F.region r b) :
    ∃ s c : ℝ, 0 < s ∧ 0 < c ∧ ∀ z ∈ upperHalf, z ≠ 0 →
      u' (x' + z) = scaleFibre c (u (x + s * z)) := by
  obtain ⟨t, G, hG, hGu, hGe, hGd⟩ := hF.exists_potential_of_isDisc ha hJ hs hu hur
  obtain ⟨t', G', hG', hGu', hGe', hGd'⟩ := hF.exists_potential_of_isDisc ha hJ hs hu' hur'
  have hd : DiffContOnCl ℂ (fun w => G' w - G w) (Complex.im ⁻¹' Ioo 0 Real.pi) := by
    refine ⟨fun w hw => DifferentiableAt.differentiableWithinAt ?_, by
      rw [closure_strip]; exact hG'.sub hG⟩
    obtain ⟨D, h1, h2⟩ := hGd w hw
    obtain ⟨D', h1', h2'⟩ := hGd' w hw
    refine differentiableAt_complex_iff_differentiableAt_real.2
      ⟨(h1'.fun_sub h1).differentiableAt, ?_⟩
    rw [(h1'.fun_sub h1).fderiv, smul_eq_mul, sub_apply, sub_apply]
    linear_combination -Complex.I * (h2' - h2) + (D' Complex.I - D Complex.I) * Complex.I_sq
  have h0 (w : ℂ) (hw : w.im = 0) : (G' w - G w).im = 0 := by
    have h1 : (w.re : ℂ) = w := Complex.ext rfl hw.symm
    rw [Complex.sub_im, ← h1, (hGe _).1, (hGe' _).1, sub_zero]
  have h1 (w : ℂ) (hw : w.im = Real.pi) : (G' w - G w).im = 0 := by
    have h2 : (w.re + Real.pi * Complex.I : ℂ) = w := Complex.ext (by simp) (by simp [hw])
    rw [Complex.sub_im, ← h2, (hGe _).2, (hGe' _).2, sub_self]
  obtain ⟨k, hk⟩ := exists_eq_ofReal hd h0 h1 (C := b + 2 * r) (R := 0) fun w hw _ => by
    rw [Complex.sub_im, abs_le]
    constructor <;> linarith [(hGu w hw).1.1, (hGu w hw).1.2, (hGu' w hw).1.1, (hGu' w hw).1.2]
  refine ⟨Real.exp (t' - t), Real.exp k, Real.exp_pos _, Real.exp_pos _, fun z hz hz0 => ?_⟩
  have hw : Complex.log z + t' ∈ endStrip := by simpa [endStrip] using log_mem_endStrip hz
  have h2 := (hGu _ hw).2
  have h3 := (hGu' _ hw).2
  rw [add_sub_cancel_right, Complex.exp_log hz0] at h3
  have h4 : Complex.exp (Complex.log z + t' - t) = (Real.exp (t' - t) : ℝ) * z := by
    rw [add_sub_assoc, Complex.exp_add, Complex.exp_log hz0, mul_comm]
    push_cast
    rfl
  rw [h4] at h2
  rw [← h2, ← h3, eq_add_of_sub_eq (hk _ hw)]
  simp [chart, point, scaleFibre, Real.exp_add, mul_smul]

end KnotContact.LineFamily

end
