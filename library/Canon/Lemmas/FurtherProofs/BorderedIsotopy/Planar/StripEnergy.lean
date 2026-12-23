/-
An energy bound on the strip from a primitive that is exact on the edges up to bounded errors.
-/
import Canon.Lemmas.FloerAnalysis.CPT.LogCutoff

/-!
# Energy on the strip

Let `e = ∂Q/∂x - ∂P/∂y` on the closed strip `0 ≤ x ≤ 1` off finitely many inner points, where `e`
is not negative up to an integrable error `w`, and `P²` and `Q²` are at most a multiple of `e + w`.
If the edges contribute boundedly, then the integral of `e + w` over the whole strip is bounded by
the integral of the error and the contribution of the edges.  Nothing is assumed at the two ends.

For a curve whose boundary condition moves this bounds the energy by the energy outside a small
part of the surface.

## Main results

* `BorderedFloer.Isotopy.StripEnergy.lintegral_sq_mul_le`: the estimate for one cut-off.
* `BorderedFloer.Isotopy.StripEnergy.exists_lintegral_le`: the bound.
-/

open MeasureTheory Set Filter FloerAnalysis.Cutoff
open scoped ENNReal Topology

noncomputable section

namespace BorderedFloer.Isotopy.StripEnergy

/-- The closed strip of the plane. -/
abbrev strip : Set (ℝ × ℝ) := Icc 0 1 ×ˢ univ

/-- **The estimate for one cut-off**, which vanishes above the height `L` and below `-L`. -/
theorem lintegral_sq_mul_le {K A L : ℝ} {χ e w P Q : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hL0 : 0 < L)
    (hout : ∀ p : ℝ × ℝ, L ≤ |p.2| → χ p = 0) (hχ1 : ∀ p, χ p ∈ Icc (0 : ℝ) 1) (hK : 0 < K)
    (hA : 0 ≤ A)
    (hPc : ContinuousOn P (tsupport χ ∩ strip)) (hQc : ContinuousOn Q (tsupport χ ∩ strip))
    (hec : ContinuousOn e (tsupport χ ∩ strip))
    (hd : ∀ p ∈ tsupport χ, p.1 ∈ Ioo (0 : ℝ) 1 → DifferentiableAt ℝ P p ∧
      DifferentiableAt ℝ Q p ∧ e p = fderiv ℝ Q p (1, 0) - fderiv ℝ P p (0, 1))
    (hw : Measurable w) (hw0 : ∀ p, 0 ≤ w p)
    (hwA : ∫⁻ p in strip, ENNReal.ofReal (w p) ≤ ENNReal.ofReal A)
    (hpos : ∀ p ∈ tsupport χ ∩ strip, 0 ≤ e p + w p)
    (hP : ∀ p ∈ tsupport χ ∩ strip, P p ^ 2 ≤ K * (e p + w p))
    (hQ : ∀ p ∈ tsupport χ ∩ strip, Q p ^ 2 ≤ K * (e p + w p)) :
    ∫⁻ p in strip, ENNReal.ofReal (χ p ^ 2 * (e p + w p)) ≤
      ENNReal.ofReal (2 * A + 8 * K * (∫ p in Icc (0, -L) (1, L), gradSq χ p) +
        2 * ((∫ t, χ (1, t) ^ 2 * Q (1, t)) - ∫ t, χ (0, t) ^ 2 * Q (0, t))) := by
  set R : Set (ℝ × ℝ) := Icc (0, -L) (1, L) with hR
  have hRprod : R = Icc (0 : ℝ) 1 ×ˢ Icc (-L) L := (Icc_prod_Icc _ _ _ _).symm
  have hsub : R ⊆ strip := fun p hp => ⟨⟨hp.1.1, hp.2.1⟩, mem_univ _⟩
  have hcont : ∀ F : ℝ × ℝ → ℝ, ContinuousOn F (tsupport χ ∩ strip) →
      ∀ G : ℝ × ℝ → ℝ, Continuous G → (∀ p ∉ tsupport χ, G p = 0) →
      ContinuousOn (fun p => G p * F p) strip := by
    intro F hF G hG hG0 p hp
    by_cases hps : p ∈ tsupport χ
    · refine ((hG.continuousWithinAt.mul (hF p ⟨hps, hp⟩)).union ?_).mono
        (show strip ⊆ tsupport χ ∩ strip ∪ strip ∩ (tsupport χ)ᶜ by
          rw [inter_comm, ← inter_union_distrib_left]; simp)
      by_cases hc : p ∈ closure (strip ∩ (tsupport χ)ᶜ)
      · have : G p = 0 :=
          (isClosed_eq hG continuous_const).closure_subset_iff.2 (fun q hq => hG0 q hq.2) hc
        exact (continuousWithinAt_const (b := (0 : ℝ))).congr
          (fun q hq => by simp [hG0 q hq.2]) (by simp [this])
      · exact continuousWithinAt_of_notMem_closure hc
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_ |>.continuousWithinAt
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hps] with q hq
      simp [hG0 q hq]
  have hχd : Differentiable ℝ χ := hχ.differentiable one_ne_zero
  have hDv : ∀ v, Continuous fun p => fderiv ℝ χ p v := fun v =>
    (hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hD0 : ∀ v, ∀ p ∉ tsupport χ, fderiv ℝ χ p v = 0 := fun v p hp => by
    rw [image_eq_zero_of_notMem_tsupport (f := fderiv ℝ χ)
      fun h => hp (tsupport_fderiv_subset ℝ h)]; rfl
  have hsq0 : ∀ p ∉ tsupport χ, χ p ^ 2 = 0 := fun p hp => by
    simp [image_eq_zero_of_notMem_tsupport hp]
  set h : ℝ × ℝ → ℝ := fun p => χ p ^ 2 * e p + (2 * χ p * fderiv ℝ χ p (1, 0)) * Q p -
    (2 * χ p * fderiv ℝ χ p (0, 1)) * P p with hh
  have hχQ := hcont Q hQc _ (hχ.continuous.pow 2) hsq0
  have hχP := hcont P hPc _ (hχ.continuous.pow 2) hsq0
  have he_c := hcont e hec _ (hχ.continuous.pow 2) hsq0
  have hcQ := hcont Q hQc (fun p => 2 * χ p * fderiv ℝ χ p (1, 0))
    ((continuous_const.mul hχ.continuous).mul (hDv _)) fun p hp => by simp [hD0 _ p hp]
  have hcP := hcont P hPc (fun p => 2 * χ p * fderiv ℝ χ p (0, 1))
    ((continuous_const.mul hχ.continuous).mul (hDv _)) fun p hp => by simp [hD0 _ p hp]
  have hh_c : ContinuousOn h strip := (he_c.add hcQ).sub hcP
  classical
  have hle : ((0, -L) : ℝ × ℝ) ≤ (1, L) := ⟨zero_le_one, by linarith⟩
  have hder : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-L) L,
      HasFDerivAt (fun p => χ p ^ 2 * Q p) (fderiv ℝ (fun p => χ p ^ 2 * Q p) p) p ∧
      HasFDerivAt (fun p => -(χ p ^ 2 * P p)) (fderiv ℝ (fun p => -(χ p ^ 2 * P p)) p) p ∧
      fderiv ℝ (fun p => χ p ^ 2 * Q p) p (1, 0) +
        fderiv ℝ (fun p => -(χ p ^ 2 * P p)) p (0, 1) = h p := by
    intro p hp
    by_cases hps : p ∈ tsupport χ
    · obtain ⟨hdP, hdQ, hde⟩ := hd p hps hp.1
      have h₁ : HasFDerivAt (fun p => χ p ^ 2 * Q p) _ p :=
        ((hχd p).hasFDerivAt.pow 2).mul hdQ.hasFDerivAt
      have h₂ : HasFDerivAt (fun p => -(χ p ^ 2 * P p)) _ p :=
        (((hχd p).hasFDerivAt.pow 2).mul hdP.hasFDerivAt).neg
      refine ⟨h₁.differentiableAt.hasFDerivAt, h₂.differentiableAt.hasFDerivAt, ?_⟩
      rw [h₁.fderiv, h₂.fderiv, hh]
      simp [hde]
      ring
    · have hz : ∀ F : ℝ × ℝ → ℝ, (fun p => χ p ^ 2 * F p) =ᶠ[𝓝 p] fun _ => 0 := fun F => by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hps] with q hq
        simp [image_eq_zero_of_notMem_tsupport hq]
      have h₁ : HasFDerivAt (fun p => χ p ^ 2 * Q p) (0 : ℝ × ℝ →L[ℝ] ℝ) p :=
        (hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq (hz Q)
      have h₂ : HasFDerivAt (fun p => -(χ p ^ 2 * P p)) (-0 : ℝ × ℝ →L[ℝ] ℝ) p :=
        ((hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq (hz P)).neg
      refine ⟨h₁.differentiableAt.hasFDerivAt, h₂.differentiableAt.hasFDerivAt, ?_⟩
      rw [h₁.fderiv, h₂.fderiv, hh]
      simp [image_eq_zero_of_notMem_tsupport hps]
  set d₁ : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun p =>
    if p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-L) L then fderiv ℝ (fun p => χ p ^ 2 * Q p) p
    else h p • ContinuousLinearMap.fst ℝ ℝ ℝ with hd₁
  set d₂ : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun p =>
    if p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-L) L then fderiv ℝ (fun p => -(χ p ^ 2 * P p)) p else 0 with hd₂
  have hdiv : ∀ p, d₁ p (1, 0) + d₂ p (0, 1) = h p := fun p => by
    by_cases hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-L) L
    · simp only [hd₁, hd₂, if_pos hp]; exact (hder p hp).2.2
    · simp only [hd₁, hd₂, if_neg hp]; simp
  have hint : IntegrableOn h R := (hh_c.mono hsub).integrableOn_compact isCompact_Icc
  have key := integral_divergence_prod_Icc_of_hasFDerivAt_of_le (fun p => χ p ^ 2 * Q p)
    (fun p => -(χ p ^ 2 * P p)) d₁ d₂ (0, -L) (1, L) hle
    (hχQ.mono hsub) (hχP.mono hsub).neg
    (fun p hp => by simp only [hd₁, if_pos hp]; exact (hder p hp).1)
    (fun p hp => by simp only [hd₂, if_pos hp]; exact (hder p hp).2.1)
    (by simp only [hdiv]; exact hint)
  simp only [hdiv] at key
  have hline : ∀ c : ℝ, ∫ t in -L..L, χ (c, t) ^ 2 * Q (c, t) = ∫ t, χ (c, t) ^ 2 * Q (c, t) :=
    fun c => by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
      have : L ≤ |t| := by
        by_contra! hlt
        exact ht ⟨(abs_lt.1 hlt).1, (abs_lt.1 hlt).2.le⟩
      rw [hout (c, t) this]
      simp
  have hzero : ∫ p in R, h p =
      (∫ t, χ (1, t) ^ 2 * Q (1, t)) - ∫ t, χ (0, t) ^ 2 * Q (0, t) := by
    have e1 : ∀ x : ℝ, χ (x, L) = 0 := fun x => hout _ (by simp [abs_of_pos hL0])
    have e2 : ∀ x : ℝ, χ (x, -L) = 0 := fun x => hout _ (by simp [abs_of_pos hL0])
    rw [hR, key, hline, hline]
    simp [e1, e2]
  have he0 : ∀ p ∈ strip, 0 ≤ χ p ^ 2 * (e p + w p) := fun p hp => by
    by_cases hps : p ∈ tsupport χ
    · exact mul_nonneg (sq_nonneg _) (hpos p ⟨hps, hp⟩)
    · simp [hsq0 p hps]
  have hbound : ∀ p ∈ R, χ p ^ 2 * (e p + w p) ≤ 2 * h p + 2 * w p + 8 * K * gradSq χ p := by
    intro p hp
    by_cases hps : p ∈ tsupport χ
    · set X := fderiv ℝ χ p (1, 0)
      set Y := fderiv ℝ χ p (0, 1)
      have hQ' := hQ p ⟨hps, hsub hp⟩
      have hP' := hP p ⟨hps, hsub hp⟩
      have i₁ := mul_le_mul_of_nonneg_left hQ' (sq_nonneg (χ p))
      have i₂ := mul_le_mul_of_nonneg_left hP' (sq_nonneg (χ p))
      have i₃ : χ p ^ 2 * w p ≤ w p :=
        mul_le_of_le_one_left (hw0 p) (pow_le_one₀ (hχ1 p).1 (hχ1 p).2)
      refine le_of_mul_le_mul_left ?_ hK
      simp only [hh, gradSq]
      nlinarith [sq_nonneg (χ p * Q p + 4 * K * X), sq_nonneg (χ p * P p - 4 * K * Y)]
    · rw [hh, gradSq]
      simp only [image_eq_zero_of_notMem_tsupport hps]
      have := hw0 p
      have h1 : fderiv ℝ χ p = 0 := image_eq_zero_of_notMem_tsupport (f := fderiv ℝ χ)
        fun h => hps (tsupport_fderiv_subset ℝ h)
      simp [h1, this]
  have hwi : IntegrableOn w strip := ⟨hw.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hw0)]
    exact hwA.trans_lt ENNReal.ofReal_lt_top⟩
  have hwint : ∫ p in strip, w p ≤ A := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hw0) hw.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hA hwA
  have hgi : IntegrableOn (gradSq χ) R :=
    (continuous_gradSq hχ).continuousOn.integrableOn_compact isCompact_Icc
  have hei : IntegrableOn (fun p => χ p ^ 2 * (e p + w p)) R := by
    have h1 : IntegrableOn (fun p => χ p ^ 2 * e p) R :=
      (he_c.mono hsub).integrableOn_compact isCompact_Icc
    have h2 : IntegrableOn (fun p => χ p ^ 2 * w p) R :=
      (hwi.mono_set hsub).mono' ((hχ.continuous.measurable.pow_const 2).mul hw).aestronglyMeasurable
        (Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hw0 p))]
          exact mul_le_of_le_one_left (hw0 p) (pow_le_one₀ (hχ1 p).1 (hχ1 p).2))
    refine (h1.add h2).congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.add_apply]
    ring
  have i₁ : IntegrableOn (fun p => 2 * h p) R := hint.const_mul _
  have i₂ : IntegrableOn (fun p => 2 * w p) R := (hwi.mono_set hsub).const_mul _
  have i₃ : IntegrableOn (fun p => 8 * K * gradSq χ p) R := hgi.const_mul _
  have hmain : ∫ p in R, χ p ^ 2 * (e p + w p) ≤ 2 * A + 8 * K * (∫ p in R, gradSq χ p) +
      2 * ((∫ t, χ (1, t) ^ 2 * Q (1, t)) - ∫ t, χ (0, t) ^ 2 * Q (0, t)) :=
    calc ∫ p in R, χ p ^ 2 * (e p + w p) ≤ ∫ p in R, (2 * h p + 2 * w p + 8 * K * gradSq χ p) :=
          setIntegral_mono_on hei ((i₁.add i₂).add i₃) measurableSet_Icc hbound
      _ = 2 * (∫ p in R, h p) + 2 * (∫ p in R, w p) + 8 * K * ∫ p in R, gradSq χ p := by
          rw [integral_add (f := fun p => 2 * h p + 2 * w p) (i₁.add i₂) i₃, integral_add i₁ i₂,
            integral_const_mul, integral_const_mul, integral_const_mul]
      _ ≤ _ := by
          have h1 : ∫ p in R, w p ≤ A := (setIntegral_mono_set hwi (Eventually.of_forall hw0)
            (Eventually.of_forall hsub)).trans hwint
          rw [hzero]
          linarith
  have hmR : MeasurableSet R := measurableSet_Icc
  have hmS : MeasurableSet strip := measurableSet_Icc.prod MeasurableSet.univ
  calc ∫⁻ p in strip, ENNReal.ofReal (χ p ^ 2 * (e p + w p))
      = ∫⁻ p in R, ENNReal.ofReal (χ p ^ 2 * (e p + w p)) := by
        rw [← lintegral_indicator hmR, ← lintegral_indicator hmS]
        refine lintegral_congr fun p => ?_
        by_cases hpR : p ∈ R
        · rw [indicator_of_mem hpR, indicator_of_mem (hsub hpR)]
        rw [indicator_of_notMem hpR]
        by_cases hp : p ∈ strip
        · have : χ p = 0 := by
            by_contra hne
            have := lt_of_not_ge (mt (hout p) hne)
            exact hpR (hRprod ▸ ⟨hp.1, (abs_lt.1 this).1.le, (abs_lt.1 this).2.le⟩)
          rw [indicator_of_mem hp]
          simp [this]
        · rw [indicator_of_notMem hp]
    _ = ENNReal.ofReal (∫ p in R, χ p ^ 2 * (e p + w p)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hei ((ae_restrict_iff' hmR).2
          (Eventually.of_forall fun p hp => he0 p (hsub hp)))]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hmain

/-- Cut-offs in the height with bounded variation and small Dirichlet integral. -/
theorem exists_height_cutoff : ∃ M : ℝ, 0 ≤ M ∧ ∀ L : ℝ, 0 < L → ∃ τ : ℝ → ℝ, ContDiff ℝ 1 τ ∧
    (∀ t, τ t ∈ Icc (0 : ℝ) 1) ∧ (∀ t, |t| ≤ L → τ t = 1) ∧ (∀ t, 2 * L ≤ |t| → τ t = 0) ∧
      ∀ t, |deriv τ t| ≤ M / L := by
  obtain ⟨M, hM⟩ := exists_abs_deriv_profile_le
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine ⟨4 * M, by positivity, fun L hL => ⟨fun t => profile (t ^ 2 / L ^ 2),
    contDiff_profile.comp ((contDiff_id.pow 2).div_const _), fun t => profile_mem _, fun t ht => ?_,
    fun t ht => ?_, fun t => ?_⟩⟩
  · refine profile_eq_one ((div_le_one (by positivity)).2 (sq_le_sq.2 ?_))
    rwa [abs_of_pos hL]
  · refine profile_eq_zero ((le_div_iff₀ (by positivity)).2 ?_)
    rw [← sq_abs t]
    nlinarith
  · have hd : HasDerivAt (fun t : ℝ => profile (t ^ 2 / L ^ 2))
        (deriv profile (t ^ 2 / L ^ 2) * (2 * t / L ^ 2)) t := by
      have h1 := ((hasDerivAt_id t).pow 2).div_const (L ^ 2)
      have h2 := ((contDiff_profile.differentiable one_ne_zero) (t ^ 2 / L ^ 2)).hasDerivAt
      simpa [Function.comp_def] using h2.comp t h1
    rw [hd.deriv]
    by_cases h4 : 4 ≤ t ^ 2 / L ^ 2
    · rw [deriv_profile_eq_zero (.inr h4), zero_mul, abs_zero]
      positivity
    · have ht : |t| ≤ 2 * L := by
        by_contra! hlt
        refine h4 ((le_div_iff₀ (by positivity)).2 ?_)
        rw [← sq_abs t]
        nlinarith
      rw [abs_mul, abs_div, abs_mul, abs_two, abs_of_pos (show 0 < L ^ 2 by positivity)]
      calc |deriv profile (t ^ 2 / L ^ 2)| * (2 * |t| / L ^ 2) ≤ M * (2 * (2 * L) / L ^ 2) := by
            gcongr
            exact hM _
        _ = 4 * M / L := by field_simp; ring

/-- **The bound on the strip.** -/
theorem exists_lintegral_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {K A B : ℝ} {e w P Q : ℝ × ℝ → ℝ}
    {Z : Set (ℝ × ℝ)}, 0 < K → 0 ≤ A → 0 ≤ B → Z.Finite → (∀ z ∈ Z, z.1 ∈ Ioo (0 : ℝ) 1) →
    ContinuousOn P (strip \ Z) → ContinuousOn Q (strip \ Z) → ContinuousOn e (strip \ Z) →
    (∀ p ∉ Z, p.1 ∈ Ioo (0 : ℝ) 1 → DifferentiableAt ℝ P p ∧ DifferentiableAt ℝ Q p ∧
      e p = fderiv ℝ Q p (1, 0) - fderiv ℝ P p (0, 1)) →
    Measurable w → (∀ p, 0 ≤ w p) → ∫⁻ p in strip, ENNReal.ofReal (w p) ≤ ENNReal.ofReal A →
    (∀ p ∈ strip \ Z, 0 ≤ e p + w p) →
    (∀ p ∈ strip \ Z, P p ^ 2 ≤ K * (e p + w p) ∧ Q p ^ 2 ≤ K * (e p + w p)) →
    (∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → (∀ t, ψ t ∈ Icc (0 : ℝ) 1) →
      (∫ t, ψ t * Q (1, t)) - ∫ t, ψ t * Q (0, t) ≤ B * (1 + ∫ t, |deriv ψ t|)) →
    ∫⁻ p in strip, ENNReal.ofReal (e p + w p) ≤ ENNReal.ofReal (2 * A + C * B + 1) := by
  obtain ⟨M, hM0, hM⟩ := exists_height_cutoff
  refine ⟨2 * (1 + 8 * M), by positivity,
    fun {K A B e w P Q Z} hK hA hB hZ hZi hP hQ he hd hw hw0 hwA hpos hb hedge => ?_⟩
  -- the distance of the exceptional points from the edges
  obtain ⟨δ, hδ, hδZ⟩ : ∃ δ > 0, ∀ z ∈ Z, δ < z.1 ∧ δ < 1 - z.1 := by
    rcases Z.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    obtain ⟨z, hz, hmin⟩ := hZ.toFinset.exists_min_image (fun z : ℝ × ℝ => min z.1 (1 - z.1))
      ⟨hne.some, hZ.mem_toFinset.2 hne.some_mem⟩
    have hpos : 0 < min z.1 (1 - z.1) :=
      lt_min (hZi z (hZ.mem_toFinset.1 hz)).1 (sub_pos.2 (hZi z (hZ.mem_toFinset.1 hz)).2)
    refine ⟨min z.1 (1 - z.1) / 2, half_pos hpos, fun y hy => ?_⟩
    have := hmin y (hZ.mem_toFinset.2 hy)
    exact ⟨by linarith [min_le_left y.1 (1 - y.1)], by linarith [min_le_right y.1 (1 - y.1)]⟩
  set T : ℕ → Set (ℝ × ℝ) := fun m => strip ∩ {p | |p.2| ≤ m + 1} ∩
    {p | ∀ z ∈ hZ.toFinset, (δ / ((m : ℝ) + 1)) ^ 2 < distSq z p} with hT
  have hmono : Monotone T := fun i j hij p hp => by
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    have h1 : |p.2| ≤ (i : ℝ) + 1 := hp.1.2
    exact ⟨⟨hp.1.1, show |p.2| ≤ (j : ℝ) + 1 by linarith⟩,
      fun z hz => lt_of_le_of_lt (by gcongr) (hp.2 z hz)⟩
  have hbd : ∀ m, ∫⁻ p in T m, ENNReal.ofReal (e p + w p) ≤
      ENNReal.ofReal (2 * A + 2 * (1 + 8 * M) * B + 1) := fun m => by
    obtain ⟨L, hmL, hKL⟩ : ∃ L : ℝ, m + 1 ≤ L ∧ 128 * K * M ^ 2 ≤ L :=
      ⟨_, le_max_left _ _, le_max_right _ _⟩
    have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hmL
    obtain ⟨τ, hτ, hτ1, hτe, hτ0, hτd⟩ := hM L hL0
    obtain ⟨ω, hω, hω1, hωz, hωe, hωi, hωε⟩ := exists_puncture hZ.toFinset
      (δ := δ / ((m : ℝ) + 1)) (ε := 1 / (32 * K)) (by positivity) (by positivity)
    have hδm : δ / ((m : ℝ) + 1) ≤ δ := div_le_self hδ.le (by linarith [m.cast_nonneg (α := ℝ)])
    have hωedge : ∀ c t : ℝ, c = 0 ∨ c = 1 → ω (c, t) = 1 := fun c t hc => hωe _ fun z hz => by
      have h1 := hδZ z (hZ.mem_toFinset.1 hz)
      have h2 : δ ^ 2 < (c - z.1) ^ 2 := by
        rcases hc with rfl | rfl <;> nlinarith [h1.1, h1.2]
      have h3 : (δ / ((m : ℝ) + 1)) ^ 2 ≤ δ ^ 2 := by gcongr
      simp only [distSq]
      linarith [sq_nonneg (t - z.2)]
    set η : ℝ × ℝ → ℝ := fun p => τ p.2
    have hη : ContDiff ℝ 1 η := hτ.comp contDiff_snd
    have hsub : ∀ p ∈ tsupport (η * ω), p ∉ Z := fun p hp hz =>
      hωz p (hZ.mem_toFinset.2 hz) (tsupport_mul_subset_right hp)
    have hsub' : tsupport (η * ω) ∩ strip ⊆ strip \ Z := fun p hp => ⟨hp.2, hsub p hp.1⟩
    have hmain := lintegral_sq_mul_le (χ := η * ω) (L := 2 * L) (hη.mul hω) (by positivity)
      (fun p hp => by simp [η, hτ0 p.2 hp]) (fun p => ⟨mul_nonneg (hτ1 _).1 (hω1 p).1,
        mul_le_one₀ (hτ1 _).2 (hω1 p).1 (hω1 p).2⟩) hK hA (hP.mono hsub') (hQ.mono hsub')
      (he.mono hsub') (fun p hp hpi => hd p (hsub p hp) hpi) hw hw0 hwA
      (fun p hp => hpos p (hsub' hp)) (fun p hp => (hb p (hsub' hp)).1)
      fun p hp => (hb p (hsub' hp)).2
    set R : Set (ℝ × ℝ) := Icc (0, -(2 * L)) (1, 2 * L)
    have hR : volume.real R = 4 * L := by
      simp only [R, Measure.real]
      rw [← Icc_prod_Icc, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
        Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
        ENNReal.toReal_ofReal (by linarith)]
      ring
    have hgη : ∀ p, gradSq η p ≤ (M / L) ^ 2 := fun p => by
      have h1 : HasFDerivAt η (deriv τ p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
        ((hτ.differentiable one_ne_zero) p.2).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_snd
      rw [gradSq, h1.fderiv]
      simpa using sq_le_sq' (abs_le.1 (hτd p.2)).1 (abs_le.1 (hτd p.2)).2
    have hdir : ∫ p in R, gradSq (η * ω) p ≤ 1 / (8 * K) := by
      have hi : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ 1 f → IntegrableOn (gradSq f) R := fun hf =>
        (continuous_gradSq hf).continuousOn.integrableOn_compact isCompact_Icc
      have hc : IntegrableOn (fun _ : ℝ × ℝ => 2 * (M / L) ^ 2) R :=
        continuousOn_const.integrableOn_compact isCompact_Icc
      calc ∫ p in R, gradSq (η * ω) p ≤ ∫ p in R, (2 * (M / L) ^ 2 + 2 * gradSq ω p) :=
            setIntegral_mono_on (hi (hη.mul hω)) (hc.add ((hi hω).const_mul 2)) measurableSet_Icc
              fun p _ => (gradSq_mul_le (hη.differentiable one_ne_zero)
                (hω.differentiable one_ne_zero) (fun _ => hτ1 _) hω1 p).trans
                  (by linarith [hgη p])
        _ = 4 * L * (2 * (M / L) ^ 2) + 2 * ∫ p in R, gradSq ω p := by
            rw [integral_add hc ((hi hω).const_mul 2), setIntegral_const, hR, smul_eq_mul,
              integral_const_mul]
        _ ≤ 1 / (16 * K) + 2 * (1 / (32 * K)) := by
            have h1 : 4 * L * (2 * (M / L) ^ 2) = 8 * M ^ 2 / L := by field_simp; ring
            have h2 : 8 * M ^ 2 / L ≤ 1 / (16 * K) := by
              rw [div_le_div_iff₀ (by linarith) (by positivity)]
              linarith
            have h3 : ∫ p in R, gradSq ω p ≤ 1 / (32 * K) :=
              (setIntegral_le_integral hωi (Eventually.of_forall (gradSq_nonneg ω))).trans hωε
            linarith
        _ = 1 / (8 * K) := by field_simp; norm_num
    -- the edges
    set ψ : ℝ → ℝ := fun t => τ t ^ 2
    have hψd : ∀ t, |deriv ψ t| ≤ 2 * (M / L) := fun t => by
      have h1 : HasDerivAt ψ (2 * τ t * deriv τ t) t := by
        simpa using ((hτ.differentiable one_ne_zero) t).hasDerivAt.fun_pow 2
      rw [h1.deriv, abs_mul, abs_mul, abs_two, abs_of_nonneg (hτ1 t).1]
      have := mul_le_mul_of_nonneg_right (hτ1 t).2 (abs_nonneg (deriv τ t))
      linarith [hτd t]
    have hψs : ∀ t ∉ Icc (-(2 * L)) (2 * L), ψ t = 0 := fun t ht => by
      have : 2 * L ≤ |t| := by
        by_contra! hlt
        exact ht ⟨(abs_lt.1 hlt).1.le, (abs_lt.1 hlt).2.le⟩
      simp [ψ, hτ0 t this]
    have hψc : HasCompactSupport ψ := HasCompactSupport.intro isCompact_Icc hψs
    have hvar : ∫ t, |deriv ψ t| ≤ 8 * M := by
      have h0 : ∀ t ∉ Icc (-(2 * L)) (2 * L), |deriv ψ t| = 0 := fun t ht => by
        have : ψ =ᶠ[𝓝 t] fun _ => 0 := by
          filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with s hs using hψs s hs
        rw [this.deriv_eq]
        simp
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
      have hc : Continuous (deriv ψ) := (hτ.pow 2).continuous_deriv le_rfl
      calc ∫ t in Icc (-(2 * L)) (2 * L), |deriv ψ t| ≤
            ∫ _ in Icc (-(2 * L)) (2 * L), 2 * (M / L) :=
            setIntegral_mono_on (hc.abs.continuousOn.integrableOn_compact isCompact_Icc)
              (continuousOn_const.integrableOn_compact isCompact_Icc) measurableSet_Icc
              fun t _ => hψd t
        _ = 8 * M := by
            rw [setIntegral_const, Measure.real, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith),
              smul_eq_mul]
            field_simp
            ring
    have hb' := hedge ψ (hτ.pow 2) hψc fun t =>
      ⟨sq_nonneg _, pow_le_one₀ (hτ1 t).1 (hτ1 t).2⟩
    have hedge1 : (∫ t, (η * ω) (1, t) ^ 2 * Q (1, t)) - ∫ t, (η * ω) (0, t) ^ 2 * Q (0, t) ≤
        B * (1 + 8 * M) := by
      refine le_trans (le_of_eq ?_) (hb'.trans (by gcongr))
      simp [η, ψ, hωedge]
    have hmeas : MeasurableSet (T m) := by
      refine ((measurableSet_Icc.prod MeasurableSet.univ).inter
        (measurableSet_le continuous_snd.abs.measurable measurable_const)).inter ?_
      simp only [ofPred_forall]
      exact MeasurableSet.biInter hZ.toFinset.countable_toSet fun z _ =>
        measurableSet_lt measurable_const (continuous_distSq z).measurable
    calc ∫⁻ p in T m, ENNReal.ofReal (e p + w p)
        = ∫⁻ p in T m, ENNReal.ofReal ((η * ω) p ^ 2 * (e p + w p)) :=
          setLIntegral_congr_fun hmeas fun p hp => by
            have h1 : |p.2| ≤ (m : ℝ) + 1 := hp.1.2
            simp [η, hτe p.2 (h1.trans hmL), hωe p hp.2]
      _ ≤ ∫⁻ p in strip, ENNReal.ofReal ((η * ω) p ^ 2 * (e p + w p)) :=
          lintegral_mono_set fun p hp => hp.1.1
      _ ≤ _ := hmain
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 8 * K * ∫ p in R, gradSq (η * ω) p ≤ 1 := by
            calc 8 * K * ∫ p in R, gradSq (η * ω) p ≤ 8 * K * (1 / (8 * K)) := by gcongr
              _ = 1 := by field_simp
          linarith [show 2 * (1 + 8 * M) * B = 2 * (B * (1 + 8 * M)) by ring]
  have hae : (strip : Set (ℝ × ℝ)) =ᵐ[volume] ⋃ m, T m := by
    refine ae_eq_set.2 ⟨measure_mono_null ?_
      (by rw [Measure.volume_eq_prod]; exact hZ.measure_zero _), ?_⟩
    · rintro p ⟨hp, hpT⟩
      by_contra hpZ
      apply hpT
      have hpos : ∀ z ∈ hZ.toFinset, 0 < distSq z p := fun z hz => by
        have hne : p ≠ z := fun h => hpZ (h ▸ hZ.mem_toFinset.1 hz)
        simp only [distSq]
        rcases not_and_or.1 (mt (fun h : p.1 = z.1 ∧ p.2 = z.2 => Prod.ext h.1 h.2) hne)
          with h | h <;> positivity [sub_ne_zero.2 h]
      have hev : ∀ᶠ m : ℕ in atTop, ∀ z ∈ hZ.toFinset, (δ / ((m : ℝ) + 1)) ^ 2 < distSq z p := by
        refine (eventually_all_finset _).2 fun z hz => ?_
        have h1 : Tendsto (fun m : ℕ => (δ / ((m : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
          have := (tendsto_const_div_atTop_nhds_zero_nat δ).comp (tendsto_add_atTop_nat 1)
          simpa using this.pow 2
        exact h1.eventually_lt_const (hpos z hz)
      obtain ⟨n, hn⟩ := exists_nat_ge |p.2|
      obtain ⟨m, hm, hnm⟩ := (hev.and (eventually_ge_atTop n)).exists
      have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
      exact mem_iUnion.2 ⟨m, ⟨hp, show |p.2| ≤ (m : ℝ) + 1 by linarith⟩, hm⟩
    · rw [sdiff_eq_empty.2 (iUnion_subset fun m p hp => hp.1.1)]
      exact measure_empty
  rw [setLIntegral_congr hae, setLIntegral_iUnion_of_directed _ hmono.directed_le]
  exact iSup_le hbd

end BorderedFloer.Isotopy.StripEnergy
