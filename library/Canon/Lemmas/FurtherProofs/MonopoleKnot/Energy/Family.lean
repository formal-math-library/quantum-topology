/-
The bound of the energy of monopoles for a family of metrics and perturbations.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Equation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.FamilyTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.OtherMetric
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.SpinorIntegral
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Total

/-!
# The energy of monopoles in families

On a manifold with ends the energy of a monopole, inside and on the ends, is bounded by the values
of the functional on the slices of the ends.  The constants serve a compact set of metrics and
perturbations.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.exists_energy_le_until`: up to finite times.
* `FurtherProofs.MonopoleKnot.SpincBundle.exists_energy_le_until_of_form`: the same for bounded
  perturbations.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.exists_energy_le`: on the whole manifold.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

variable {κ : Type*} [Fintype κ] {Φ : κ → S.End} {τ : M → ℝ}
  (h : IsEndSystem τ fun k => (Φ k).toMetricEnd)
include h

/-- **The bound of the energy** up to finite times of the ends, for solutions of an equation whose
right side `r` has a square integral bounded by that of the spinor. -/
private theorem exists_energy_le_until_of_integral_le {G : Λ → T.Stretch}
    (hG : MetricFrame.IsSmoothFamily G) {K : Set Λ} (hK : IsCompact K) {R : ℝ} (hR : 1 < R)
    (C₁ : ℝ) : ∃ A > 0, ∃ C, ∀ l ∈ K, ∀ (v r : M → PairSpace) (b : κ → ℝ),
      S.pairs.IsSmooth v → (∀ k, R + 2 < b k) →
      (∀ x, τ x ≤ R + 2 → S.theory.equation (G l) v x + r x = 0) →
      ∫ x, stepCutoff (R + 1) (τ x) ^ 4 * ‖r x‖ ^ 2 ∂T.volume ≤
        C₁ * ∫ x, stepCutoff (R + 1) (τ x) ^ 4 * (1 + ‖(v x).snd‖ ^ 2) ∂T.volume →
      (∀ k t y, (Φ k).sign * t ∈ Icc (R - 1) (b k) →
        S.equation v ((Φ k).map (t, y)) + (Φ k).term 1 v ((Φ k).map (t, y)) = 0) →
      ∫ x in {x | τ x ≤ R}, (S.energyDensity (fun x => (v x).fst) x + ‖(v x).snd‖ ^ 4) ∂T.volume +
          ∑ k, ∫ s in R..b k, fieldInner (Φ k).datum.frame
            ((Φ k).gradient v ((Φ k).sign * s)) ((Φ k).gradient v ((Φ k).sign * s)) ≤
        A * (C - ∑ k, (Φ k).sign *
          (Φ k).datum.functional ((Φ k).slice v ((Φ k).sign * b k))) := by
  have hτ := h.contMDiff.continuous
  set χ : M → ℝ := fun x => stepCutoff (R + 1) (τ x)
  have hχ : ContMDiff I 𝓘(ℝ) ∞ χ := (contDiff_stepCutoff _).contMDiff.comp h.contMDiff
  have hχc : HasCompactSupport χ := HasCompactSupport.intro (h.isCompact_le (R + 1 + 1)) fun x hx =>
    stepCutoff_eq_zero (not_le.1 hx).le
  obtain ⟨D, hD⟩ := S.exists_integral_norm_spinor_pow_le hG hK hχ hχc C₁
  obtain ⟨c, hc, hcE⟩ := S.exists_energyDensity_le hG hK
    (h.isCompact_le (R + 1))
  set V := ∫ x, χ x ^ 4 ∂T.volume
  set B := max D (c * (|C₁| * (2 * V + D) + D))
  have h1 (ρ : ℝ) (hρ : 0 < ρ) := SpincBundle.exists_energy_le_until h (contDiff_stepCutoff ρ) hρ
    (fun s hs => stepCutoff_eq_one hs) (fun s hs => stepCutoff_eq_zero hs) (stepCutoff_nonneg ρ)
      (stepCutoff_le_one ρ) hc B
  obtain ⟨A₁, hA₁, E₁, hE₁⟩ := h1 R (by linarith)
  obtain ⟨A₂, hA₂, E₂, hE₂⟩ := h1 (R - 1) (by linarith)
  refine ⟨A₁ + A₂, add_pos hA₁ hA₂, (A₁ * E₁ + A₂ * E₂ + B) / (A₁ + A₂),
    fun l hl v r b hv hb hvb hr h2 => ?_⟩
  set e := S.energyDensity fun x => (v x).fst
  set q := S.chargeDensity fun x => (v x).fst
  set w : M → ℝ := fun x => ‖S.theory.equation (G l) v x‖ ^ 2
  set φ : M → ℝ := fun x => ‖(v x).snd‖
  have ha := (MetricBundle.isSmooth_prod.1 hv).1
  have he : Continuous e := (funext (energyDensity_lineForm ha) : _ = e) ▸
    QuaternionBundle.continuous_energyDensity (S.isConnection_lineForm ha)
  have hq : Continuous q := continuous_chargeDensity ha
  have hw : Continuous w := (continuous_iff_continuousAt.2 fun x =>
    (((S.stretch (G l)).isSmooth_equation (S.isSmooth_stretchPair _ hv)).isSmoothAt
      x).continuousAt_norm).pow 2
  have hφ : Continuous φ := continuous_iff_continuousAt.2 fun x =>
    ((MetricBundle.isSmooth_prod.1 hv).2.isSmoothAt x).continuousAt_norm
  have hφ' : Continuous fun x => φ x ^ 4 := hφ.pow 4
  -- the bound of the spinor
  have h3 : ∫ x, χ x ^ 4 * w x ∂T.volume ≤ C₁ * ∫ x, χ x ^ 4 * (1 + φ x ^ 2) ∂T.volume := by
    refine (congrArg (fun f : M → ℝ => ∫ x, f x ∂T.volume) (funext fun x => ?_)).trans_le hr
    rcases le_or_gt (R + 1 + 1) (τ x) with hx | hx
    · simp [χ, stepCutoff_eq_zero hx]
    · simp only [w]
      rw [eq_neg_of_add_eq_zero_left (hvb x (by linarith)), norm_neg]
  have h4 : ∫ x, χ x ^ 4 * φ x ^ 4 ∂T.volume ≤ D := hD l hl v hv h3
  have hI {f : M → ℝ} (hf : Continuous f) (h0 : ∀ x, R + 1 + 1 ≤ τ x → f x = 0) :
      Integrable f T.volume := hf.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (h.isCompact_le (R + 1 + 1)) fun x hx => h0 x (not_le.1 hx).le)
  have hχ4 (f : M → ℝ) (x : M) (hx : R + 1 + 1 ≤ τ x) : χ x ^ 4 * f x = 0 := by
    simp [χ, stepCutoff_eq_zero hx]
  have hIχ {f : M → ℝ} (hf : Continuous f) : Integrable (fun x => χ x ^ 4 * f x) T.volume :=
    hI ((hχ.continuous.pow 4).mul hf) (hχ4 f)
  have h5 : ∫ x, χ x ^ 4 * w x ∂T.volume ≤ |C₁| * (2 * V + D) := by
    have h6 : ∫ x, χ x ^ 4 * (1 + φ x ^ 2) ∂T.volume ≤ 2 * V + D := by
      refine (integral_mono (hIχ (continuous_const.add (hφ.pow 2)))
        ((hIχ continuous_const).add (hIχ hφ')) fun x => ?_).trans
          ((integral_add (hIχ continuous_const) (hIχ hφ')).trans_le
            (add_le_add ((integral_mul_const 2 _).trans (mul_comm _ _)).le h4))
      refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_eq (mul_add _ _ _)
      change 1 + φ x ^ 2 ≤ 2 + φ x ^ 4
      nlinarith [sq_nonneg (φ x ^ 2 - 1)]
    refine h3.trans (mul_le_mul (le_abs_self _) h6 (integral_nonneg fun x => ?_) (abs_nonneg _))
    positivity
  -- the energy
  have he0 (x : M) : 0 ≤ e x := Finset.sum_nonneg fun _ _ => by positivity
  have hη (ρ : ℝ) (hρ : ρ ≤ R) {f : M → ℝ} (hf : Continuous f) :
      Integrable (fun x => stepCutoff ρ (τ x) * f x) T.volume :=
    hI (((contDiff_stepCutoff ρ).continuous.comp hτ).mul hf) fun x hx => by
      rw [stepCutoff_eq_zero (by linarith), zero_mul]
  have h6 (ρ : ℝ) (hρ : ρ ≤ R) : ∫ x, stepCutoff ρ (τ x) * e x ∂T.volume ≤
      c * (B + 2 * ∫ x, stepCutoff ρ (τ x) * q x ∂T.volume) := by
    have i1 : Integrable (fun x => c * (χ x ^ 4 * w x + χ x ^ 4 * φ x ^ 4)) T.volume :=
      ((hIχ hw).add (hIχ hφ')).const_mul c
    have i2 := (hη ρ hρ hq).const_mul 2
    calc _ ≤ ∫ x, c * (c * (χ x ^ 4 * w x + χ x ^ 4 * φ x ^ 4) +
          2 * (stepCutoff ρ (τ x) * q x)) ∂T.volume := by
          refine integral_mono (hη ρ hρ he) ((i1.add i2).const_mul c) fun x => ?_
          rcases le_or_gt (τ x) (R + 1) with hx | hx
          · have h7 : χ x = 1 := stepCutoff_eq_one hx
            have h8 := mul_le_mul_of_nonneg_left (hcE l hl x hx v hv) (stepCutoff_nonneg ρ (τ x))
            have h9 : 0 ≤ w x + φ x ^ 4 := by positivity
            have h10 := mul_le_mul_of_nonneg_right (stepCutoff_le_one ρ (τ x))
              (mul_nonneg (mul_nonneg hc.le hc.le) h9)
            simp only [h7, one_pow, one_mul]
            refine h8.trans ?_
            linarith
          · simp only [stepCutoff_eq_zero (show ρ + 1 ≤ τ x by linarith), zero_mul]
            positivity
      _ = c * (c * (∫ x, χ x ^ 4 * w x ∂T.volume + ∫ x, χ x ^ 4 * φ x ^ 4 ∂T.volume) +
          2 * ∫ x, stepCutoff ρ (τ x) * q x ∂T.volume) := by
          rw [integral_const_mul, integral_add i1 i2, integral_const_mul,
            integral_add (hIχ hw) (hIχ hφ'), integral_const_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left ((mul_le_mul_of_nonneg_left
          (add_le_add h5 h4) hc.le).trans (le_max_right _ _)) _) hc.le
  have h7 (ρ : ℝ) (hρ : ρ ≤ R + 1) : ∫ x in {x | τ x ≤ ρ}, φ x ^ 4 ∂T.volume ≤ D := by
    refine (setIntegral_congr_fun (h.isCompact_le ρ).measurableSet fun x hx => ?_).trans_le
      ((setIntegral_le_integral (hIχ hφ') (ae_of_all _ fun x => ?_)).trans h4)
    · simp [χ, stepCutoff_eq_one (le_trans hx hρ)]
    · exact mul_nonneg (by positivity) (pow_nonneg (norm_nonneg _) 4)
  have h8 := hE₁ v b hv (fun k => by linarith [hb k])
    (fun k t y ht => h2 k t y ⟨by linarith [ht.1], ht.2⟩) ((h7 _ le_rfl).trans (le_max_left _ _))
      (h6 R le_rfl)
  have h9 := hE₂ v b hv (fun k => by linarith [hb k]) h2
    ((h7 _ (by linarith)).trans (le_max_left _ _)) (h6 (R - 1) (by linarith))
  set g : κ → ℝ → ℝ := fun k s => fieldInner (Φ k).datum.frame
    ((Φ k).gradient v ((Φ k).sign * s)) ((Φ k).gradient v ((Φ k).sign * s))
  have hg (k : κ) (s : ℝ) : 0 ≤ g k s := fieldInner_self_nonneg _ _
  have h10 : ∫ x in {x | τ x ≤ R}, (e x + φ x ^ 4) ∂T.volume ≤
      ∫ x, stepCutoff R (τ x) * e x ∂T.volume + D := by
    have hc := h.isCompact_le R
    rw [integral_add (he.continuousOn.integrableOn_compact hc)
      (hφ'.continuousOn.integrableOn_compact hc)]
    refine add_le_add ((setIntegral_congr_fun hc.measurableSet fun x hx => ?_).trans_le
      (setIntegral_le_integral (hη R le_rfl he) (ae_of_all _ fun x => ?_))) (h7 R (by linarith))
    · simp [stepCutoff_eq_one hx]
    · exact mul_nonneg (stepCutoff_nonneg _ _) (he0 x)
  have h11 (k : κ) : ∫ s in R..b k, g k s ≤ ∫ s in 0..b k, (1 - stepCutoff (R - 1) s) * g k s := by
    rw [intervalIntegral.integral_of_le (by linarith [hb k]),
      intervalIntegral.integral_of_le (by linarith [hb k])]
    refine (setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_).trans_le (setIntegral_mono_set
      (End.continuous_gradient (sub_pos.2 hR) hv (contDiff_stepCutoff _)
        fun s hs => stepCutoff_eq_one hs).integrableOn_Ioc (ae_of_all _ fun s =>
          mul_nonneg (sub_nonneg.2 (stepCutoff_le_one _ _)) (hg k s))
      (Ioc_subset_Ioc_left (by linarith)).eventuallyLE)
    simp [stepCutoff_eq_zero (show R - 1 + 1 ≤ s by linarith [hs.1])]
  have h12 (k : κ) : 0 ≤ ∫ s in 0..b k, (1 - stepCutoff R s) * g k s :=
    intervalIntegral.integral_nonneg (by linarith [hb k]) fun s _ =>
      mul_nonneg (sub_nonneg.2 (stepCutoff_le_one _ _)) (hg k s)
  have h13 : 0 ≤ ∫ x, stepCutoff (R - 1) (τ x) * e x ∂T.volume :=
    integral_nonneg fun x => mul_nonneg (stepCutoff_nonneg _ _) (he0 x)
  have h14 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h11 k
  have h15 := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => h12 k
  have h16 : D ≤ B := le_max_left _ _
  rw [mul_sub, mul_div_cancel₀ _ (by positivity)]
  linarith

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] [Fintype κ] in
/-- On the ends the equation is the one of the metric of the manifold. -/
private theorem equation_add_eq_zero {G : T.Stretch} {R : ℝ} (hR : 2 ≤ R)
    (hG : ∀ x, R - 2 < τ x → G.toFun x = 1) {v r : M → PairSpace} (hv : S.pairs.IsSmooth v)
    {b : κ → ℝ} (hvb : ∀ x, (∀ k, x ∈ (Φ k).map.target → τ x ≤ b k) →
      S.theory.equation G v x + r x = 0) {k : κ} {t : ℝ} (y : (Φ k).datum.Slice)
    (ht : (Φ k).sign * t ∈ Icc (R - 1) (b k)) :
    S.equation v ((Φ k).map (t, y)) + r ((Φ k).map (t, y)) = 0 := by
  have hy : (t, y) ∈ (Φ k).map.source := (Φ k).source_map ▸
    ⟨((Φ k).mem_times t).2 (by linarith [ht.1]), mem_univ _⟩
  have hx : τ ((Φ k).map (t, y)) = (Φ k).sign * t := h.apply_map k (t, y) hy
  have h1 := hvb ((Φ k).map (t, y)) fun k' hk' => by
    rcases eq_or_ne k' k with rfl | hkk
    · exact hx.trans_le ht.2
    · exact absurd ((Φ k).map.map_source hy) (disjoint_left.1 (h.disjoint hkk) hk')
  rwa [S.theory_equation_eq hv] at h1
  filter_upwards [h.contMDiff.continuous.continuousAt.eventually_const_lt
    (show R - 2 < τ ((Φ k).map (t, y)) by linarith [ht.1])] with z hz using hG z hz

/-- **The bound of the energy** of monopoles up to finite times of the ends. -/
theorem Family.exists_energy_le_until (P : S.Family Λ) (hP : P.IsAdapted Φ) {K : Set Λ}
    (hK : IsCompact K) : ∃ R₀, ∀ R ≥ R₀, ∃ A > 0, ∃ C, ∀ l ∈ K, ∀ (v : M → PairSpace)
      (b : κ → ℝ), S.pairs.IsSmooth v → (∀ k, R + 2 < b k) →
      (∀ x, (∀ k, x ∈ (Φ k).map.target → τ x ≤ b k) →
        S.theory.equation (P.metric l) v x + P.term l v x = 0) →
      ∫ x in {x | τ x ≤ R}, (S.energyDensity (fun x => (v x).fst) x + ‖(v x).snd‖ ^ 4) ∂T.volume +
          ∑ k, ∫ s in R..b k, fieldInner (Φ k).datum.frame
            ((Φ k).gradient v ((Φ k).sign * s)) ((Φ k).gradient v ((Φ k).sign * s)) ≤
        A * (C - ∑ k, (Φ k).sign *
          (Φ k).datum.functional ((Φ k).slice v ((Φ k).sign * b k))) := by
  obtain ⟨R₁, C₁, hC₁⟩ := P.exists_integral_mul_term_sq_le h hP hK
  obtain ⟨r, hr⟩ := id hP
  obtain ⟨r', hr'⟩ := P.isCompact_core.bddAbove_image h.contMDiff.continuous.continuousOn
  refine ⟨max (max R₁ (max r r')) 0 + 2, fun R hR => ?_⟩
  have hR' : R₁ ≤ R + 1 ∧ r < R - 1 ∧ r' ≤ R - 2 ∧ 2 ≤ R := by
    have h2 := le_max_left (max R₁ (max r r')) 0
    have h3 := le_max_right (max R₁ (max r r')) 0
    have h4 := le_max_left R₁ (max r r')
    have h5 := le_max_right R₁ (max r r')
    have h6 := le_max_left r r'
    have h7 := le_max_right r r'
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨A, hA, C, hAC⟩ := exists_energy_le_until_of_integral_le h P.isSmoothFamily_metric hK
    (show 1 < R by linarith) C₁
  refine ⟨A, hA, C, fun l hl v b hv hb hvb => hAC l hl v _ b hv hb
    (fun x hx => hvb x fun k _ => by linarith [hb k]) (hC₁ (contDiff_stepCutoff (R + 1)).continuous
      (fun s hs => stepCutoff_eq_one (hs.trans hR'.1)) (fun _ => stepCutoff_eq_zero) l hl v hv)
    fun k t y ht => ?_⟩
  rw [← hr k l v t y (by linarith [ht.1])]
  exact equation_add_eq_zero h hR'.2.2.2 (fun x hx => P.metric_eq_one l fun hx' =>
    (hr' (mem_image_of_mem τ hx')).not_gt (hR'.2.2.1.trans_lt hx)) hv hvb y ht

/-- **The bound of the energy** up to finite times of the ends, for monopoles whose perturbation is
bounded inside and is that of the ends there. -/
theorem exists_energy_le_until_of_form {G : Λ → T.Stretch}
    (hG : MetricFrame.IsSmoothFamily G) {Z : Set Λ} (hZ : IsCompact Z) {R : ℝ} (hR : 2 < R)
    (hGR : ∀ l ∈ Z, ∀ x, R - 2 ≤ τ x → (G l).toFun x = 1) (B : ℝ) : ∃ A > 0, ∃ C, ∀ l ∈ Z,
      ∀ (v r : M → PairSpace) (b : κ → ℝ), S.pairs.IsSmooth v → (∀ k, R + 2 < b k) →
      (∀ x, ‖r x‖ ≤ B) → (∀ x, (∀ k, x ∈ (Φ k).map.target → τ x ≤ b k) →
        S.theory.equation (G l) v x + r x = 0) →
      (∀ k t y, (Φ k).sign * t ∈ Icc (R - 1) (b k) →
        r ((Φ k).map (t, y)) = (Φ k).term 1 v ((Φ k).map (t, y))) →
      ∫ x in {x | τ x ≤ R}, (S.energyDensity (fun x => (v x).fst) x + ‖(v x).snd‖ ^ 4) ∂T.volume +
          ∑ k, ∫ s in R..b k, fieldInner (Φ k).datum.frame
            ((Φ k).gradient v ((Φ k).sign * s)) ((Φ k).gradient v ((Φ k).sign * s)) ≤
        A * (C - ∑ k, (Φ k).sign *
          (Φ k).datum.functional ((Φ k).slice v ((Φ k).sign * b k))) := by
  obtain ⟨A, hA, C, hAC⟩ := exists_energy_le_until_of_integral_le h hG hZ
    (show 1 < R by linarith) (B ^ 2)
  refine ⟨A, hA, C, fun l hl v r b hv hb hrB hvb hr => hAC l hl v r b hv hb
    (fun x hx => hvb x fun k _ => by linarith [hb k]) ?_ fun k t y ht => ?_⟩
  · have hφ : Continuous fun x => ‖(v x).snd‖ := continuous_iff_continuousAt.2 fun x =>
      ((MetricBundle.isSmooth_prod.1 hv).2.isSmoothAt x).continuousAt_norm
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
      (((((contDiff_stepCutoff _).continuous.comp h.contMDiff.continuous).pow 4).mul
        (continuous_const.add (hφ.pow 2))).integrable_of_hasCompactSupport
          (HasCompactSupport.intro (h.isCompact_le (R + 1 + 1)) fun x hx => ?_) |>.const_mul _)
      (ae_of_all _ fun x => ?_)
    · simp [stepCutoff_eq_zero (not_le.1 hx).le]
    · have h1 := pow_le_pow_left₀ (norm_nonneg _) (hrB x) 2
      have h2 := mul_nonneg (sq_nonneg B) (sq_nonneg ‖(v x).snd‖)
      exact (mul_le_mul_of_nonneg_left (show ‖r x‖ ^ 2 ≤ B ^ 2 * (1 + ‖(v x).snd‖ ^ 2) by linarith)
        (by positivity)).trans_eq (mul_left_comm _ _ _)
  · rw [← hr k t y ht]
    exact equation_add_eq_zero h hR.le (fun x hx => hGR l hl x hx.le) hv hvb y ht

/-- **The bound of the energy** of monopoles with limits. -/
theorem Family.exists_energy_le (P : S.Family Λ) (hP : P.IsAdapted Φ) {K : Set Λ}
    (hK : IsCompact K) : ∃ R₀, ∀ R ≥ R₀, ∃ A C, ∀ l ∈ K, ∀ (v : M → PairSpace) (ℓ : κ → ℝ),
      S.pairs.IsSmooth v → (∀ x, S.theory.equation (P.metric l) v x + P.term l v x = 0) →
      (∀ k, Tendsto (fun s => (Φ k).datum.functional ((Φ k).slice v ((Φ k).sign * s))) atTop
        (𝓝 (ℓ k))) →
      ∫ x in {x | τ x ≤ R}, (S.energyDensity (fun x => (v x).fst) x + ‖(v x).snd‖ ^ 4) ∂T.volume +
          ∑ k, ∫ s in Ioi R, fieldInner (Φ k).datum.frame
            ((Φ k).gradient v ((Φ k).sign * s)) ((Φ k).gradient v ((Φ k).sign * s)) ≤
        A * (C - ∑ k, (Φ k).sign * ℓ k) := by
  classical
  obtain ⟨R₀, hR₀⟩ := Family.exists_energy_le_until h P hP hK
  refine ⟨R₀, fun R hR => ?_⟩
  obtain ⟨A, -, C, hAC⟩ := hR₀ R hR
  refine ⟨A, C, fun l hl v ℓ hv hvl hℓ => ?_⟩
  set g : κ → ℝ → ℝ := fun k s => fieldInner (Φ k).datum.frame
    ((Φ k).gradient v ((Φ k).sign * s)) ((Φ k).gradient v ((Φ k).sign * s))
  have h1 (k : κ) : Tendsto (fun b => if IntegrableOn (g k) (Ioi R) then ∫ s in R..b, g k s else 0)
      atTop (𝓝 (∫ s in Ioi R, g k s)) := by
    split_ifs with h2
    · exact intervalIntegral_tendsto_integral_Ioi R h2 tendsto_id
    · rw [integral_undef h2]
      exact tendsto_const_nhds
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.add (tendsto_finsetSum _ fun k _ => h1 k))
    ((tendsto_const_nhds.sub (tendsto_finsetSum _ fun k _ => (hℓ k).const_mul (Φ k).sign)).const_mul
      A) ?_
  filter_upwards [eventually_gt_atTop (R + 2)] with b hb
  refine (add_le_add_right (Finset.sum_le_sum fun k _ => ?_) _).trans
    (hAC l hl v (fun _ => b) hv (fun _ => hb) fun x _ => hvl x)
  split_ifs
  · exact le_rfl
  · exact intervalIntegral.integral_nonneg (by linarith) fun s _ => fieldInner_self_nonneg _ _

end FurtherProofs.MonopoleKnot.SpincBundle
