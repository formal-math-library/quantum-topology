/-
The normalised frame at all but a small mass of the points of a tiled disc.
-/
import Canon.Lemmas.Kleinian.Gluing.ChartMass
import Canon.Lemmas.Kleinian.Gluing.Frame
import Canon.Lemmas.Kleinian.Gluing.TypicalFrame
import Canon.Lemmas.Kleinian.Gluing.TypicalScales

/-!
# Typical points give normalised frames

An automorphic differential of mass at most one on a tiled disc, nearly aligned with an invariant
coefficient in the sense that the loss over a tile is at most `η`, is seen at all but `κ` of its
mass in a normalised frame with bounds that depend on `κ` alone.

## Main results

* `Kleinian.Gluing.chartDensity_enorm`: the density of a differential in the chart.
* `Kleinian.Gluing.exists_loss_density`: the loss as an invariant density.
* `Kleinian.Gluing.exists_typicalFrame`: the frames.
-/

open MeasureTheory Set Function Metric Complex Filter Kleinian.PoincareSeries Kleinian.Deformation
  Kleinian.Univalent
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups ComplexConjugate Topology

noncomputable section

namespace Kleinian.Gluing

/-- The density of a differential in the chart, as a real number. -/
theorem chartDensity_enorm (h φ : ℂ → ℂ) (τ : ℍ) :
    chartDensity h (‖φ ·‖ₑ) τ =
      ENNReal.ofReal (τ.im ^ 2 * ‖deriv h τ‖ ^ 2 * ‖φ (h τ)‖) := by
  simp only [chartDensity]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (sq_nonneg _), normSq_eq_norm_sq,
    ofReal_norm, mul_assoc]

variable {Γ : Type*} [Group Γ] [Countable Γ] {T : Γ → ℂ → ℂ} {V D : Set ℂ} {φ μ : ℂ → ℂ}

/-- **The loss as an invariant density.**  The loss of an automorphic differential against an
invariant coefficient is almost everywhere on the domain an invariant measurable density. -/
theorem exists_loss_density (htile : IsTiling T V D) (hφ : DifferentiableOn ℂ φ V)
    (hφT : ∀ a, ∀ z ∈ V, pullback (T a) φ z = φ z) (hμ : Measurable μ)
    (hμT : ∀ a, ∀ᵐ z, z ∈ V → μ (T a z) * conj (deriv (T a) z) = μ z * deriv (T a) z) :
    ∃ g : ℂ → ℝ≥0∞, Measurable g ∧
      (∀ a, ∀ z ∈ V, ENNReal.ofReal (normSq (deriv (T a) z)) * g (T a z) = g z) ∧
      ∀ S : Set ℂ, MeasurableSet S → S ⊆ V →
        ∫⁻ z in S, g z = ∫⁻ z in S, ENNReal.ofReal (‖φ z‖ - (μ z * φ z).re) := by
  classical
  set φ' : ℂ → ℂ := V.piecewise φ 0
  have hφ'm : Measurable φ' :=
    hφ.continuousOn.measurable_piecewise continuousOn_const htile.isOpen.measurableSet
  have hφ' : ∀ z ∈ V, φ' z = φ z := fun z hz => piecewise_eq_of_mem _ _ _ hz
  obtain ⟨g, hg, hge, hgT⟩ := exists_invariant_density htile
    (g := fun z => ENNReal.ofReal (‖φ' z‖ - (μ z * φ' z).re))
    ((hφ'm.norm.sub (Complex.measurable_re.comp (hμ.mul hφ'm))).ennreal_ofReal) fun a => by
      filter_upwards [hμT a] with z hz hzV
      rw [hφ' _ (htile.mapsTo a hzV), hφ' z hzV, ← ENNReal.ofReal_mul (normSq_nonneg _)]
      congr 1
      rw [mul_sub, ← re_ofReal_mul, ← hφT a z hzV, pullback, norm_mul, norm_pow,
        normSq_eq_norm_sq, mul_comm (‖deriv (T a) z‖ ^ 2)]
      congr 2
      rw [← normSq_eq_norm_sq, ← mul_conj]
      linear_combination (φ (T a z) * deriv (T a) z) * hz hzV
  refine ⟨g, hg, hgT, fun S hS hSV => setLIntegral_congr_fun_ae hS ?_⟩
  filter_upwards [hge] with z hz hzS
  rw [hz, hφ' z (hSV hzS)]

/-- **Frames at typical points.**  For every `κ` there are bounds `C` such that, on a tiled disc,
the frame is typical at the points outside a set where a differential of mass at most one has
mass at most `κ`, as soon as the loss over a tile is at most `η`. -/
theorem exists_typicalFrame {κ : ℝ≥0} (hκ : κ ≠ 0) :
    ∃ C : ℝ → ℝ, (∀ r, 0 ≤ C r) ∧ ∀ (Γ : Type*) [Group Γ] [Countable Γ] (T : Γ → ℂ → ℂ)
      (V D : Set ℂ) (h φ μ : ℂ → ℂ) (S : Set SL(2, ℂ)) (η : ℝ),
      0 < η → IsTiling T V D → DifferentiableOn ℂ h {z : ℂ | 0 < z.im} →
      InjOn h {z : ℂ | 0 < z.im} → h '' {z : ℂ | 0 < z.im} = V →
      DifferentiableOn ℂ φ V → (∀ a, ∀ z ∈ V, pullback (T a) φ z = φ z) →
      ∫⁻ z in D, ‖φ z‖ₑ ≤ 1 → Measurable μ → (∀ z, ‖μ z‖ ≤ 1) →
      (∀ a, ∀ᵐ z, z ∈ V → μ (T a z) * conj (deriv (T a) z) = μ z * deriv (T a) z) →
      (∀ g ∈ S, μ =ᵐ[volume] beltramiPullback g μ) →
      ∫⁻ z in D, ENNReal.ofReal (‖φ z‖ - (μ z * φ z).re) ≤ ENNReal.ofReal η →
      ∃ B : Set ℍ, MeasurableSet B ∧
        ∫⁻ z in (fun τ : ℍ => h τ) '' B ∩ D, ‖φ z‖ₑ ≤ κ ∧
        ∀ τ ∉ B, φ (h τ) ≠ 0 ∧ ∀ ha : frameScale h τ ≠ 0,
          TypicalFrame C η (frameConj (frameScale h τ) (h τ) ha '' S) (frameChart h τ h τ)
            (frameForm h τ φ) (frameCoefficient h τ φ μ) := by
  classical
  -- the exceptional mass at the integral radii and at small scales
  set κn : ℕ → ℝ≥0 := fun n => κ / 2 * (1 / 2) * (1 / 2) ^ n
  have hκn : ∀ n, κn n ≠ 0 := fun n => by positivity
  choose Cn hCn using fun n : ℕ => exists_typical_chart (n : ℝ) (hκn n)
  obtain ⟨K, hK⟩ := exists_typical_scales (κ := κ / 2) (div_ne_zero hκ two_ne_zero)
  -- the radii needed at each `r`
  choose Rs cs hcs hsup using fun r : {r : ℝ // r < 1} => exists_norm_frameForm_le r.2
  choose Rl hloss using fun r : {r : ℝ // r < 1} => exists_setLIntegral_frameLoss_le r.2
  obtain ⟨R₀, hR₀⟩ := exists_setLIntegral_ball_frameLoss_le
  set K' : ℝ := 2560 ^ 2 * (K + Cn ⌈R₀⌉₊)
  set C₁ : {r : ℝ // r < 1} → ℝ := fun r => cs r * Cn (⌈Rs r⌉₊ + 1) + Cn ⌈Rl r⌉₊
  set C : ℝ → ℝ := fun r => (if hr : r < 1 then C₁ ⟨r, hr⟩ else 0) + K'
  have hK' : 0 ≤ K' := by positivity
  have hC₁ : ∀ r, 0 ≤ C₁ r := fun r => by have := hcs r; positivity
  refine ⟨C, fun r => ?_, ?_⟩
  · simp only [C]
    split
    · exact add_nonneg (hC₁ _) hK'
    · linarith
  intro Γ _ _ T V D h φ μ S η hη htile hh hinj himage hφ hφT hφ1 hμ hμb hμT hμS hD
  obtain ⟨g, hg, hgT, hgeq⟩ := exists_loss_density htile hφ hφT hμ hμT
  set η' : ℝ≥0 := η.toNNReal
  have hη' : η' ≠ 0 := (Real.toNNReal_pos.2 hη).ne'
  have hgη : ∫⁻ z in D, g z ≤ η' := (hgeq D htile.measurableSet htile.subset).trans_le hD
  choose B hBm hBκ hB using fun n => hCn n Γ T V D h φ g η' htile hh hinj himage hφ hφT hφ1 hg
    hgT hgη
  obtain ⟨A, iso, hinvm, ψ, -, hdom, hψd, hψm, hψc, hinv, hmass⟩ :=
    exists_chartModel htile hh hinj himage hφ
  have hDimg : (fun τ : ℍ => h τ) '' ((fun τ : ℍ => h τ) ⁻¹' D) = D := by
    refine image_preimage_eq_of_subset fun z hz => ?_
    obtain ⟨w, hw, rfl⟩ := himage ▸ htile.subset hz
    exact ⟨⟨w, hw⟩, rfl⟩
  have hφinv : ∀ a, ∀ z ∈ V,
      ENNReal.ofReal (normSq (deriv (T a) z)) * ‖φ (T a z)‖ₑ = ‖φ z‖ₑ := fun a z hz => by
    rw [← hφT a z hz, enorm_pullback]
  have hψ1 : ∫⁻ τ in (fun τ : ℍ => h τ) ⁻¹' D,
      ENNReal.ofReal (τ.im ^ 2) * ‖ψ τ‖ₑ ≤ 1 := by
    refine le_trans (le_of_eq ?_) hφ1
    rw [lintegral_congr hψc, ← inter_univ ((fun τ : ℍ => h τ) ⁻¹' D), hmass univ .univ,
      inter_eq_right.2 (hDimg.symm.subset.trans (image_mono (subset_univ _)))]
  obtain ⟨B', hB'm, -, hB'κ, hB'⟩ := hK Γ _ ψ (chartDensity h g) η' hη' hdom hψd hψm
    (fun a τ => by rw [hψc, hψc, hinv _ hφinv]) hψ1 (measurable_chartDensity hh hg) (hinv _ hgT)
    (by rwa [setLIntegral_chartDensity hh hinj hg
      ((continuous_chart hh).measurable htile.measurableSet), hDimg])
  refine ⟨B' ∪ ⋃ n, B n, hB'm.union (.iUnion hBm), ?_, fun τ hτ => ?_⟩
  · rw [image_union, image_iUnion, union_inter_distrib_right, iUnion_inter]
    refine (lintegral_union_le _ _ _).trans
      ((add_le_add ?_ ((lintegral_iUnion_le _ _).trans (ENNReal.tsum_le_tsum hBκ))).trans
        (le_of_eq (?_ : ((κ / 2 : ℝ≥0) : ℝ≥0∞) + _ = _)))
    · rw [← hmass B' hB'm]
      simpa only [hψc] using hB'κ
    · have hs : HasSum κn (κ / 2) := by
        have h2 : HasSum (fun n : ℕ => (1 / 2 : ℝ≥0) ^ n) 2 := by
          rw [← NNReal.hasSum_coe]
          simpa using hasSum_geometric_two
        have := h2.mul_left (κ / 2 * (1 / 2))
        rwa [mul_assoc (κ / 2), show (1 / 2 : ℝ≥0) * 2 = 1 by norm_num, mul_one] at this
      rw [← ENNReal.coe_tsum hs.summable, hs.tsum_eq, ← ENNReal.coe_add, add_halves]
  simp only [mem_union, mem_iUnion, not_or, not_exists] at hτ
  obtain ⟨hτ', hτn⟩ := hτ
  have hne : φ (h τ) ≠ 0 := (hB 0 τ (hτn 0)).1
  refine ⟨hne, fun ha => ?_⟩
  set t : ℝ := τ.im ^ 2 * ‖deriv h τ‖ ^ 2 * ‖φ (h τ)‖
  have ht : 0 ≤ t := by positivity
  have hden : chartDensity h (‖φ ·‖ₑ) τ = ENNReal.ofReal t := chartDensity_enorm h φ τ
  have himgV : ∀ B₀ : Set ℍ, (fun σ : ℍ => h σ) '' B₀ ⊆ V := fun B₀ => image_subset_iff.2
    fun σ _ => himage ▸ mem_image_of_mem h σ.im_pos
  have hsetm : ∀ {B₀ : Set ℍ}, MeasurableSet B₀ → MeasurableSet ((fun σ : ℍ => h σ) '' B₀) :=
    fun hB₀ => hB₀.image_of_continuousOn_injOn (continuous_chart hh).continuousOn
      fun σ _ σ' _ e => UpperHalfPlane.ext (hinj σ.im_pos σ'.im_pos e)
  have hball : ∀ (R : ℝ) (n : ℕ), R ≤ n →
      ∫⁻ z in (fun w : ℍ => h w) '' ball τ R, ENNReal.ofReal (‖φ z‖ - (μ z * φ z).re) ≤
        ENNReal.ofReal (Cn n * η * t) := fun R n hn => by
    rw [← hgeq _ (hsetm measurableSet_ball) (himgV _)]
    refine (lintegral_mono_set (image_mono (ball_subset_ball hn))).trans
      ((hB n τ (hτn n)).2.2.trans (le_of_eq ?_))
    rw [hden, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, Real.coe_toNNReal _ hη.le,
      ← ENNReal.ofReal_mul (by positivity)]
  have himg : frameChart h τ h τ '' ball 0 1 = toFrame h τ '' V := himage ▸ image_frameChart
  refine ⟨differentiableOn_frameChart hh, injOn_frameChart ha hinj, frameChart_zero rfl,
    deriv_frameChart_self hh hinj τ, himg ▸ differentiableOn_frameForm hφ ha, frameForm_zero hne,
    fun r hr u hu => ?_, measurable_frameCoefficient hμ,
    fun z => norm_frameCoefficient_le hμb z, ?_, fun r hr => ?_, fun ρ hρ hρ' => ?_⟩
  · refine (hsup ⟨r, hr⟩ h φ τ (Cn (⌈Rs ⟨r, hr⟩⌉₊ + 1)) hh hinj hne (fun w hw => ?_) u hu).trans ?_
    · have hmem : w ∈ ball τ ((⌈Rs ⟨r, hr⟩⌉₊ + 1 : ℕ) : ℝ) := by
        rw [mem_ball]
        push_cast
        linarith [Nat.le_ceil (Rs ⟨r, hr⟩)]
      have := (hB _ τ (hτn _)).2.1 w hmem
      rw [chartDensity_enorm, hden, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul NNReal.zero_le_coe,
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
      exact this
    · simp only [C, dif_pos hr, C₁]
      linarith [NNReal.zero_le_coe (q := Cn ⌈Rl ⟨r, hr⟩⌉₊)]
  · rintro _ ⟨g', hg', rfl⟩
    exact frameCoefficient_eq_beltramiPullback ha (hμS g' hg')
  · refine (hloss ⟨r, hr⟩ h φ μ τ (Cn ⌈Rl ⟨r, hr⟩⌉₊ * η) hh hinj hne
      (hball _ _ (Nat.le_ceil _))).trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [C, dif_pos hr, C₁]
    have := hcs ⟨r, hr⟩
    nlinarith [mul_nonneg (mul_nonneg this.le (NNReal.zero_le_coe
      (q := Cn (⌈Rs ⟨r, hr⟩⌉₊ + 1)))) hη.le, mul_nonneg hK' hη.le,
      mul_nonneg (NNReal.zero_le_coe (q := Cn ⌈Rl ⟨r, hr⟩⌉₊)) hη.le]
  · refine (hR₀ h φ μ τ (K * η) (Cn ⌈R₀⌉₊ * η) hh hinj hne (by positivity) (by positivity)
      (fun ρ' hρ'' => ?_) (hball _ _ (Nat.le_ceil _)) ρ ⟨hρ, hρ'⟩).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · have hset : h '' ball (τ : ℂ) ρ' =
          (fun σ : ℍ => h σ) '' {σ : ℍ | dist (σ : ℂ) τ < ρ'} := by
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩
          have hwim : 0 < w.im := by
            have := (abs_le.1 ((abs_im_le_norm (w - τ)).trans (mem_ball_iff_norm.1 hw).le)).1
            rw [sub_im, UpperHalfPlane.coe_im] at this
            linarith [hρ''.2, τ.im_pos]
          exact ⟨⟨w, hwim⟩, hw, rfl⟩
        · rintro ⟨σ, hσ, rfl⟩
          exact ⟨σ, hσ, rfl⟩
      have hm : MeasurableSet {σ : ℍ | dist (σ : ℂ) τ < ρ'} :=
        measurableSet_lt (UpperHalfPlane.measurable_coe.dist measurable_const) measurable_const
      rw [hset, ← hgeq _ (hsetm hm) (himgV _), ← setLIntegral_chartDensity hh hinj hg hm]
      refine (hB' τ hτ' ρ' hρ''.1 hρ''.2).trans (le_of_eq ?_)
      rw [hψc, hden, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, Real.coe_toNNReal _ hη.le,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    · have h0 : K' ≤ C 0 := by
        simp only [C, dif_pos zero_lt_one]
        linarith [hC₁ ⟨0, zero_lt_one⟩]
      calc 2560 ^ 2 * (K * η + Cn ⌈R₀⌉₊ * η) * ρ ^ 2 = K' * η * ρ ^ 2 := by simp only [K']; ring
        _ ≤ C 0 * η * ρ ^ 2 := by gcongr

end Kleinian.Gluing
