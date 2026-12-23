/-
Gauge transformations between near connections tend to a sign at the end of a product.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.ClassOfCharge
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.LocalGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Decay
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.LineExhaustion
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductDecay
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Class
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symbol
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.ProductGap
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.SobolevGap
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.TwistedGauge

/-!
# The sign of a gauge transformation at an end

On the product of the line with a closed three-manifold let a connection be near another one, which
is constant far out and has no parallel functions on the slices.  If a transform is exponentially
close to that connection at an end, then the gauge transformation tends to `1` or to `-1` there.
So it can be replaced by one which is `1` outside of the end.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.exists_sign`: the sign.
* `FurtherProofs.PropertyP.IsProductPart.exists_gauge_eq`: the gauge transformation.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x}

/-- The derivative of the imaginary part of a gauge transformation. -/
theorem norm_covForm_im_le {A : Fin 4 → M → ℍ[ℝ]} {v : M → ℍ[ℝ]} {x : M}
    (hA : ∀ i, (A i x).re = 0) (hv : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) v x) (hv1 : ‖v x‖ = 1) :
    ‖covForm e A (fun x => (v x).im) x‖ ≤ ‖toForm (gaugeTransform e v A - A) x‖ := by
  have h1 : ∀ i, ‖covForm e A (fun x => (v x).im) x i‖ ≤
      ‖toForm (gaugeTransform e v A - A) x i‖ := fun i => by
    have h0 : v x ≠ 0 := norm_ne_zero_iff.1 (by simp [hv1])
    have h2 : frameDeriv e i (fun x => (v x).im) x =
        (v x * gaugeTransform e v A i x - A i x * v x).im := by
      rw [← frameDeriv_eq_of_gaugeTransform h0]
      exact frameDeriv_clm_apply e i imaginaryPart hv
    have h3 : covForm e A (fun x => (v x).im) x i =
        (v x * (gaugeTransform e v A i x - A i x)).im := by
      rw [covForm_apply, Ring.lie_def, h2]
      ext <;> simp [hA] <;> ring
    rw [h3]
    refine (norm_im_le _).trans_eq ?_
    rw [norm_mul, hv1, one_mul]
    rfl
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h1 i) 2)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N] [T2Space N] [ConnectedSpace N]
  {G : Type*} [Group G] [Countable G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ}
  {j : OpenPartialHomeomorph (ℝ × N) M} {A A₀ : Fin 4 → M → ℍ[ℝ]} {x : Fin 3 → N → ℍ[ℝ]}
  {v : M → ℍ[ℝ]} {r K a : ℝ}

/-- **The sign of a gauge transformation** at an end. -/
theorem IsProductPart.exists_sign (h : IsProductPart G f e univ τ R j)
    (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (ht' : IsTwist f q) (hA : IsConnection I q A) (hA₀ : IsConnection I q A₀) (hn : IsNear e A A₀)
    (hx : IsConnection J q x)
    (h0 : ∀ g, IsTwistedTest J q g → (∀ i y, covDeriv f x g i y = 0) → g = 0)
    (hxA : ∀ᶠ t in atTop, IsConstantAt R j A₀ x t) (hv : v ∈ gaugeGroup I q) (hr : 0 < r)
    (hvA : ∀ z, a ≤ τ z → ‖toForm (gaugeTransform e v A - A₀) z‖ ≤ K * Real.exp (-r * τ z)) :
    ∃ s : ℝ, s ^ 2 = 1 ∧ ∃ T, ∀ z, T ≤ τ z → 1 / 2 ≤ s * (v z).re := by
  set μ := frameVolume e
  have hτ := h.contMDiff_time
  have hτm := hτ.continuous.measurable
  have hvt := isTwisted_of_mem_gaugeGroup ht hv
  have hvd : ∀ z, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) v z := hv.1.mdifferentiable (by simp)
  set φ : M → ℍ[ℝ] := fun z => (v z).im with hφdef
  have hφ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ φ := imaginaryPart.contMDiff.comp hv.1
  have hφ1 : ∀ z, ‖φ z‖ ≤ 1 := fun z => (norm_im_le _).trans_eq (hv.2.1 z)
  obtain ⟨j₁, h₁, hj₁⟩ := h.exists_mono (isOpen_Ioi (a := (0 : ℝ))) (subset_univ _)
  -- the imaginary part is in the space `L²`
  obtain ⟨δ, C, hδ, H⟩ := h₁.isProductEnd.exists_eLpNorm_restrict_le hf he ht ht' hτm hx h0
  have hexp : Tendsto (fun t => K * Real.exp (-r * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hr))).const_mul K
  obtain ⟨t, ht0⟩ := eventually_atTop.1 ((hexp.eventually (ge_mem_nhds (NNReal.coe_pos.2 hδ))).and
    (hxA.and ((eventually_ge_atTop a).and (eventually_ge_atTop 0))))
  have hcov : ∀ z, ‖covForm e A φ z‖ ≤ ‖toForm (gaugeTransform e v A - A) z‖ := fun z =>
    norm_covForm_im_le (fun i => (hA i).2.1 z) (hvd z) (hv.2.1 z)
  have hm : MeasurableSet {z | t < τ z} := measurableSet_lt measurable_const hτm
  have hφ2 : MemLp φ 2 (μ.restrict {z | t < τ z}) := by
    obtain ⟨D, hD⟩ := h₁.isProductEnd.exists_eLpNorm_le_of_exp hf he hτm hr
    have h1 := hD (toForm (gaugeTransform e v A - A₀)) (Ioi t) |K| 0 0 measurableSet_Ioi
      (Ioi_subset_Ioi (ht0 t le_rfl).2.2.2) (abs_nonneg K) (fun z hz => ?_) 2 (by simp)
    · have h2 := H A A₀ v φ t (ht0 t le_rfl).2.2.2 hA (fun i s y hs => by
        rw [show ⇑j₁ = j from funext hj₁]
        exact ((ht0 s hs.le).2.1 y).2 i) hvt (fun z hz => ⟨hv.1 z, hv.2.1 z,
          (hvA z ((ht0 t le_rfl).2.2.1.trans hz.le)).trans (ht0 _ hz.le).1⟩) hφ
            (fun z => re_im _) (hvt.im ht.ne_zero)
      refine ⟨hφ.continuous.aestronglyMeasurable, h2.trans_lt (ENNReal.mul_lt_top (by simp) ?_)⟩
      refine (eLpNorm_mono (g := toForm (gaugeTransform e v A - A)) hcov).trans_lt ?_
      have h3 : toForm (gaugeTransform e v A - A) =
          toForm (gaugeTransform e v A - A₀) - toForm (A - A₀) := by
        rw [toForm_sub, toForm_sub, toForm_sub, sub_sub_sub_cancel_right]
      rw [h3]
      refine (eLpNorm_sub_le ?_ ?_ one_le_two).trans_lt (ENNReal.add_lt_top.2
        ⟨h1.trans_lt ENNReal.ofReal_lt_top, (hn.memLp_two.restrict _).2⟩)
      · exact ((hA.gaugeTransform ht he hv).continuous_toForm_sub hA₀).aestronglyMeasurable
      · exact (hn.memLp_two.restrict _).1
    · have hz' : t < τ z := hz
      rw [sub_zero, abs_of_nonneg ((ht0 t le_rfl).2.2.2.trans hz'.le)]
      refine (hvA z ((ht0 t le_rfl).2.2.1.trans hz'.le)).trans
        (mul_le_mul (le_abs_self K) (le_add_of_nonneg_left (Real.exp_pos _).le)
          (Real.exp_pos _).le (abs_nonneg K))
  -- it tends to zero
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : FormSpace, ‖w₀‖ = 1 := exists_norm_eq _ zero_le_one
  set χ : M → ℝ := fun z => Real.smoothTransition (τ z - t) with hχdef
  have hχ : ContMDiff I 𝓘(ℝ) ∞ χ :=
    Real.smoothTransition.contDiff.contMDiff.comp (hτ.sub contMDiff_const)
  set u : M → FormSpace := fun z => (χ z * ‖φ z‖ ^ 2) • w₀ with hudef
  have hu : ContMDiff I 𝓘(ℝ, FormSpace) ∞ u :=
    (hχ.mul ((contDiff_norm_sq ℝ).contMDiff.comp hφ)).smul contMDiff_const
  have hu0 : ∀ z, ‖u z‖ = χ z * ‖φ z‖ ^ 2 := fun z => by
    rw [hudef, norm_smul, hw₀, mul_one, Real.norm_of_nonneg]
    exact mul_nonneg (Real.smoothTransition.nonneg _) (sq_nonneg _)
  have hu1 : ∀ z, ‖u z‖ ≤ ‖{z | t < τ z}.indicator φ z‖ := fun z => by
    rw [hu0]
    rcases le_or_gt (τ z) t with hz | hz
    · rw [hχdef]
      simp only [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hz), zero_mul]
      exact norm_nonneg _
    · rw [indicator_of_mem (s := {z | t < τ z}) hz]
      refine (mul_le_of_le_one_left (sq_nonneg _) (Real.smoothTransition.le_one _)).trans ?_
      exact pow_le_of_le_one (norm_nonneg _) (hφ1 z) two_ne_zero
  have hu4 : MemLp u 4 μ := memLp_four_of_norm_le (((memLp_indicator_iff_restrict hm).2 hφ2).of_le
    hu.continuous.aestronglyMeasurable (ae_of_all _ hu1)) (C := 1) (ae_of_all _ fun z =>
      (hu1 z).trans ((norm_indicator_le_norm_self φ z).trans (hφ1 z)))
  obtain ⟨σ, hσ, hσT, hσt, -⟩ := h.exists_isExhaustion_hasTranslations he
  obtain ⟨D, hD⟩ := hn.exists_norm_le
  have hlim := hσT.tendsto_cocompact_of_memLp he hσ.contMDiff.continuous hσ.isCompact_le
    isDiracSymbol_deformationSymbol hu hu4 (R := t + 2) (B := 8 * (|K| + D)) fun z hz => by
      have ht0' := (ht0 t le_rfl).2.2.2
      have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD z)
      have h1 : ∀ i, ‖frameDeriv e i u z‖ ≤ 2 * (|K| + D) := fun i => by
        rcases hσt.pos_or_pos z (by linarith) with h2 | h2
        · have h3 := hσt.left z h2
          have h4 : u =ᶠ[𝓝 z] fun z => ContinuousLinearMap.toSpanSingleton ℝ w₀ (‖φ z‖ ^ 2) := by
            filter_upwards [(isOpen_lt continuous_const hτ.continuous).mem_nhds
              (show t + 1 < τ z by linarith)] with y hy
            have hy' : t + 1 < τ y := hy
            simp only [hudef, hχdef, Real.smoothTransition.one_of_one_le
              (show 1 ≤ τ y - t by linarith), one_mul]
            rfl
          have h5 := abs_frameDeriv_norm_sq_le hφ (abs_inner_frameDeriv_le (e := e) hA φ) i z
          have h6 : frameDeriv e i u z = frameDeriv e i (fun z => ‖φ z‖ ^ 2) z • w₀ := by
            rw [frameDeriv, h4.mfderiv_eq]
            exact frameDeriv_clm_apply e i (ContinuousLinearMap.toSpanSingleton ℝ w₀)
              (((contDiff_norm_sq ℝ).contMDiff.comp hφ).mdifferentiableAt (n := ∞) (by simp))
          have h7 : ‖covDeriv e A φ i z‖ ≤ |K| + D := by
            have h8 : toForm (gaugeTransform e v A - A) z =
                toForm (gaugeTransform e v A - A₀) z - toForm (A - A₀) z := by
              simp only [toForm_sub, Pi.sub_apply, sub_sub_sub_cancel_right]
            have h9 : K * Real.exp (-r * τ z) ≤ |K| := (mul_le_mul_of_nonneg_right (le_abs_self K)
              (Real.exp_pos _).le).trans (mul_le_of_le_one_right (abs_nonneg K)
                (Real.exp_le_one_iff.2 (by nlinarith)))
            refine (PiLp.norm_apply_le (covForm e A φ z) i).trans ((hcov z).trans ?_)
            rw [h8]
            exact (norm_sub_le _ _).trans (add_le_add ((hvA z (by
              linarith [(ht0 t le_rfl).2.2.1])).trans h9) (hD z))
          rw [h6, norm_smul, hw₀, mul_one, Real.norm_eq_abs]
          rw [abs_norm] at h5
          refine h5.trans ?_
          nlinarith [hφ1 z, norm_nonneg (φ z), norm_nonneg (covDeriv e A φ i z)]
        · have h3 := hσt.right z h2
          have h4 : u =ᶠ[𝓝 z] fun _ => 0 := by
            filter_upwards [(isOpen_lt hτ.continuous continuous_const).mem_nhds
              (show τ z < t by linarith)] with y hy
            have hy' : τ y < t := hy
            simp only [hudef, hχdef, Real.smoothTransition.zero_of_nonpos
              (show τ y - t ≤ 0 by linarith), zero_mul, zero_smul]
          have h5 : frameDeriv e i u z = 0 := by
            rw [frameDeriv, h4.mfderiv_eq]
            exact frameDeriv_fun_const e i _ z
          rw [h5, norm_zero]
          positivity
      refine (norm_sum_le _ _).trans ?_
      simp only [isDiracSymbol_deformationSymbol.norm_map]
      refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h2 : 1 ≤ 1 + ‖u z‖ + ‖u z‖ ^ 2 := by nlinarith [norm_nonneg (u z), sq_nonneg ‖u z‖]
      push_cast
      nlinarith [abs_nonneg K]
  obtain ⟨L, hL, hLu⟩ := mem_cocompact.1 (hlim.norm.eventually (gt_mem_nhds
    (show ‖(0 : FormSpace)‖ < 3 / 4 by rw [norm_zero]; norm_num)))
  obtain ⟨T, hT⟩ := (hL.image hτ.continuous).bddAbove
  -- so the real part has a sign
  have hre : ∀ z, max T t + 1 < τ z → 1 / 2 ≤ |(v z).re| := fun z hz => by
    have h1 : ‖u z‖ < 3 / 4 := hLu fun hzL => by
      linarith [hT (mem_image_of_mem τ hzL), le_max_left T t]
    have h2 := sq_re_add_sq_norm_im (v z)
    rw [hu0, hχdef] at h1
    simp only [Real.smoothTransition.one_of_one_le (show 1 ≤ τ z - t by
      linarith [le_max_right T t]), one_mul] at h1
    rw [hv.2.1 z] at h2
    refine abs_le_of_sq_le_sq ?_ (abs_nonneg _) |>.trans' (le_abs_self _)
    rw [sq_abs]
    linarith [show ‖φ z‖ = ‖(v z).im‖ from rfl]
  have hS : IsPreconnected {z | max T t + 1 < τ z} := by
    have h1 : j '' (Ioi (max T t + 1) ×ˢ univ) = {z | max T t + 1 < τ z} := by
      ext z
      refine ⟨?_, fun hz => ?_⟩
      · rintro ⟨p, hp, rfl⟩
        exact hp.1.trans_eq (h.height p (mem_univ _)).symm
      · obtain ⟨y, hy⟩ := h.exists_eq (mem_univ (τ z))
        exact ⟨(τ z, y), ⟨mem_Ioi.2 hz, mem_univ _⟩, hy⟩
    exact h1 ▸ (isPreconnected_Ioi.prod isPreconnected_univ).image j
      (j.continuousOn.mono fun p _ => h.mem_source (mem_univ _))
  have hc : Continuous fun z => (v z).re := Quaternion.continuous_re.comp hv.1.continuous
  obtain h1 | h1 := hS.eq_or_eq_neg_of_sq_eq hc.continuousOn hc.abs.continuousOn
    (fun z _ => (sq_abs _).symm) fun {z} hz => (one_half_pos.trans_le (hre z hz)).ne'
  · refine ⟨1, one_pow 2, max T t + 2, fun z hz => ?_⟩
    rw [one_mul]
    exact (hre z (by linarith)).trans_eq (h1 (by linarith [hz] : max T t + 1 < τ z)).symm
  · refine ⟨-1, by norm_num, max T t + 2, fun z hz => ?_⟩
    have h2 : (v z).re = -|(v z).re| := h1 (by linarith [hz] : max T t + 1 < τ z)
    linarith [hre z (by linarith)]

/-- **A gauge transformation which is one outside of an end** and has the same transform far out. -/
theorem IsProductPart.exists_gauge_eq (h : IsProductPart G f e univ τ R j)
    (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (ht' : IsTwist f q) (hA : IsConnection I q A) (hA₀ : IsConnection I q A₀) (hn : IsNear e A A₀)
    (hx : IsConnection J q x)
    (h0 : ∀ g, IsTwistedTest J q g → (∀ i y, covDeriv f x g i y = 0) → g = 0)
    (hxA : ∀ᶠ t in atTop, IsConstantAt R j A₀ x t) (hv : v ∈ gaugeGroup I q) (hr : 0 < r)
    (hvA : ∀ z, a ≤ τ z → ‖toForm (gaugeTransform e v A - A₀) z‖ ≤ K * Real.exp (-r * τ z))
    (b : ℝ) : ∃ g ∈ gaugeGroup I q, (∀ z, τ z ≤ b → g z = 1) ∧
      ∃ T, ∀ z, T ≤ τ z → ∀ i, gaugeTransform e g A i z = gaugeTransform e v A i z := by
  obtain ⟨s, hs, T, hT⟩ := h.exists_sign hf he ht ht' hA hA₀ hn hx h0 hxA hv hr hvA
  have hs0 : s ≠ 0 := fun hs0 => by simp [hs0] at hs
  have hs1 : ‖s‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg s) zero_le_one, Real.norm_eq_abs, sq_abs, hs, one_pow]
  have hτ := h.contMDiff_time
  obtain ⟨c, hTc, hbc⟩ : ∃ c, T ≤ c ∧ b ≤ c := ⟨max T b, le_max_left _ _, le_max_right _ _⟩
  set χ : M → ℝ := fun z => Real.smoothTransition (τ z - c) with hχdef
  have hχ : ContMDiff I 𝓘(ℝ) ∞ χ :=
    Real.smoothTransition.contDiff.contMDiff.comp (hτ.sub contMDiff_const)
  have hχ0 : ∀ z, τ z ≤ c → χ z = 0 := fun z hz =>
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hz)
  have hχ1 : ∀ z, c + 1 ≤ τ z → χ z = 1 := fun z hz =>
    Real.smoothTransition.one_of_one_le (by linarith)
  set w : M → ℍ[ℝ] := fun z => (1 - χ z) • (1 : ℍ[ℝ]) + (χ z * s) • v z with hwdef
  have hw : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ w :=
    ((contMDiff_const.sub hχ).smul contMDiff_const).add ((hχ.mul contMDiff_const).smul hv.1)
  have hw0 : ∀ z, w z ≠ 0 := fun z hz => by
    have h1 := congrArg (fun w : ℍ[ℝ] => w.re) hz
    simp only [hwdef, Quaternion.re_add, Quaternion.re_smul, Quaternion.re_one, Quaternion.re_zero,
      smul_eq_mul, mul_one] at h1
    rcases le_or_gt (τ z) c with h2 | h2
    · rw [hχ0 z h2] at h1
      linarith
    · have h3 := hT z (hTc.trans h2.le)
      have h4 : 0 ≤ χ z := Real.smoothTransition.nonneg _
      have h5 : χ z ≤ 1 := Real.smoothTransition.le_one _
      nlinarith
  have hwt : IsTwisted q w := fun g z => by
    have h1 : χ (g • z) = χ z := by simp only [hχdef, h.time_smul_line]
    simp only [hwdef, h1, isTwisted_of_mem_gaugeGroup ht hv g z, mul_add, add_mul, mul_smul_comm,
      smul_mul_assoc, mul_one, mul_inv_cancel₀ (ht.ne_zero g)]
  refine ⟨_, normalise_mem_gaugeGroup ht hw hw0 hwt, fun z hz => ?_, c + 2, fun z hz i => ?_⟩
  · simp [hwdef, hχ0 z (hz.trans hbc)]
  · have h1 : (fun z => ‖w z‖⁻¹ • w z) =ᶠ[𝓝 z] fun z => s • v z := by
      filter_upwards [(isOpen_lt continuous_const hτ.continuous).mem_nhds
        (show c + 1 < τ z by linarith)] with y hy
      have hy' : c + 1 < τ y := hy
      have h2 : w y = s • v y := by simp [hwdef, hχ1 y hy'.le]
      rw [h2, norm_smul, hs1, hv.2.1 y, one_mul, inv_one, one_smul]
    have h2 : frameDeriv e i (fun z => s • v z) z = s • frameDeriv e i v z :=
      frameDeriv_clm_apply e i (s • ContinuousLinearMap.id ℝ ℍ[ℝ])
        (hv.1.mdifferentiableAt (by simp))
    have h3 : (s • v z)⁻¹ = s⁻¹ • (v z)⁻¹ := by
      refine inv_eq_of_mul_eq_one_left ?_
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hs0, one_smul,
        inv_mul_cancel₀ (ne_zero_of_mem_gaugeGroup hv z)]
    rw [gaugeTransform_congr h1, gaugeTransform, gaugeTransform, h2, h3]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hs0, one_smul]

end FurtherProofs.PropertyP
