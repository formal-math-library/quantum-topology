import Canon.Lemmas.FloerAnalysis.LP.Embedding
import Canon.Lemmas.FloerAnalysis.LP.SobolevBasic
import Canon.Lemmas.Links2.PuncturedStrip.Metric
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Morrey's inequality on the strip with boundary punctures

A map of class `W^{1,p}`, `p > 2`, on the strip with boundary punctures is bounded by its norm for a
metric with strip-like ends: around each point there is a square of bounded size in this metric.

## Main results

* `morrey_of_hasWeakPartial`: Morrey's inequalities for weak partial derivatives on a compact convex
  set.
* `exists_enorm_le`: the value at a point is at most a constant times the norm on a small ball.
* `exists_boundedContinuousFunction`: sections of class `W^{1,p}` are bounded continuous maps.
-/

open FloerAnalysis FloerAnalysis.LP MeasureTheory Set Filter ContinuousLinearMap
open scoped BoundedContinuousFunction ENNReal Real Topology Convolution

noncomputable section

namespace Published2.PuncturedStrip.Morrey

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {p : ℝ≥0∞}

attribute [local instance] isAddHaarMeasure_volume_plane

/-- Morrey's inequalities for a continuous map with weak partial derivatives in `L^p`, `2 < p < ∞`,
on a neighbourhood `U` of a compact convex set `D`: for the values and for their differences. -/
theorem morrey_of_hasWeakPartial {U D : Set (ℝ × ℝ)} (hU : MeasurableSet U)
    (hD : IsCompact D) (hDc : Convex ℝ D) (hD0 : (interior D).Nonempty) (hDU : D ⊆ interior U)
    {R : ℝ} (hR : ∀ x ∈ D, ∀ y ∈ D, ‖y - x‖ ≤ R) (hp : 2 < p) (hp' : p ≠ ∞) {u g₁ g₂ : ℝ × ℝ → V}
    (hc : ContinuousOn u D) (hu : MemLp u p (volume.restrict U))
    (hg₁ : MemLp g₁ p (volume.restrict U)) (hg₂ : MemLp g₂ p (volume.restrict U))
    (h₁ : HasWeakPartial U (1, 0) u g₁) (h₂ : HasWeakPartial U (0, 1) u g₂) :
    (∀ x ∈ D, ‖u x‖ₑ ≤ volume D ^ (-(1 / p.toReal)) * (eLpNorm u p (volume.restrict D) +
      ENNReal.ofReal (R * (p.toReal / (p.toReal - 2))) *
        (eLpNorm g₁ p (volume.restrict D) + eLpNorm g₂ p (volume.restrict D)))) ∧
    ∀ x ∈ D, ∀ y ∈ D, ‖u y - u x‖ₑ ≤ ENNReal.ofReal (4 * (p.toReal / (p.toReal - 2)) *
        R ^ (2 / p.toReal) * ‖y - x‖ ^ (1 - 2 / p.toReal)) * volume D ^ (-(1 / p.toReal)) *
          (eLpNorm g₁ p (volume.restrict D) + eLpNorm g₂ p (volume.restrict D)) := by
  have hp1 : 1 < p := (by norm_num : (1 : ℝ≥0∞) < 2).trans hp
  have hq : 2 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hp').2 hp
  have hrank : (Module.finrank ℝ (ℝ × ℝ) : ℝ) = 2 := by norm_num
  have hDm := hD.measurableSet
  have hind : ∀ {w : ℝ × ℝ → V}, MemLp w p (volume.restrict U) → MemLp (U.indicator w) p volume :=
    fun hw => (memLp_indicator_iff_restrict hU).2 hw
  set φ : ℕ → ContDiffBump (0 : ℝ × ℝ) := fun k =>
    ⟨1 / (2 * (k + 1)), 1 / (k + 1), by positivity, by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]⟩
  have hφ : Tendsto (fun k => (φ k).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set mol : (ℝ × ℝ → V) → ℕ → ℝ × ℝ → V := fun w k =>
    (φ k).normed volume ⋆[lsmul ℝ ℝ, volume] U.indicator w
  have hDU' : D ⊆ U := hDU.trans interior_subset
  have hsmooth : ∀ {w : ℝ × ℝ → V}, MemLp w p (volume.restrict U) → ∀ k, ContDiff ℝ 1 (mol w k) :=
    fun hw k => ((φ k).hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
      (lsmul ℝ ℝ) ((φ k).contDiff_normed (n := 1)) ((hind hw).locallyIntegrable hp1.le)
  have hmol : ∀ {w : ℝ × ℝ → V}, MemLp w p (volume.restrict U) →
      Tendsto (fun k => eLpNorm (mol w k - w) p (volume.restrict D)) atTop (𝓝 0) := fun {w} hw =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_eLpNorm_normed_convolution_sub hφ hp1.le hp' (hind hw)) (fun _ => zero_le)
      fun k => (eLpNorm_congr_ae (EventuallyEq.rfl.sub (by
        filter_upwards [ae_restrict_mem hDm] with x hx
        exact (indicator_of_mem (hDU' hx) w).symm))).trans_le
          (eLpNorm_mono_measure _ Measure.restrict_le_self)
  -- the differential as a function of the two partial derivatives
  set T : V × V →L[ℝ] (ℝ × ℝ) →L[ℝ] V :=
    (smulRightL ℝ (ℝ × ℝ) V (fst ℝ ℝ ℝ)).comp (fst ℝ V V)
      + (smulRightL ℝ (ℝ × ℝ) V (snd ℝ ℝ ℝ)).comp (snd ℝ V V)
  have hT : ∀ a b : V, ∀ x : ℝ × ℝ, T (a, b) x = x.1 • a + x.2 • b := fun a b x => by simp [T]
  have hTle : ∀ a b : ℝ × ℝ → V, AEStronglyMeasurable a (volume.restrict D) →
      AEStronglyMeasurable b (volume.restrict D) → eLpNorm (fun x => T (a x, b x)) p
        (volume.restrict D) ≤ eLpNorm a p (volume.restrict D) + eLpNorm b p (volume.restrict D) :=
    fun a b ha hb => by
      refine (eLpNorm_mono_real (g := fun x => ‖a x‖ + ‖b x‖) fun x =>
        opNorm_le_bound _ (by positivity) fun y => ?_).trans
          ((eLpNorm_add_le ha.norm hb.norm hp1.le).trans_eq (by rw [eLpNorm_norm, eLpNorm_norm]))
      rw [hT, add_mul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, mul_comm ‖y.1‖, mul_comm ‖y.2‖]
      gcongr
      · exact norm_fst_le y
      · exact norm_snd_le y
  have hνσ : volume.restrict D ≤ volume.restrict U := Measure.restrict_mono_set volume hDU'
  have hGm : MemLp (fun x => T (g₁ x, g₂ x)) p (volume.restrict D) :=
    ⟨T.continuous.comp_aestronglyMeasurable ((hg₁.1.mono_measure hνσ).prodMk
      (hg₂.1.mono_measure hνσ)), (hTle g₁ g₂ (hg₁.1.mono_measure hνσ)
        (hg₂.1.mono_measure hνσ)).trans_lt (ENNReal.add_lt_top.2
          ⟨(hg₁.mono_measure hνσ).2, (hg₂.mono_measure hνσ).2⟩)⟩
  obtain ⟨δ, hδ, hδU⟩ := hD.exists_cthickening_subset_open isOpen_interior hDU
  have hG : Tendsto (fun k => eLpNorm (fderiv ℝ (mol u k) - fun x => T (g₁ x, g₂ x)) p
      (volume.restrict D)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hmol hg₁).add (hmol hg₂)) (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hφ.eventually (eventually_lt_nhds hδ)] with k hk
    have hmm : ∀ {w : ℝ × ℝ → V}, MemLp w p (volume.restrict U) →
        AEStronglyMeasurable (mol w k - w) (volume.restrict D) := fun {w} hw =>
      (hsmooth hw k).continuous.aestronglyMeasurable.sub (hw.1.mono_measure hνσ)
    refine le_of_eq_of_le (eLpNorm_congr_ae ?_) (hTle _ _ (hmm hg₁) (hmm hg₂))
    filter_upwards [ae_restrict_mem hDm] with x hx
    have hball : Metric.closedBall x (φ k).rOut ⊆ interior U :=
      ((Metric.closedBall_subset_closedBall hk.le).trans
        (Metric.closedBall_subset_cthickening hx δ)).trans hδU
    have d₁ := fderiv_mollified_eq_of_hasWeakPartial hU h₁
      ((hind hu).locallyIntegrable hp1.le) (φ k) hball
    have d₂ := fderiv_mollified_eq_of_hasWeakPartial hU h₂
      ((hind hu).locallyIntegrable hp1.le) (φ k) hball
    refine ContinuousLinearMap.ext fun z => ?_
    have hz : z = z.1 • ((1, 0) : ℝ × ℝ) + z.2 • ((0, 1) : ℝ × ℝ) := by simp
    simp only [Pi.sub_apply, sub_apply, hT]
    conv_lhs => rw [hz, map_add, map_smul, map_smul, d₁, d₂]
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add,
      smul_sub]
    abel
  obtain ⟨v, hv, -, hae, hsup, hhol⟩ := exists_continuous_of_tendsto_eLpNorm hDc hDm hR hp1 hp'
    (by rw [hrank]; exact hq)
    ((isOpen_interior.measure_pos volume hD0).trans_le (measure_mono interior_subset)).ne'
    (fun k x _ => (((hsmooth hu k).differentiable one_ne_zero) x).hasFDerivAt.hasFDerivWithinAt)
    (fun k => ((hsmooth hu k).continuous_fderiv one_ne_zero).continuousOn)
    (hu.mono_measure hνσ) hGm (hmol hu) hG
  have huv : EqOn u v D := Measure.eqOn_of_ae_eq hae hc hv
    (subset_closure.trans (hDc.closure_interior_eq_closure_of_nonempty_interior hD0).ge)
  have hT' := hTle g₁ g₂ (hg₁.1.mono_measure hνσ) (hg₂.1.mono_measure hνσ)
  rw [hrank] at hsup hhol
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · rw [huv hx]
    refine (hsup x hx).trans ?_
    gcongr
  · rw [huv hx, huv hy]
    refine (hhol x hx y hy).trans ?_
    gcongr

variable {P₀ P₁ : Finset ℝ}

theorem Ioo_prod_univ_subset_domain : Ioo 0 1 ×ˢ univ ⊆ domain P₀ P₁ := fun y hy => by
  refine ⟨⟨⟨hy.1.1.le, hy.1.2.le⟩, trivial⟩, ?_⟩
  rintro (h | h)
  · exact hy.1.1.ne' h.1
  · exact hy.1.2.ne h.1

theorem dist_complex_le (x y : ℝ × ℝ) :
    dist (y.1 + y.2 * Complex.I) (x.1 + x.2 * Complex.I) ≤ 2 * ‖y - x‖ := by
  rw [dist_eq_norm, show (y.1 + y.2 * Complex.I - (x.1 + x.2 * Complex.I) : ℂ) =
    ((y - x).1 : ℝ) + ((y - x).2 : ℝ) * Complex.I by push_cast [Prod.fst_sub, Prod.snd_sub]; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, two_mul]
  exact add_le_add (norm_fst_le _) (norm_snd_le _)

/-- The conformal factor is at least a constant over the distance to a puncture. -/
theorem inv_factor_le {x y : ℝ × ℝ} (hx : x ∈ domain P₀ P₁)
    (hy : y ∈ {0} ×ˢ (P₀ : Set ℝ) ∪ {1} ×ˢ P₁) : (factor P₀ P₁ x)⁻¹ ≤ 8 * ‖x - y‖ := by
  have hy' := mem_punctures.2 hy
  have hd := infDist_pos hx ⟨_, hy'⟩
  have h1 := (Metric.infDist_le_dist_of_mem hy').trans (dist_complex_le y x)
  refine (inv_anti₀ (by positivity) (le_max_right 1 _)).trans ?_
  rw [inv_inv]
  nlinarith [Real.pi_le_four, norm_nonneg (x - y)]

/-- The conformal factor changes by at most two on the ball of radius `1 / (16 ρ)`. -/
theorem factor_le_two_mul {x y : ℝ × ℝ} (hx : x ∈ domain P₀ P₁)
    (hy : ‖y - x‖ ≤ (16 * factor P₀ P₁ x)⁻¹) :
    factor P₀ P₁ y ≤ 2 * factor P₀ P₁ x ∧ factor P₀ P₁ x ≤ 2 * factor P₀ P₁ y := by
  set S := punctures P₀ P₁ with hS
  have hf : ∀ z, factor P₀ P₁ z = max 1 (π * Metric.infDist (z.1 + z.2 * Complex.I) S)⁻¹ :=
    fun _ => rfl
  rcases S.eq_empty_or_nonempty with h0 | h0
  · simp [hf, h0]
  have hd := infDist_pos hx h0
  have h1 := one_le_factor (P₀ := P₀) (P₁ := P₁) x
  have h2 : (π * Metric.infDist (x.1 + x.2 * Complex.I) S)⁻¹ ≤ factor P₀ P₁ x := le_max_right _ _
  have h3 := dist_complex_le x y
  rw [← hS] at hd
  set d := Metric.infDist (x.1 + x.2 * Complex.I) S
  set e := Metric.infDist (y.1 + y.2 * Complex.I) S
  have h4 : e ≤ d + dist (y.1 + y.2 * Complex.I) (x.1 + x.2 * Complex.I) :=
    Metric.infDist_le_infDist_add_dist
  have h5 : d ≤ e + dist (y.1 + y.2 * Complex.I) (x.1 + x.2 * Complex.I) := by
    rw [dist_comm]
    exact Metric.infDist_le_infDist_add_dist
  have h6 : 2 * (16 * factor P₀ P₁ x)⁻¹ ≤ d / 2 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)] at h2
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [Real.pi_le_four, mul_pos hd (one_pos.trans_le h1)]
  have he : d / 2 ≤ e := by linarith
  have he0 : 0 < e := (half_pos hd).trans_le he
  have h7 : (π * e)⁻¹ ≤ 2 * (π * d)⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  have h8 : (π * d)⁻¹ ≤ 2 * (π * e)⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  refine ⟨max_le (by linarith) (by linarith), ?_⟩
  rw [hf x, hf y, mul_max_of_nonneg _ _ zero_le_two]
  exact max_le (le_max_of_le_left (by norm_num)) (le_max_of_le_right h8)

/-- On a subset of the domain on which the conformal factor is at least `r`, the Lebesgue measure is
at most the area over `r ^ 2`. -/
theorem volume_restrict_le {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) (hD' : D ⊆ domain P₀ P₁)
    {r : ℝ} (hr : 0 < r) (h : ∀ x ∈ D, r ≤ factor P₀ P₁ x) :
    volume.restrict D ≤ (ENNReal.ofReal (r ^ 2))⁻¹ • (area P₀ P₁ (factor P₀ P₁)).restrict D := by
  have h1 : ENNReal.ofReal (r ^ 2) • volume.restrict D ≤
      (area P₀ P₁ (factor P₀ P₁)).restrict D := by
    rw [area, restrict_withDensity hD, Measure.restrict_restrict hD, inter_eq_left.2 hD',
      ← withDensity_const]
    refine withDensity_mono ?_
    filter_upwards [ae_restrict_mem hD] with x hx
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.le (h x hx) 2)
  calc volume.restrict D
      = (ENNReal.ofReal (r ^ 2))⁻¹ • ENNReal.ofReal (r ^ 2) • volume.restrict D := by
        rw [smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (by positivity)).ne'
          ENNReal.ofReal_ne_top, one_smul]
    _ ≤ _ := by gcongr

/-- **Morrey's inequality** at an inner point of the strip with boundary punctures. -/
theorem enorm_le_of_mem_Ioo (hp : 2 < p) (hp' : p ≠ ∞) {ξ : ℝ × ℝ → V × V × V}
    (hξ : MemLp ξ p (area P₀ P₁ (factor P₀ P₁)))
    (h₁ : HasWeakPartial (domain P₀ P₁) (1, 0) (fun x => (ξ x).1)
      fun x => factor P₀ P₁ x • (ξ x).2.1)
    (h₂ : HasWeakPartial (domain P₀ P₁) (0, 1) (fun x => (ξ x).1)
      fun x => factor P₀ P₁ x • (ξ x).2.2)
    {u : ℝ × ℝ → V} (hu : ContinuousOn u (domain P₀ P₁))
    (he : (fun x => (ξ x).1) =ᵐ[volume.restrict (domain P₀ P₁)] u) {x : ℝ × ℝ}
    (hx : x.1 ∈ Ioo 0 1) :
    ‖u x‖ₑ ≤ ENNReal.ofReal (64 ^ 2) ^ (1 / p.toReal) *
      (1 + ENNReal.ofReal (p.toReal / (p.toReal - 2) / 8)) *
        eLpNorm ξ p ((area P₀ P₁ (factor P₀ P₁)).restrict
          (Metric.closedBall x (32 * factor P₀ P₁ x)⁻¹)) := by
  have hIoo := Ioo_prod_univ_subset_domain (P₀ := P₀) (P₁ := P₁)
  have hρ := one_le_factor (P₀ := P₀) (P₁ := P₁) x
  have hfac := fun {y : ℝ × ℝ} => factor_le_two_mul (y := y) (hIoo ⟨hx, trivial⟩)
  set ρ := factor P₀ P₁ x
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  set l := (32 * ρ)⁻¹ with hl
  have hl0 : 0 < l := by positivity
  have hl1 : l ≤ 1 / 32 := by
    rw [hl, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hl2 : l < (16 * ρ)⁻¹ := by
    rw [hl]
    gcongr
    norm_num
  obtain ⟨a, ha0, ha1, hxa, hxa'⟩ : ∃ a, 0 < a ∧ a + l < 1 ∧ a ≤ x.1 ∧ x.1 ≤ a + l := by
    rcases le_total x.1 (1 / 2) with h | h
    · exact ⟨x.1, hx.1, by linarith, le_rfl, by linarith⟩
    · exact ⟨x.1 - l, by linarith, by linarith [hx.2], by linarith, by linarith⟩
  set U := Metric.ball x (16 * ρ)⁻¹ ∩ Ioo 0 1 ×ˢ univ with hU
  set D := Icc a (a + l) ×ˢ Icc x.2 (x.2 + l) with hD
  have hUo : IsOpen U := Metric.isOpen_ball.inter (isOpen_Ioo.prod isOpen_univ)
  have hUd : U ⊆ domain P₀ P₁ := inter_subset_right.trans hIoo
  have hDc : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hDl : ∀ y ∈ D, ∀ z ∈ D, ‖z - y‖ ≤ l := fun y hy z hz => by
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_le, abs_le]
    simp only [hD, mem_prod, mem_Icc, Prod.fst_sub, Prod.snd_sub] at hy hz ⊢
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hxD : x ∈ D := ⟨⟨hxa, hxa'⟩, le_rfl, by linarith⟩
  have hDU : D ⊆ U := fun y hy =>
    ⟨by simpa [dist_eq_norm] using (hDl x hxD y hy).trans_lt hl2,
      ⟨ha0.trans_le hy.1.1, hy.1.2.trans_lt ha1⟩, trivial⟩
  have hD0 : (interior D).Nonempty := by
    rw [hD, interior_prod_eq, interior_Icc, interior_Icc]
    exact (nonempty_Ioo.2 (by linarith)).prod (nonempty_Ioo.2 (by linarith))
  have hUf : ∀ y ∈ U, factor P₀ P₁ y ≤ 2 * ρ ∧ ρ / 2 ≤ factor P₀ P₁ y := fun y hy => by
    have h := hfac (y := y) (by simpa [dist_eq_norm] using (Metric.mem_ball.1 hy.1).le)
    exact ⟨h.1, by linarith [h.2]⟩
  have hUm : MemLp ξ p (volume.restrict U) :=
    (hξ.mono_measure Measure.restrict_le_self).of_measure_le_smul
      (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (by positivity)).ne')
      (volume_restrict_le hUo.measurableSet hUd (half_pos hρ0) fun y hy => (hUf y hy).2)
  have he' : (fun x => (ξ x).1) =ᵐ[volume.restrict U] u :=
    ae_restrict_of_ae_restrict_of_subset hUd he
  have hum : MemLp u p (volume.restrict U) :=
    (memLp_congr_ae he').1 ((fst ℝ V (V × V)).comp_memLp' hUm)
  have hg : ∀ L : V × V × V → V, (∀ z, ‖L z‖ ≤ ‖z‖) → Continuous L →
      MemLp (fun x => factor P₀ P₁ x • L (ξ x)) p (volume.restrict U) := fun L hL hL' => by
    refine hUm.of_le_mul (c := 2 * ρ) ((measurable_factor.aestronglyMeasurable).smul
      (hL'.comp_aestronglyMeasurable hUm.1)) ?_
    filter_upwards [ae_restrict_mem hUo.measurableSet] with y hy
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (one_le_factor y))]
    gcongr
    exacts [(hUf y hy).1, hL _]
  have hL₁ : ∀ z : V × V × V, ‖z.2.1‖ ≤ ‖z‖ := fun z =>
    (_root_.norm_fst_le _).trans (_root_.norm_snd_le z)
  have hL₂ : ∀ z : V × V × V, ‖z.2.2‖ ≤ ‖z‖ := fun z =>
    (_root_.norm_snd_le _).trans (_root_.norm_snd_le z)
  have hmor := (morrey_of_hasWeakPartial hUo.measurableSet hDc
    ((convex_Icc _ _).prod (convex_Icc _ _)) hD0 (hUo.interior_eq.symm ▸ hDU) hDl hp hp'
    (hu.mono (hDU.trans hUd)) hum
    (hg (fun z => z.2.1) hL₁ (by fun_prop)) (hg (fun z => z.2.2) hL₂ (by fun_prop))
    ((h₁.mono hUd).congr he' .rfl) ((h₂.mono hUd).congr he' .rfl)).1 x hxD
  set N := eLpNorm ξ p ((area P₀ P₁ (factor P₀ P₁)).restrict (Metric.closedBall x l))
  set c := (ENNReal.ofReal ((ρ / 2) ^ 2))⁻¹ ^ (1 / p.toReal)
  have hN : eLpNorm ξ p (volume.restrict D) ≤ c * N := by
    have h := eLpNorm_le_of_measure_le_smul (f := ξ) (p := p) (volume_restrict_le hDc.measurableSet
      (hDU.trans hUd) (half_pos hρ0) fun y hy => (hUf y (hDU hy)).2)
    rw [smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one] at h
    refine h.trans (mul_le_mul_right (eLpNorm_mono_measure _ (Measure.restrict_mono_set _
      fun y hy => ?_)) _)
    simpa [dist_eq_norm] using hDl x hxD y hy
  have hN0 : eLpNorm u p (volume.restrict D) ≤ c * N :=
    (eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hDU he')).ge.trans
      ((eLpNorm_mono fun y => _root_.norm_fst_le (ξ y)).trans hN)
  have hN' : ∀ L : V × V × V → V, (∀ z, ‖L z‖ ≤ ‖z‖) →
      eLpNorm (fun x => factor P₀ P₁ x • L (ξ x)) p (volume.restrict D) ≤
        ENNReal.ofReal (2 * ρ) * (c * N) := fun L hL => by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := 2 * ρ) (g := ξ) ?_ p).trans
      (mul_le_mul_right hN _)
    filter_upwards [ae_restrict_mem hDc.measurableSet] with y hy
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (one_le_factor y))]
    gcongr
    exacts [(hUf y (hDU hy)).1, hL _]
  have hq : 0 ≤ p.toReal / (p.toReal - 2) := by
    have : 2 < p.toReal := by simpa using (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hp').2 hp
    exact div_nonneg (by linarith) (by linarith)
  have hvol : volume D = ENNReal.ofReal (l ^ 2) := by
    rw [hD, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  have h1 : volume D ^ (-(1 / p.toReal)) * c = ENNReal.ofReal (64 ^ 2) ^ (1 / p.toReal) := by
    rw [hvol, ENNReal.rpow_neg, ← ENNReal.inv_rpow,
      ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [hl]
    field_simp
    norm_num
  have h2 : ENNReal.ofReal (l * (p.toReal / (p.toReal - 2))) *
      (ENNReal.ofReal (2 * ρ) + ENNReal.ofReal (2 * ρ)) =
        ENNReal.ofReal (p.toReal / (p.toReal - 2) / 8) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hl]
    field_simp
    ring
  calc ‖u x‖ₑ ≤ _ := hmor
    _ ≤ volume D ^ (-(1 / p.toReal)) * (c * N + ENNReal.ofReal (l * (p.toReal / (p.toReal - 2))) *
        (ENNReal.ofReal (2 * ρ) * (c * N) + ENNReal.ofReal (2 * ρ) * (c * N))) := by
      gcongr
      exacts [hN' (fun z => z.2.1) hL₁, hN' (fun z => z.2.2) hL₂]
    _ = _ := by
      rw [← h1, ← h2]
      ring

/-- **Morrey's inequality** on the strip with boundary punctures: a continuous map of class
`W^{1,p}`, `2 < p < ∞`, is at most a constant times its norm on a small ball. -/
theorem exists_enorm_le (P₀ P₁ : Finset ℝ) (hp : 2 < p) (hp' : p ≠ ∞) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ ξ : ℝ × ℝ → V × V × V, MemLp ξ p (area P₀ P₁ (factor P₀ P₁)) →
      HasWeakPartial (domain P₀ P₁) (1, 0) (fun x => (ξ x).1)
        (fun x => factor P₀ P₁ x • (ξ x).2.1) →
      HasWeakPartial (domain P₀ P₁) (0, 1) (fun x => (ξ x).1)
        (fun x => factor P₀ P₁ x • (ξ x).2.2) →
      ∀ u : ℝ × ℝ → V, ContinuousOn u (domain P₀ P₁) →
        (fun x => (ξ x).1) =ᵐ[volume.restrict (domain P₀ P₁)] u → ∀ x ∈ domain P₀ P₁,
        ‖u x‖ₑ ≤ C * eLpNorm ξ p
          ((area P₀ P₁ (factor P₀ P₁)).restrict (Metric.closedBall x (factor P₀ P₁ x)⁻¹)) := by
  refine ⟨ENNReal.ofReal (64 ^ 2) ^ (1 / p.toReal) *
      (1 + ENNReal.ofReal (p.toReal / (p.toReal - 2) / 8)), ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩),
    fun ξ hξ h₁ h₂ u hu he x hx => ?_⟩
  have h0 : x ∈ closure (Ioo 0 1 ×ˢ univ) := by
    rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
    exact hx.1
  have := mem_closure_iff_nhdsWithin_neBot.1 h0
  have hρ0 := one_pos.trans_le (one_le_factor (P₀ := P₀) (P₁ := P₁) x)
  refine le_of_tendsto ((hu x hx).mono Ioo_prod_univ_subset_domain).enorm ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x
    (ε := (16 * factor P₀ P₁ x)⁻¹) (by positivity))] with y hy hyx
  refine (enorm_le_of_mem_Ioo hp hp' hξ h₁ h₂ hu he hy.1).trans (mul_le_mul_right
    (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (Metric.closedBall_subset_closedBall' ?_)))
      _)
  have h := (factor_le_two_mul hx (by simpa [dist_eq_norm] using hyx)).2
  have h3 : (32 * factor P₀ P₁ y)⁻¹ ≤ (16 * factor P₀ P₁ x)⁻¹ :=
    inv_anti₀ (by positivity) (by linarith)
  have h4 : (16 * factor P₀ P₁ x)⁻¹ = (factor P₀ P₁ x)⁻¹ / 16 := by
    rw [mul_inv]
    ring
  have h5 := inv_pos.2 hρ0
  linarith [Metric.mem_closedBall.1 hyx]

theorem domain_subset_closure_interior : domain P₀ P₁ ⊆ closure (interior (domain P₀ P₁)) := by
  refine sdiff_subset.trans (subset_trans ?_ (closure_mono
    (interior_maximal Ioo_prod_univ_subset_domain (isOpen_Ioo.prod isOpen_univ))))
  rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]

/-- The continuous representative of a map of class `W^{1,p}`, `2 < p`, is at most a constant times
the norm of its jet for the metric in terms of the distance to the punctures. -/
theorem exists_norm_le_of_factor [Fact (1 ≤ p)] (P₀ P₁ : Finset ℝ) (hp : 2 < p) :
    ∃ C : ℝ, ∀ ξ : Lp (V × V × V) p (area P₀ P₁ (factor P₀ P₁)),
      HasWeakPartial (domain P₀ P₁) (1, 0) (fun x => (ξ x).1)
        (fun x => factor P₀ P₁ x • (ξ x).2.1) →
      HasWeakPartial (domain P₀ P₁) (0, 1) (fun x => (ξ x).1)
        (fun x => factor P₀ P₁ x • (ξ x).2.2) → ∀ u : ℝ × ℝ → V, ContinuousOn u (domain P₀ P₁) →
      (fun x => (ξ x).1) =ᵐ[volume.restrict (domain P₀ P₁)] u → ∀ x ∈ domain P₀ P₁,
        ‖u x‖ ≤ C * ‖ξ‖ := by
  rcases eq_or_ne p ∞ with rfl | hp'
  · refine ⟨1, fun ξ _ _ u hu he x hx => ?_⟩
    have h : (fun x => max ‖u x‖ ‖ξ‖) =ᵐ[volume.restrict (domain P₀ P₁)] fun _ => ‖ξ‖ := by
      filter_upwards [he, (restrict_absolutelyContinuous_area measurable_factor.aemeasurable
        (isStripLike_factor P₀ P₁).2.1).ae_le
        (enorm_ae_le_eLpNormEssSup ξ (area P₀ P₁ (factor P₀ P₁)))] with x h1 h2
      rw [← eLpNorm_exponent_top, ← Lp.enorm_def, enorm_le_iff_norm_le] at h2
      exact max_eq_right (h1 ▸ (_root_.norm_fst_le _).trans h2)
    rw [one_mul]
    exact max_eq_right_iff.1 (Measure.eqOn_of_ae_eq h (hu.norm.sup continuousOn_const)
      continuousOn_const domain_subset_closure_interior hx)
  · obtain ⟨C, hC, h⟩ := exists_enorm_le (V := V) P₀ P₁ hp hp'
    refine ⟨C.toReal, fun ξ h₁ h₂ u hu he x hx => ?_⟩
    rw [Lp.norm_def, ← ENNReal.toReal_mul, ← toReal_enorm]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hC (Lp.eLpNorm_ne_top ξ))
      ((h ξ (Lp.memLp ξ) h₁ h₂ u hu he x hx).trans
        (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _))

variable {ρ : ℝ × ℝ → ℝ}

/-- The jet of a section for the metric in terms of the distance to the punctures. -/
theorem exists_jetEquiv_factor [Fact (1 ≤ p)] (hρ : HasStripLikeEnds P₀ P₁ ρ)
    (F₀ F₁ : ℝ → Submodule ℝ V) :
    ∃ e : Lp (V × V × V) p (area P₀ P₁ ρ) ≃L[ℝ] Lp (V × V × V) p (area P₀ P₁ (factor P₀ P₁)),
      ∀ ξ ∈ sections hρ 0 F₀ F₁ p,
        (fun x => (e ξ x).1) =ᵐ[volume.restrict (domain P₀ P₁)] (fun x => (ξ x).1) ∧
        HasWeakPartial (domain P₀ P₁) (1, 0) (fun x => (e ξ x).1)
          (fun x => factor P₀ P₁ x • (e ξ x).2.1) ∧
        HasWeakPartial (domain P₀ P₁) (0, 1) (fun x => (e ξ x).1)
          (fun x => factor P₀ P₁ x • (e ξ x).2.2) := by
  have hf := isStripLike_factor P₀ P₁
  obtain ⟨K, hK⟩ := hρ.isStripLike.exists_le_mul hf
  obtain ⟨L, hL⟩ := hf.exists_le_mul hρ.isStripLike
  obtain ⟨e, he⟩ := exists_jetEquiv hρ.aemeasurable measurable_factor.aemeasurable hρ.pos hf.2.1 V p
    hK hL
  refine ⟨e, fun ξ hξ => ?_⟩
  have h₀ : (fun x => (e ξ x).1) =ᵐ[volume.restrict (domain P₀ P₁)] fun x => (ξ x).1 :=
    (he ξ).mono fun _ h => h.1
  obtain ⟨h₁, h₂, -⟩ := mem_sections_zero.1 hξ
  exact ⟨h₀, h₁.congr h₀.symm ((he ξ).mono fun x h => congrArg Prod.fst h.2.symm),
    h₂.congr h₀.symm ((he ξ).mono fun x h => congrArg Prod.snd h.2.symm)⟩

/-- The continuous representative of a section of class `W^{1,p}`, `2 < p`, is at most a constant
times the norm of the section. -/
theorem exists_norm_le [Fact (1 ≤ p)] (hρ : HasStripLikeEnds P₀ P₁ ρ) (F₀ F₁ : ℝ → Submodule ℝ V)
    (hp : 2 < p) :
    ∃ C : ℝ, ∀ ξ : sections hρ 0 F₀ F₁ p, ∀ u : ℝ × ℝ → V, ContinuousOn u (domain P₀ P₁) →
      (fun x => (ξ.1 x).1) =ᵐ[volume.restrict (domain P₀ P₁)] u → ∀ x ∈ domain P₀ P₁,
        ‖u x‖ ≤ C * ‖ξ‖ := by
  obtain ⟨e, he⟩ := exists_jetEquiv_factor (p := p) hρ F₀ F₁
  obtain ⟨C, hC⟩ := exists_norm_le_of_factor (V := V) P₀ P₁ hp
  refine ⟨max C 0 * ‖e.toContinuousLinearMap‖, fun ξ u hu hξ x hx => ?_⟩
  obtain ⟨h₀, h₁, h₂⟩ := he ξ.1 ξ.2
  refine (hC (e ξ.1) h₁ h₂ u hu (h₀.trans hξ) x hx).trans ?_
  rw [mul_assoc]
  exact mul_le_mul (le_max_left _ _) (e.toContinuousLinearMap.le_opNorm ξ.1) (norm_nonneg _)
    (le_max_right _ _)

omit [NormedSpace ℝ V] [CompleteSpace V] in
/-- Continuous maps on the strip with boundary punctures that agree almost everywhere are equal. -/
theorem eq_of_ae_eq {u v : domain P₀ P₁ → V} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ᵐ x, ∀ hx : x ∈ domain P₀ P₁, u ⟨x, hx⟩ = v ⟨x, hx⟩) : u = v := by
  have h1 : ∀ (w : domain P₀ P₁ → V) {x} (hx : x ∈ domain P₀ P₁),
      Function.extend Subtype.val w 0 x = w ⟨x, hx⟩ := fun w x hx =>
    Subtype.val_injective.extend_apply w 0 ⟨x, hx⟩
  have h2 : ∀ w : domain P₀ P₁ → V, Continuous w →
      ContinuousOn (Function.extend Subtype.val w 0) (domain P₀ P₁) := fun w hw =>
    continuousOn_iff_continuous_domRestrict.2 (hw.congr fun x => (h1 w x.2).symm)
  funext x
  rw [← h1 u x.2, ← h1 v x.2]
  refine Measure.eqOn_of_ae_eq (μ := volume) ?_ (h2 u hu) (h2 v hv) domain_subset_closure_interior
    x.2
  refine (ae_restrict_iff' measurableSet_domain).2 (h.mono fun x hx hx' => ?_)
  rw [h1 u hx', h1 v hx', hx hx']

/-- A section of class `W^{1,p}`, `2 < p`, agrees almost everywhere with a bounded continuous map,
whose supremum is at most a constant times the norm of the section. -/
theorem exists_boundedContinuousFunction [Fact (1 ≤ p)] (hρ : HasStripLikeEnds P₀ P₁ ρ)
    (F₀ F₁ : ℝ → Submodule ℝ V) (hp : 2 < p) :
    ∃ C : ℝ, ∀ ξ : sections hρ 0 F₀ F₁ p, ∃ u : domain P₀ P₁ →ᵇ V,
      (∀ᵐ x, ∀ hx : x ∈ domain P₀ P₁, u ⟨x, hx⟩ = (ξ.1 x).1) ∧ ‖u‖ ≤ C * ‖ξ‖ := by
  obtain ⟨C, hC⟩ := exists_norm_le hρ F₀ F₁ hp
  refine ⟨max C 0, fun ξ => ?_⟩
  obtain ⟨-, -, u, hu, he, -⟩ := mem_sections_zero.1 ξ.2
  have h : ∀ x : domain P₀ P₁, ‖u x‖ ≤ max C 0 * ‖ξ‖ := fun x =>
    (hC ξ u hu he x x.2).trans (by gcongr; exact le_max_left _ _)
  exact ⟨.ofNormedAddCommGroup (fun x => u x) hu.domRestrict _ h,
    ((ae_restrict_iff' measurableSet_domain).1 he).mono fun x hx hx' => (hx hx').symm,
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) h⟩

theorem exists_representative [Fact (1 ≤ p)] {hρ : HasStripLikeEnds P₀ P₁ ρ}
    {F₀ F₁ : ℝ → Submodule ℝ V} (hp : 2 < p) (ξ : sections hρ 0 F₀ F₁ p) :
    ∃ u : domain P₀ P₁ →ᵇ V, ∀ᵐ x, ∀ hx : x ∈ domain P₀ P₁, u ⟨x, hx⟩ = (ξ.1 x).1 := by
  obtain ⟨C, h⟩ := exists_boundedContinuousFunction hρ F₀ F₁ hp
  exact (h ξ).imp fun u hu => hu.1

omit [NormedSpace ℝ V] [CompleteSpace V] in
theorem representative_unique {u v : domain P₀ P₁ →ᵇ V} {f : ℝ × ℝ → V}
    (hu : ∀ᵐ x, ∀ hx : x ∈ domain P₀ P₁, u ⟨x, hx⟩ = f x)
    (hv : ∀ᵐ x, ∀ hx : x ∈ domain P₀ P₁, v ⟨x, hx⟩ = f x) : u = v :=
  DFunLike.coe_injective (eq_of_ae_eq u.continuous v.continuous
    (hu.mp (hv.mono fun _ h h' hx => (h' hx).trans (h hx).symm)))

end Published2.PuncturedStrip.Morrey
