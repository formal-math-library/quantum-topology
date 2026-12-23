import Canon.Lemmas.Links2.HolomorphicPolygon.TriangleLinearization

/-!
# Decay at the vertices of the disk

Near an end of the strip the distance to the end, on the disk, is of the order of `exp (-π |t|)`,
and so is the derivative of the map of the strip onto the disk.  So an exponential decay of a map
and its derivative in the coordinates of the strip is, on the disk, a decay like a positive power of
the distance, by one power less for the derivative.  The disk may be turned, so that the end is at
any point of the circle.

## Main results

* `Published2.Links.HolomorphicPolygon.stripPoint_end`: the orders.
* `Published2.Links.HolomorphicPolygon.eventually_norm_le_of_strip`: from the strip to the disk.
* `Published2.Links.HolomorphicPolygon.exists_norm_le_of_disc`: from the disk to the strip.
-/

open scoped Topology Real

open FloerAnalysis hiding triangleStrip
open HeegaardFloer hiding halfPlanePoint
open Metric Set Filter
open Complex (equivRealProdCLM)

noncomputable section

namespace Published2.Links.HolomorphicPolygon

/-- The distances of a point of the strip from the two ends, on the disc. -/
theorem norm_stripPoint {q : ℝ × ℝ} (hq : q ∈ openStrip) :
    ‖stripPoint q - Complex.I‖ = Real.exp (-(π * q.2)) * ‖stripPoint q + Complex.I‖ ∧
      ‖stripRate q‖ = π / 2 * (‖stripPoint q - Complex.I‖ * ‖stripPoint q + Complex.I‖) := by
  have hre := re_symm_mem hq
  have hE := exp_pi_I_mul_add_I_ne_zero hre.1.le hre.2.le
  set w := equivRealProdCLM.symm q with hw
  set E := Complex.exp (π * Complex.I * w) with hEdef
  have hn : ‖E‖ = Real.exp (-(π * q.2)) := by
    rw [hEdef, Complex.norm_exp]
    simp [hw, Complex.equivRealProdCLM_symm_apply]
  have h1 : stripPoint q - Complex.I = -2 * Complex.I * E / (E + Complex.I) := by
    rw [stripPoint_eq, ← hw, stripMap, eq_div_iff hE, sub_mul, div_mul_cancel₀ _ hE]
    ring
  have h2 : stripPoint q + Complex.I = -2 / (E + Complex.I) := by
    rw [stripPoint_eq, ← hw, stripMap, eq_div_iff hE, add_mul, div_mul_cancel₀ _ hE]
    linear_combination 2 * Complex.I_mul_I
  have h3 : stripRate q = 2 * π * Complex.I * E / (E + Complex.I) ^ 2 :=
    (hasDerivAt_stripMap hE).deriv
  have hpos : 0 < ‖E + Complex.I‖ := norm_pos_iff.2 hE
  rw [h1, h2, h3, ← hn]
  simp only [norm_div, norm_mul, norm_neg, Complex.norm_I, norm_pow, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  constructor <;> field_simp

/-- The open strip is mapped into the open disk. -/
theorem stripPoint_mem_ball {q : ℝ × ℝ} (hq : q ∈ openStrip) : stripPoint q ∈ ball (0 : ℂ) 1 := by
  rw [stripPoint_eq]
  exact FloerAnalysis.StripDisc.stripMap_mem_ball (re_symm_mem hq)

/-- The point of the circle at an end of the strip. -/
def endPoint (σ : ℤˣ) : ℂ := ((σ : ℤ) : ℂ) * Complex.I

/-- **The orders at an end of the strip.** -/
theorem stripPoint_end {σ : ℤˣ} {q : ℝ × ℝ} (hq : q ∈ openStrip) (h : 1 ≤ ((σ : ℤ) : ℝ) * q.2) :
    Real.exp (-π * |q.2|) ≤ ‖stripPoint q - endPoint σ‖ ∧
      ‖stripPoint q - endPoint σ‖ ≤ 2 * Real.exp (-π * |q.2|) ∧
      ‖stripPoint q - endPoint σ‖ ≤ ‖stripRate q‖ ∧
      ‖stripRate q‖ ≤ π * ‖stripPoint q - endPoint σ‖ := by
  obtain ⟨h1, h2⟩ := norm_stripPoint hq
  have hb := mem_ball_zero_iff.1 (stripPoint_mem_ball hq)
  set z := stripPoint q
  have key : ∀ {a b e : ℝ}, 0 < e → e ≤ 1 / 2 → a = e * b → b ≤ 2 → 2 ≤ a + b → 0 ≤ b →
      ‖stripRate q‖ = π / 2 * (a * b) →
      e ≤ a ∧ a ≤ 2 * e ∧ a ≤ ‖stripRate q‖ ∧ ‖stripRate q‖ ≤ π * a := by
    intro a b e he he' ha hb hab hb0 hr
    have hb1 : 1 ≤ b := by nlinarith
    have ha0 : 0 ≤ a := by rw [ha]; positivity
    have hpi := Real.pi_gt_three
    refine ⟨by nlinarith, by nlinarith, ?_, ?_⟩
    · rw [hr]
      nlinarith [mul_nonneg ha0 hb0, mul_nonneg ha0 (sub_nonneg.2 hb1)]
    · rw [hr]
      nlinarith [mul_nonneg ha0 (sub_nonneg.2 hb)]
  have hsum : 2 ≤ ‖z - Complex.I‖ + ‖z + Complex.I‖ := by
    have h := norm_sub_le (z + Complex.I) (z - Complex.I)
    rw [show z + Complex.I - (z - Complex.I) = 2 * Complex.I by ring, norm_mul, Complex.norm_ofNat,
      Complex.norm_I] at h
    linarith
  have hup : ‖z + Complex.I‖ ≤ 2 := (norm_add_le _ _).trans (by rw [Complex.norm_I]; linarith)
  have hlo : ‖z - Complex.I‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [Complex.norm_I]; linarith)
  have hexp : ∀ t : ℝ, 1 ≤ t → Real.exp (-π * t) ≤ 1 / 2 := fun t ht => by
    rw [neg_mul, Real.exp_neg, one_div]
    refine inv_anti₀ two_pos ?_
    have := Real.add_one_le_exp (π * t)
    nlinarith [Real.pi_gt_three]
  rcases Int.units_eq_one_or σ with rfl | rfl
  · have h' : 1 ≤ q.2 := by simpa using h
    have ht : |q.2| = q.2 := abs_of_nonneg (by linarith)
    rw [endPoint, ht]
    simp only [Units.val_one, Int.cast_one, one_mul]
    refine key (Real.exp_pos _) (hexp _ h') (by rw [h1, neg_mul]) hup hsum (norm_nonneg _) h2
  · have h' : 1 ≤ -q.2 := by simpa using h
    have ht : |q.2| = -q.2 := abs_of_nonpos (by linarith)
    have e : z - endPoint (-1) = z + Complex.I := by simp [endPoint]
    rw [e, ht]
    refine key (b := ‖z - Complex.I‖) (Real.exp_pos _) (hexp _ h') ?_ hlo (by linarith)
      (norm_nonneg _) (by rw [h2, mul_comm ‖z - Complex.I‖])
    rw [h1, ← mul_assoc, ← Real.exp_add]
    simp

/-- The coordinates in the strip of a point of the disc. -/
theorem exists_stripPoint_eq {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    equivRealProdCLM (stripInv z) ∈ openStrip ∧ stripPoint (equivRealProdCLM (stripInv z)) = z := by
  have hz' := mem_ball_zero_iff.1 hz
  refine ⟨⟨⟨HeegaardFloer.re_stripInv_pos hz', HeegaardFloer.re_stripInv_lt_one hz'⟩,
    mem_univ _⟩, ?_⟩
  rw [stripPoint_eq, ContinuousLinearEquiv.symm_apply_apply, HeegaardFloer.stripMap_stripInv hz']

/-- Points near an end of the strip. -/
theorem eventually_exists_stripPoint (σ : ℤˣ) (R : ℝ) :
    ∀ᶠ z in 𝓝[ball (0 : ℂ) 1] (endPoint σ),
      ∃ q ∈ openStrip, R ≤ ((σ : ℤ) : ℝ) * q.2 ∧ stripPoint q = z := by
  have h : ∀ᶠ z in 𝓝[ball (0 : ℂ) 1] (endPoint σ), R ≤ ((σ : ℤ) : ℝ) * (stripInv z).im := by
    rcases Int.units_eq_one_or σ with rfl | rfl
    · have h := tendsto_stripInv_inv_mul_atTop one_ne_zero
      simp only [inv_one, one_mul, norm_one] at h
      have e : endPoint 1 = Complex.I := by simp [endPoint]
      rw [e]
      filter_upwards [(h.mono_left (nhdsWithin_mono _ fun z hz =>
        ⟨ball_subset_closedBall hz, fun h => by
          rw [mem_singleton_iff.1 h] at hz
          simp at hz⟩)).eventually_ge_atTop R] with z hz
      simpa using hz
    · have h := tendsto_stripInv_inv_mul_atBot one_ne_zero
      simp only [inv_one, one_mul] at h
      have e : endPoint (-1) = -Complex.I := by simp [endPoint]
      rw [e]
      filter_upwards [(h.mono_left (nhdsWithin_mono _ fun z hz h => by
        rw [mem_singleton_iff.1 h] at hz
        simp at hz)).eventually_le_atBot (-R)] with z hz
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
      linarith
  filter_upwards [h, self_mem_nhdsWithin] with z hz hb
  exact ⟨_, (exists_stripPoint_eq hb).1, hz, (exists_stripPoint_eq hb).2⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ρ : ℂ} {σ : ℤˣ} {G : ℂ → V}

/-- The open strip is mapped into the open disk, turned. -/
theorem mul_stripPoint_mem_ball (hρ : ‖ρ‖ = 1) {q : ℝ × ℝ} (hq : q ∈ openStrip) :
    ρ * stripPoint q ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, hρ, one_mul]
  exact mem_ball_zero_iff.1 (stripPoint_mem_ball hq)

/-- Points near the image of an end of the strip, the disk turned. -/
theorem eventually_exists_mul_stripPoint (hρ : ‖ρ‖ = 1) (σ : ℤˣ) (R : ℝ) :
    ∀ᶠ z in 𝓝[ball (0 : ℂ) 1] (ρ * endPoint σ),
      ∃ q ∈ openStrip, R ≤ ((σ : ℤ) : ℝ) * q.2 ∧ ρ * stripPoint q = z := by
  have hρ0 : ρ ≠ 0 := norm_ne_zero_iff.1 (hρ ▸ one_ne_zero)
  have hlim : Tendsto (fun z => ρ⁻¹ * z) (𝓝[ball (0 : ℂ) 1] (ρ * endPoint σ))
      (𝓝[ball (0 : ℂ) 1] (endPoint σ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := ((continuous_const_mul ρ⁻¹).tendsto (ρ * endPoint σ)).mono_left
        (nhdsWithin_le_nhds (s := ball (0 : ℂ) 1))
      rwa [inv_mul_cancel_left₀ hρ0] at h
    · filter_upwards [self_mem_nhdsWithin] with z hz
      rw [mem_ball_zero_iff] at hz ⊢
      rwa [norm_mul, norm_inv, hρ, inv_one, one_mul]
  filter_upwards [hlim.eventually (eventually_exists_stripPoint σ R)] with z ⟨q, hq, hR, hz⟩
  exact ⟨q, hq, hR, by rw [hz, mul_inv_cancel_left₀ hρ0]⟩

/-- The derivative of a map of the disc in the coordinates of the strip. -/
theorem fderiv_comp_stripPoint {q : ℝ × ℝ} (hq : q ∈ openStrip)
    (hG : DifferentiableAt ℝ G (ρ * stripPoint q)) (a : ℝ × ℝ) :
    fderiv ℝ (fun q => G (ρ * stripPoint q)) q a =
      fderiv ℝ G (ρ * stripPoint q) (ρ * (stripRate q * equivRealProdCLM.symm a)) := by
  have h := hG.hasFDerivAt.comp q ((hasFDerivAt_stripPoint hq).const_mul ρ)
  exact DFunLike.congr_fun h.fderiv a

/-- **From the strip to the disc.** -/
theorem eventually_norm_le_of_strip (hρ : ‖ρ‖ = 1) {K k R : ℝ} (hk : 0 < k)
    (hG : ∀ q ∈ openStrip, R ≤ ((σ : ℤ) : ℝ) * q.2 → DifferentiableAt ℝ G (ρ * stripPoint q) ∧
      ‖G (ρ * stripPoint q)‖ ≤ K * Real.exp (-k * |q.2|) ∧
      ‖fderiv ℝ (fun q => G (ρ * stripPoint q)) q‖ ≤ K * Real.exp (-k * |q.2|)) :
    ∀ᶠ z in 𝓝[ball (0 : ℂ) 1] (ρ * endPoint σ),
      ‖G z‖ ≤ K * ‖z - ρ * endPoint σ‖ ^ (k / π) ∧
        ‖fderiv ℝ G z‖ ≤ K * ‖z - ρ * endPoint σ‖ ^ (k / π - 1) := by
  have hρ0 : ρ ≠ 0 := norm_ne_zero_iff.1 (hρ ▸ one_ne_zero)
  filter_upwards [eventually_exists_mul_stripPoint hρ σ (max R 1)] with z ⟨q, hq, hR, hz⟩
  subst hz
  obtain ⟨hd, h0, h1⟩ := hG q hq ((le_max_left _ _).trans hR)
  obtain ⟨hlo, -, hc, -⟩ := stripPoint_end hq ((le_max_right _ _).trans hR)
  have hn : ‖ρ * stripPoint q - ρ * endPoint σ‖ = ‖stripPoint q - endPoint σ‖ := by
    rw [← mul_sub, norm_mul, hρ, one_mul]
  rw [hn]
  set r := ‖stripPoint q - endPoint σ‖
  have hr : 0 < r := (Real.exp_pos _).trans_le hlo
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h0) (Real.exp_pos _)
  have hexp : Real.exp (-k * |q.2|) ≤ r ^ (k / π) := by
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (Real.exp_pos _).le hlo (by positivity))
    rw [← Real.exp_mul]
    congr 1
    field_simp
  refine ⟨h0.trans (mul_le_mul_of_nonneg_left hexp hK), ?_⟩
  rw [Real.rpow_sub_one hr.ne', ← mul_div_assoc]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have hc0 : stripRate q ≠ 0 := norm_pos_iff.1 (hr.trans_le hc)
  have e := fderiv_comp_stripPoint hq hd (equivRealProdCLM ((ρ * stripRate q)⁻¹ * w))
  rw [ContinuousLinearEquiv.symm_apply_apply, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ (mul_ne_zero hρ0 hc0), one_mul] at e
  rw [← e]
  have hw : ‖equivRealProdCLM ((ρ * stripRate q)⁻¹ * w)‖ ≤ ‖w‖ / r := by
    have h2 : ‖(ρ * stripRate q)⁻¹ * w‖ ≤ ‖w‖ / r := by
      rw [norm_mul, norm_inv, norm_mul, hρ, one_mul, div_eq_inv_mul]
      gcongr
    refine le_trans ?_ h2
    rw [Complex.equivRealProdCLM_apply, Prod.norm_def]
    exact max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
  calc _ ≤ _ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (K * r ^ (k / π)) * (‖w‖ / r) := mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left hexp hK))
        hw (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- **From the disc to the strip.** -/
theorem exists_norm_le_of_disc (hρ : ‖ρ‖ = 1) {C δ : ℝ} (hδ : 0 < δ)
    (hG : ∀ᶠ z in 𝓝[ball (0 : ℂ) 1] (ρ * endPoint σ), DifferentiableAt ℝ G z ∧
      ‖G z‖ ≤ C * ‖z - ρ * endPoint σ‖ ^ δ ∧
        ‖fderiv ℝ G z‖ ≤ C * ‖z - ρ * endPoint σ‖ ^ (δ - 1)) :
    ∃ K R : ℝ, ∀ q ∈ openStrip, R ≤ ((σ : ℤ) : ℝ) * q.2 →
      ‖G (ρ * stripPoint q)‖ ≤ K * Real.exp (-(π * δ) * |q.2|) ∧
      ‖fderiv ℝ (fun q => G (ρ * stripPoint q)) q‖ ≤ K * Real.exp (-(π * δ) * |q.2|) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hG
  have hlim : Tendsto (fun t : ℝ => 2 * Real.exp (-π * t)) atTop (𝓝 0) := by
    simpa [neg_mul] using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop Real.pi_pos)).const_mul 2)
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hlim.eventually (eventually_lt_nhds hε))
  refine ⟨|C| * (2 ^ δ * (2 * π)), max R 1, fun q hq hq2 => ?_⟩
  obtain ⟨hlo, hup, -, hc⟩ := stripPoint_end hq ((le_max_right _ _).trans hq2)
  have habs : max R 1 ≤ |q.2| := by
    refine hq2.trans ((le_abs_self _).trans_eq ?_)
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have hn : ‖ρ * stripPoint q - ρ * endPoint σ‖ = ‖stripPoint q - endPoint σ‖ := by
    rw [← mul_sub, norm_mul, hρ, one_mul]
  have hmem : ρ * stripPoint q ∈ ball (ρ * endPoint σ) ε ∩ ball 0 1 := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_iff_norm, hn]
      exact hup.trans_lt (hR _ ((le_max_left _ _).trans habs))
    · rw [mem_ball_zero_iff, norm_mul, hρ, one_mul]
      exact mem_ball_zero_iff.1 (stripPoint_mem_ball hq)
  obtain ⟨hd, h0, h1⟩ := hball hmem
  rw [hn] at h0 h1
  set r := ‖stripPoint q - endPoint σ‖
  have hr : 0 < r := (Real.exp_pos _).trans_le hlo
  have hexp : r ^ δ ≤ 2 ^ δ * Real.exp (-(π * δ) * |q.2|) := by
    refine (Real.rpow_le_rpow hr.le hup hδ.le).trans_eq ?_
    rw [Real.mul_rpow two_pos.le (Real.exp_pos _).le, ← Real.exp_mul]
    ring_nf
  have h2 : (1 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
  refine ⟨?_, ?_⟩
  · calc ‖G (ρ * stripPoint q)‖ ≤ |C| * r ^ δ := h0.trans (by gcongr; exact le_abs_self C)
      _ ≤ |C| * (2 ^ δ * Real.exp (-(π * δ) * |q.2|)) := by gcongr
      _ ≤ |C| * (2 ^ δ * Real.exp (-(π * δ) * |q.2|)) * (2 * π) :=
        le_mul_of_one_le_right (by positivity) h2
      _ = _ := by ring
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
    rw [fderiv_comp_stripPoint hq hd]
    have ha : ‖ρ * (stripRate q * equivRealProdCLM.symm a)‖ ≤ π * r * (2 * ‖a‖) := by
      rw [norm_mul, hρ, one_mul, norm_mul]
      refine mul_le_mul hc ?_ (norm_nonneg _) (by positivity)
      rw [Complex.equivRealProdCLM_symm_apply]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
      linarith [norm_fst_le a, norm_snd_le a]
    calc _ ≤ _ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (|C| * r ^ (δ - 1)) * (π * r * (2 * ‖a‖)) :=
        mul_le_mul (h1.trans (by gcongr; exact le_abs_self C)) ha (norm_nonneg _) (by positivity)
      _ = |C| * r ^ δ * (2 * π * ‖a‖) := by
        rw [Real.rpow_sub_one hr.ne']
        field_simp
      _ ≤ |C| * (2 ^ δ * Real.exp (-(π * δ) * |q.2|)) * (2 * π * ‖a‖) := by gcongr
      _ = _ := by ring

end Published2.Links.HolomorphicPolygon

end
