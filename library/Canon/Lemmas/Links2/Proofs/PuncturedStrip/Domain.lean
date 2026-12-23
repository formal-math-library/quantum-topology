import Canon.Lemmas.FloerAnalysis.TRI.PuncturedRep
import Canon.Lemmas.Links2.PuncturedStrip.Metric

/-!
# The strip with boundary punctures

The proofs about polygons remove punctures from the left edge of the strip and use a metric that is
given by the coordinates at the punctures.  It is equivalent to the official metrics, those with
strip-like ends.

## Main results

* `puncturedStrip_eq_domain`: the domains agree.
* `exists_unscale_le_mul`, `exists_le_mul_unscale`: the conformal factors agree up to constants.
-/

open FloerAnalysis FloerAnalysis.Punctured HeegaardFloer Set
open scoped NNReal Real

namespace Published2.Links.PuncturedStrip

open Published2.PuncturedStrip (domain factor HasStripLikeEnds isStripLike_factor)

/-- The strip without the punctures `C` of the proofs is the official strip with punctures at the
heights `C` on the left edge and none on the right edge. -/
theorem puncturedStrip_eq_domain (C : Finset ℝ) : puncturedStrip C = domain C ∅ := by
  ext x
  refine and_congr_right fun hx => ?_
  have h : ∀ c : ℝ, cornerSize c (Complex.equivRealProdCLM.symm x) = 0 ↔ x = (0, c) := fun c => by
    rw [cornerSize_eq_zero_iff (by simpa [Complex.equivRealProdCLM_symm_apply] using hx.1)]
    simp [Complex.ext_iff, Prod.ext_iff, Complex.equivRealProdCLM_symm_apply]
  simp only [ne_eq, h, Finset.coe_empty, prod_empty, union_empty, mem_prod, mem_singleton_iff,
    Finset.mem_coe, not_and]
  exact ⟨fun h h0 hC => h _ hC (Prod.ext h0 rfl), fun h c hc e => h (by rw [e]) (by rwa [e])⟩

/-- Away from its puncture the exponential coordinate is not close to one. -/
theorem le_cornerSize (c : ℝ) {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1) :
    (min 1 (π * ‖z - c * Complex.I‖)) ^ 2 / 9 ≤ cornerSize c z := by
  set a := -(π * (z.im - c)) with ha
  set b := π * z.re with hb
  have hsize : cornerSize c z = (Real.exp a - 1) ^ 2 + 2 * Real.exp a * (1 - Real.cos b) := by
    rw [cornerSize, cornerExp_eq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im]
    linear_combination Real.exp a ^ 2 * Real.sin_sq_add_cos_sq b
  have hdist : (π * ‖z - c * Complex.I‖) ^ 2 = a ^ 2 + b ^ 2 := by
    rw [mul_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  have hb0 : 0 ≤ b := mul_nonneg Real.pi_pos.le hz.1
  have hcos : 2 * (b / π) ^ 2 ≤ 1 - Real.cos b := by
    have h1 : b / π ≤ Real.sin (b / 2) := by
      refine Eq.trans_le (by ring) (Real.mul_le_sin (x := b / 2) (by positivity) ?_)
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right Real.pi_pos.le hz.2) zero_le_two
    have h2 := Real.cos_two_mul (b / 2)
    rw [mul_div_cancel₀ b two_ne_zero] at h2
    nlinarith [Real.sin_sq_add_cos_sq (b / 2), pow_le_pow_left₀ (by positivity) h1 2]
  have hm0 : 0 ≤ min 1 (π * ‖z - c * Complex.I‖) := by positivity
  have he1 := Real.exp_one_lt_d9
  have he2 := Real.add_one_le_exp (1 : ℝ)
  have he3 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  rw [hsize]
  rcases le_or_gt (-1) a with h | h
  · have hE : 1 / 3 ≤ Real.exp a := by
      refine le_trans ?_ (Real.exp_le_exp.2 h)
      nlinarith [Real.exp_pos (-1)]
    have h1 : a ^ 2 / 9 ≤ (Real.exp a - 1) ^ 2 := by
      have e1 := Real.add_one_le_exp a
      have e2 : Real.exp a * (1 - a) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-a)) (Real.exp_pos a).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
        linarith
      rcases le_total 0 a with h0 | h0
      · nlinarith
      · have : -a / 3 ≤ 1 - Real.exp a := by nlinarith
        nlinarith
    have h2 : b ^ 2 / 9 ≤ 2 * Real.exp a * (1 - Real.cos b) := by
      have h3 : b ^ 2 / 12 ≤ (b / π) ^ 2 := by
        rw [div_pow]
        refine div_le_div_of_nonneg_left (sq_nonneg b) (by positivity) ?_
        nlinarith [Real.pi_lt_d2, Real.pi_pos]
      nlinarith [sq_nonneg b]
    have h3 := pow_le_pow_left₀ hm0 (min_le_right 1 (π * ‖z - c * Complex.I‖)) 2
    rw [hdist] at h3
    linarith
  · have hE : Real.exp a ≤ 1 / 2 := by
      refine (Real.exp_le_exp.2 h.le).trans ?_
      nlinarith [Real.exp_pos (-1)]
    have h3 := pow_le_pow_left₀ hm0 (min_le_left 1 (π * ‖z - c * Complex.I‖)) 2
    have h4 : 0 ≤ 2 * Real.exp a * (1 - Real.cos b) :=
      mul_nonneg (by positivity) (le_trans (by positivity) hcos)
    nlinarith

/-- The conformal factor for punctures on the left edge. -/
theorem factor_eq (C : Finset ℝ) (x : ℝ × ℝ) : factor C ∅ x =
    max 1 (π * Metric.infDist (Complex.equivRealProdCLM.symm x)
      ((fun t : ℝ => (t : ℂ) * Complex.I) '' C))⁻¹ := by
  rw [factor, Published2.PuncturedStrip.punctures, Finset.coe_empty, image_empty, union_empty,
    Complex.equivRealProdCLM_symm_apply]

/-- The square root of the density of the proofs is at most a multiple of the conformal factor that
is given by the distance to the nearest puncture. -/
theorem exists_unscale_le (C : Finset ℝ) :
    ∃ K : ℝ, ∀ x ∈ puncturedStrip C, unscale C x ≤ K * factor C ∅ x := by
  refine ⟨√(1 + C.card * 4 ^ 2), fun x hx => ?_⟩
  have h1 : 1 ≤ factor C ∅ x := le_max_left _ _
  have hre : (Complex.equivRealProdCLM.symm x).re ∈ Icc (0 : ℝ) 1 := by
    simpa [Complex.equivRealProdCLM_symm_apply] using hx.1.1
  have key : ∀ c ∈ C, ‖cornerDeriv c (Complex.equivRealProdCLM.symm x)‖ ≤ 4 * factor C ∅ x := by
    intro c hc
    set P : Set ℂ := (fun t : ℝ => (t : ℂ) * Complex.I) '' C
    set z := Complex.equivRealProdCLM.symm x
    have hcP : (c : ℂ) * Complex.I ∈ P := ⟨c, hc, rfl⟩
    have hz : z ∉ P := by
      rintro ⟨t, ht, e⟩
      exact hx.2 t ht ((cornerSize_eq_zero_iff hre).2 e.symm)
    have hpos : 0 < Metric.infDist z P :=
      ((C.finite_toSet.image _).isClosed.notMem_iff_infDist_pos ⟨_, hcP⟩).1 hz
    have hle : Metric.infDist z P ≤ ‖z - c * Complex.I‖ := by
      simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hcP (x := z)
    have hr : 0 < π * ‖z - c * Complex.I‖ := mul_pos Real.pi_pos (hpos.trans_le hle)
    have hm : 0 < min 1 (π * ‖z - c * Complex.I‖) := lt_min one_pos hr
    have hf : (min 1 (π * ‖z - c * Complex.I‖))⁻¹ ≤ factor C ∅ x := by
      rw [inv_le_comm₀ hm (by linarith)]
      refine le_min (inv_le_one_of_one_le₀ h1) ?_
      rw [inv_le_comm₀ (by linarith) hr, factor_eq]
      exact (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hle Real.pi_pos.le)).trans
        (le_max_right _ _)
    have h := norm_cornerDeriv_le (c := c) (z := z) (δ := min 1 (π * ‖z - c * Complex.I‖) / 3)
      (by positivity) ((by ring : _ = _).trans_le (le_cornerSize c hre))
    rw [one_div_div, div_eq_mul_inv] at h
    linarith
  rw [unscale, ← Real.sqrt_sq (zero_le_one.trans h1), ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [puncturedDensity, add_mul, one_mul]
  refine add_le_add (by nlinarith) ((Finset.sum_le_card_nsmul C _ _ fun c hc =>
    pow_le_pow_left₀ (norm_nonneg _) (key c hc) 2).trans_eq ?_)
  rw [nsmul_eq_mul]
  ring

/-- The conformal factor that is given by the distance to the nearest puncture is at most six times
the square root of the density of the proofs. -/
theorem factor_le (C : Finset ℝ) {x : ℝ × ℝ} (hx : x ∈ puncturedStrip C) :
    factor C ∅ x ≤ 6 * unscale C x := by
  have h1 : 1 ≤ unscale C x := Real.one_le_sqrt.2 (one_le_puncturedDensity C x)
  have hre : (Complex.equivRealProdCLM.symm x).re ∈ Icc (0 : ℝ) 1 := by
    simpa [Complex.equivRealProdCLM_symm_apply] using hx.1.1
  rw [factor_eq]
  refine max_le (by linarith) ?_
  set P : Set ℂ := (fun t : ℝ => (t : ℂ) * Complex.I) '' C
  set z := Complex.equivRealProdCLM.symm x
  rcases P.eq_empty_or_nonempty with hP | hP
  · rw [hP, Metric.infDist_empty, mul_zero, inv_zero]
    linarith
  obtain ⟨_, ⟨c, hc, rfl⟩, hd⟩ := (C.finite_toSet.image fun t : ℝ =>
    (t : ℂ) * Complex.I).isCompact.exists_infDist_eq_dist hP z
  rw [hd, dist_eq_norm]
  set r := π * ‖z - c * Complex.I‖ with hr
  rcases le_or_gt 1 r with h | h
  · linarith [inv_le_one_of_one_le₀ h]
  have hζ : ‖(π * Complex.I * (z - c * Complex.I) : ℂ)‖ = r := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hne : cornerExp c z - 1 ≠ 0 := fun e => hx.2 c hc (by
    rw [cornerSize, show cornerExp c z - 1 = 0 from e, map_zero])
  have h2 : ‖cornerExp c z - 1‖ ≤ 2 * r := hζ ▸ Complex.norm_exp_sub_one_le (hζ.trans_le h.le)
  have h3 : 1 / 3 ≤ ‖cornerExp c z‖ := by
    rw [cornerExp, Complex.norm_exp]
    have hre := (Complex.abs_re_le_norm (π * Complex.I * (z - c * Complex.I) : ℂ)).trans_eq hζ
    refine le_trans ?_ (Real.exp_le_exp.2 (show -1 ≤ _ by linarith [(abs_le.1 hre).1]))
    have he : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (-1)]
  have h4 : r⁻¹ ≤ 6 * ‖cornerDeriv c z‖ := by
    rw [cornerDeriv, norm_div, norm_sub_rev]
    have hpos := norm_pos_iff.2 hne
    calc r⁻¹ = 6 * (1 / 3 / (2 * r)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div₀ (norm_nonneg _) h3 hpos h2) (by norm_num)
  refine h4.trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (by norm_num))
  exact (Finset.single_le_sum (f := fun c => ‖cornerDeriv c z‖ ^ 2) (fun _ _ => sq_nonneg _)
    hc).trans (le_add_of_nonneg_left zero_le_one)

variable {C : Finset ℝ} {ρ : ℝ × ℝ → ℝ}

/-- The square root of the density of the proofs is at most a multiple of the conformal factor of a
metric with strip-like ends. -/
theorem exists_unscale_le_mul (hρ : HasStripLikeEnds C ∅ ρ) :
    ∃ K : ℝ≥0, ∀ x ∈ domain C ∅, unscale C x ≤ K * ρ x := by
  obtain ⟨K, hK⟩ := exists_unscale_le C
  obtain ⟨L, hL⟩ := (isStripLike_factor C ∅).exists_le_mul hρ.isStripLike
  refine ⟨K.toNNReal * L, fun x hx => ?_⟩
  have h0 : 0 ≤ factor C ∅ x := zero_le_one.trans (le_max_left _ _)
  calc unscale C x ≤ K * factor C ∅ x := hK x (by rwa [puncturedStrip_eq_domain])
    _ ≤ K.toNNReal * (L * ρ x) := mul_le_mul (Real.le_coe_toNNReal K) (hL x hx) h0 (by positivity)
    _ = _ := by rw [NNReal.coe_mul, mul_assoc]

/-- The conformal factor of a metric with strip-like ends is at most a multiple of the square root
of the density of the proofs. -/
theorem exists_le_mul_unscale (hρ : HasStripLikeEnds C ∅ ρ) :
    ∃ K : ℝ≥0, ∀ x ∈ domain C ∅, ρ x ≤ K * unscale C x := by
  obtain ⟨L, hL⟩ := hρ.isStripLike.exists_le_mul (isStripLike_factor C ∅)
  refine ⟨L * 6, fun x hx => (hL x hx).trans ?_⟩
  rw [NNReal.coe_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (factor_le C (by rwa [puncturedStrip_eq_domain])) L.coe_nonneg

end Published2.Links.PuncturedStrip
