import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.GammaAsymptotic

/-!
# The interpolated quantum factorial outside its strip

`QuantumGroup.SixJAsymptotic.invGamma r` is analytic on `|re z| < r`. Its growth on a vertical
strip of width `1` is exponential, and its functional equation holds outside `|re z| < r` as well,
apart from the integers.

## Main results

* `Published.Links.QuantumGamma.exists_norm_invGamma_le`: the growth on a vertical strip.
* `Published.Links.QuantumGamma.invGamma_eq_sin_mul_of_ne`: the functional equation on the plane.
-/

noncomputable section

open Complex Filter Topology
open _root_.QuantumGroup.SixJAsymptotic
open SixJ (stirlingRem stirlingStep)

namespace Published.Links.QuantumGamma

variable {r : ℕ} {z : ℂ}

/-- The potential decreases at most like `π / 2` times the distance from the real axis. -/
theorem sinRate_ge {v : ℂ} (h0 : 0 < v.re) (h1 : v.re < 1) :
    sinRate v.re - Real.pi / 2 * |v.im| ≤ sinRate v := by
  have key : ∀ y : ℝ, 0 ≤ y →
      sinRate v.re - Real.pi / 2 * y ≤ sinRate ((v.re : ℂ) + y * I) := by
    intro y hy
    have hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun t : ℝ => sinRate ((v.re : ℂ) + t * I))
        (-sineAngle v.re t) t := by
      intro t ht
      have hs : ((v.re : ℂ) + t * I) ∈ slitPlane := Or.inl (by simpa using h0)
      have h := (hasDerivAt_sinPotential (v := (v.re : ℂ) + t * I)
        (show |((v.re : ℂ) + t * I).re| < 1 by simpa [abs_of_pos h0] using h1) hs).comp t
        (((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (v.re : ℂ))
      refine (reCLM.hasFDerivAt.comp_hasDerivAt t h).congr_deriv ?_
      have h2 := sinLog_im (v := (v.re : ℂ) + t * I) (by simpa using h0.le) (by simpa using h1)
        (by simpa using ht) (slitPlane_ne_zero hs)
      simp at h2 ⊢
      exact h2
    have h2 := Convex.mul_sub_le_image_sub_of_le_deriv (D := Set.Ici (0 : ℝ)) (convex_Ici 0)
      (f := fun t : ℝ => sinRate ((v.re : ℂ) + t * I)) (C := -(Real.pi / 2))
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hd t (interior_subset ht)).deriv]
        exact neg_le_neg (sineAngle_mem ⟨h0.le, h1.le⟩).2) 0 Set.self_mem_Ici y hy hy
    simp only [ofReal_zero, zero_mul, add_zero, sub_zero] at h2
    linarith
  rcases le_total 0 v.im with h | h
  · have := key v.im h
    rwa [re_add_im, ← abs_of_nonneg h] at this
  · have := key (-v.im) (neg_nonneg.2 h)
    rw [← sinRate_conj (show |v.re| < 1 by rwa [abs_of_pos h0]), abs_of_nonpos h]
    convert this using 2
    refine Complex.ext (by simp) (by simp)

/-- On a vertical strip the sum of the variations of Stirling's remainders is `o (im z)`. -/
theorem exists_norm_remainderSum_le' (hr : 2 ≤ r) {ε : ℝ} (hε : 0 < ε) : ∃ K : ℝ, ∀ z : ℂ,
    1 / 2 ≤ z.re → z.re ≤ 3 / 2 → ‖remainderSum r z‖ ≤ K + ε * |z.im| := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_stirlingRem_le
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_stirlingRem_sub_le
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have ht := (tendsto_sum_nat_add fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2).const_mul (8 * C₂)
  rw [mul_zero] at ht
  obtain ⟨N, hN, hN1⟩ := ((ht.eventually_le_const hε).and (eventually_ge_atTop 1)).exists
  refine ⟨N * (4 * C₁) + ε * (3 / 2), fun z h3 h4 => ?_⟩
  have hz : z ∈ levelStrip r := show |z.re| < r from abs_lt.2 ⟨by linarith, by linarith⟩
  have hre : ∀ m : ℕ, (((m : ℂ) + 1) * r + z).re = ((m : ℝ) + 1) * r + z.re ∧
      (((m : ℂ) + 1) * r - z).re = ((m : ℝ) + 1) * r - z.re := fun m => by
    constructor <;> simp
  have hlow : ∀ m : ℕ, 2 * ((m : ℝ) + 1) ≤ ((m : ℝ) + 1) * r := fun m => by
    rw [mul_comm]
    gcongr
  rw [remainderSum, ← (summable_remainderTerm hz).sum_add_tsum_nat_add N]
  refine (norm_add_le _ _).trans ?_
  have hfin : ‖∑ m ∈ Finset.range N, remainderTerm r z m‖ ≤ N * (4 * C₁) := by
    refine (norm_sum_le_of_le _ (f := remainderTerm r z) (n := fun _ => 4 * C₁)
      fun m _ => ?_).trans_eq (by simp)
    obtain ⟨e1, e2⟩ := hre m
    have hm := Nat.cast_nonneg (α := ℝ) m
    have b1 : 1 / 2 ≤ (((m : ℂ) + 1) * r + z).re := by linarith [hlow m]
    have b2 : 1 / 2 ≤ (((m : ℂ) + 1) * r - z).re := by linarith [hlow m]
    have key : ∀ w : ℂ, 1 / 2 ≤ w.re → ‖stirlingRem w‖ ≤ 2 * C₁ := fun w hw =>
      (h1 w hw).trans (by rw [div_le_iff₀ (by linarith)]; nlinarith)
    exact (norm_sub_le _ _).trans (by linarith [key _ b1, key _ b2])
  have htail : ‖∑' m, remainderTerm r z (m + N)‖ ≤ ε * ‖z‖ := by
    have hs := ((summable_one_div_succ_sq.comp_injective (add_left_injective N)).mul_left
      (8 * C₂ * ‖z‖)).hasSum
    refine (tsum_of_norm_bounded hs fun m => ?_).trans ?_
    · obtain ⟨e1, e2⟩ := hre (m + N)
      have hm : (1 : ℝ) ≤ (m + N : ℕ) := by exact_mod_cast (by omega : 1 ≤ m + N)
      refine (h2 ((((m + N : ℕ) : ℝ) + 1) / 2) (by linarith) _ _ ?_ ?_).trans_eq ?_
      · linarith [hlow (m + N)]
      · linarith [hlow (m + N)]
      · rw [show (((m + N : ℕ) : ℂ) + 1) * r + z - ((((m + N : ℕ) : ℂ) + 1) * r - z) = 2 * z by
          ring, norm_mul, Complex.norm_ofNat, Function.comp_apply]
        field_simp
        ring
    · rw [tsum_mul_left, mul_right_comm]
      exact mul_le_mul_of_nonneg_right hN (norm_nonneg z)
  have hn : ‖z‖ ≤ 3 / 2 + |z.im| := (norm_le_abs_re_add_abs_im z).trans (by
    rw [abs_of_pos (by linarith : 0 < z.re)]
    linarith)
  nlinarith

/-- On a vertical strip of width `1` the function grows at most like `exp (π |im z|)`. -/
theorem exists_norm_invGamma_le (hr : 2 ≤ r) : ∃ K : ℝ, ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 3 / 2 →
    ‖invGamma r z‖ ≤ K * Real.exp (Real.pi * |z.im|) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  obtain ⟨C, hC, h1⟩ := _root_.QuantumGroup.SixJAsymptotic.exists_norm_stirlingRem_le
  obtain ⟨K, hK⟩ := exists_norm_remainderSum_le' hr (ε := Real.pi / 4) (by positivity)
  have hc : ContinuousOn (fun x : ℝ => sinRate x) (Set.Icc (1 / 2 / r) (3 / 2 / r)) := by
    refine continuousOn_sinRate.comp continuous_ofReal.continuousOn fun x hx => ?_
    have h2 : 3 / 2 / (r : ℝ) < 1 := by rw [div_lt_one hr0]; linarith
    show |(x : ℂ).re| < 1
    rw [ofReal_re, abs_lt]
    exact ⟨by linarith [hx.1, show 0 < 1 / 2 / (r : ℝ) by positivity], hx.2.trans_lt h2⟩
  obtain ⟨A, hA⟩ := (isCompact_Icc.image_of_continuousOn hc).bddBelow
  set c : ℝ := Real.log (2 * Real.pi ^ 2 / r) / 2
  refine ⟨Real.exp (-(r * A) - c + 2 * C + K), fun z h3 h4 => ?_⟩
  have hz : z ∈ levelStrip r := show |z.re| < r from abs_lt.2 ⟨by linarith, by linarith⟩
  have hv := div_mem_unitStrip hz
  have hre : (z / r).re = z.re / r := by simp
  have him : (z / r).im = z.im / r := by simp
  rw [invGamma_eq_exp hz (Or.inl (by linarith)), norm_exp, ← Real.exp_add, Real.exp_le_exp]
  have h5 : A - Real.pi / 2 * (|z.im| / r) ≤ sinRate (z / r) := by
    have h6 := sinRate_ge (v := z / r) (by rw [hre]; positivity) (abs_lt.1 hv).2
    rw [him, abs_div, abs_of_pos hr0, hre] at h6
    refine le_trans (sub_le_sub_right (hA ⟨z.re / r, ⟨?_, ?_⟩, rfl⟩) _) h6 <;> gcongr
  have h6 : (sinLog (z / r)).re ≤ Real.pi * (|z.im| / r) := by
    rw [← Real.exp_le_exp, ← norm_exp, exp_sinLog hv (div_ne_zero (fun h => by
      rw [h] at h3; norm_num at h3) (by exact_mod_cast hr0.ne'))]
    refine (norm_sin_le_exp _).trans_eq ?_
    rw [im_ofReal_mul, him, abs_mul, abs_of_pos Real.pi_pos, abs_div, abs_of_pos hr0]
  have h7 : (-gammaLog r z).re = -(r * sinRate (z / r)) + (sinLog (z / r)).re / 2 - c -
      (stirlingRem z + remainderSum r z).re := by
    rw [gammaLog, neg_re, add_re, add_re, sub_re, ofReal_re, sinRate, ← ofReal_natCast,
      re_ofReal_mul, div_ofNat_re]
    ring
  have h8 : -(stirlingRem z + remainderSum r z).re ≤ 2 * C + (K + Real.pi / 4 * |z.im|) := by
    refine (neg_le_abs _).trans ((abs_re_le_norm _).trans ((norm_add_le _ _).trans
      (add_le_add ((h1 z h3).trans ?_) (hK z h3 h4))))
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h9 : r * (A - Real.pi / 2 * (|z.im| / r)) = r * A - Real.pi / 2 * |z.im| := by field_simp
  have h10 : Real.pi * (|z.im| / r) ≤ Real.pi * (|z.im| / 2) := by gcongr
  have h11 := mul_le_mul_of_nonneg_left h5 hr0.le
  rw [h9] at h11
  rw [h7]
  linarith

/-- Stirling's logarithm of `Γ` satisfies the functional equation on the whole plane. -/
theorem stirlingLogGamma_add_one (w : ℂ) :
    stirlingLogGamma (w + 1) = stirlingLogGamma w + log w := by
  have hs : Summable fun n : ℕ => stirlingStep (w + n) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (-w.re)
    refine (summable_nat_add_iff N).1 ((SixJ.summable_stirlingStep (w := w + N)
      (mem_slitPlane_of_re_pos (by simp; linarith))).congr fun n => ?_)
    push_cast
    congr 1
    ring
  have h : stirlingRem w = stirlingStep w + stirlingRem (w + 1) := by
    rw [stirlingRem, hs.tsum_eq_zero_add, stirlingRem, Nat.cast_zero, add_zero]
    congr 1
    exact tsum_congr fun n => by rw [Nat.cast_add_one, add_assoc, add_comm (1 : ℂ)]
  rw [stirlingLogGamma, stirlingLogGamma, h, stirlingStep]
  ring

/-- The summands of the logarithm in terms of Stirling's logarithm, also outside the strip. -/
theorem corrTerm_eq (hr : 0 < r) {m : ℕ} (hz : ((m : ℂ) + 1) * r + z ≠ 0) :
    corrTerm r z m = stirlingLogGamma (((m : ℂ) + 1) * r + z) -
      stirlingLogGamma (((m : ℂ) + 1) * r - z + 1) - (2 * z - 1) * Real.log (((m : ℝ) + 1) * r) -
        if z = ((m : ℂ) + 1) * r then (Real.log (((m : ℝ) + 1) * r) : ℂ) / 2 else 0 := by
  set M : ℂ := ((m : ℂ) + 1) * r with hM
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  have hMr : (0 : ℝ) < ((m : ℝ) + 1) * r := by positivity
  have hMc : M = ((((m : ℝ) + 1) * r : ℝ) : ℂ) := by rw [hM]; push_cast; ring
  have hM0 : M ≠ 0 := by rw [hMc]; exact ofReal_ne_zero.2 hMr.ne'
  have e1 : z / r / ((m : ℂ) + 1) = z / M := by rw [hM, div_div, mul_comm (r : ℂ)]
  have l1 : log (M + z) = (Real.log (((m : ℝ) + 1) * r) : ℂ) + log (1 + z / M) := by
    rw [← log_ofReal_mul hMr (fun h => hz (by field_simp at h; simpa using h)), ← hMc]
    congr 1; field_simp
  have p1 : (r : ℂ) * ((m : ℂ) + 1 + z / r) = M + z := by rw [hM]; field_simp
  have p2 : (r : ℂ) * ((m : ℂ) + 1 - z / r) = M - z := by rw [hM]; field_simp
  have p3 : (r : ℂ) * (z / r) = z := mul_div_cancel₀ _ hr0
  rw [stirlingLogGamma_add_one, corrTerm, sinPrimTerm, sinTerm, e1, remainderTerm, stirlingLogGamma,
    stirlingLogGamma, l1, ← hM]
  split_ifs with h
  · rw [h, sub_self, div_self hM0, sub_self, log_zero]
    rw [h] at p1 p3
    linear_combination log (1 + 1) * p1 - 2 * p3
  · have l2 : log (M - z) = (Real.log (((m : ℝ) + 1) * r) : ℂ) + log (1 - z / M) := by
      rw [← log_ofReal_mul hMr (fun h' => h (by field_simp at h'; linear_combination -h')), ← hMc]
      congr 1; field_simp
    rw [l2]
    linear_combination log (1 + z / M) * p1 - log (1 - z / M) * p2 - 2 * p3

/-- The series of the logarithm converges on the whole plane. -/
theorem hasSum_corrTerm_of_pos (hr : 0 < r) (z : ℂ) : HasSum (corrTerm r z) (gammaCorr r z) := by
  refine (((summable_sinTerm (z / r)).2.hasSum.mul_left (r : ℂ)).sub
    ((summable_sinTerm (z / r)).1.hasSum.div_const 2)).add (Summable.hasSum ?_)
  obtain ⟨C, hC, h⟩ := exists_norm_stirlingRem_sub_le
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast hr
  refine (summable_one_div_succ_sq.mul_left (8 * C * ‖z‖)).of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop ⌈2 * |z.re| + 2⌉₊] with m hm
  have hm' : 2 * |z.re| + 2 ≤ (m : ℝ) := Nat.ceil_le.1 hm
  have ha := abs_le.1 (le_refl |z.re|)
  have key : ((m : ℝ) + 1) / 2 ≤ ((m : ℝ) + 1) * r - |z.re| := by nlinarith
  refine (h (((m : ℝ) + 1) / 2) (by linarith [abs_nonneg z.re]) _ _ ?_ ?_).trans ?_
  · simp only [add_re, mul_re, natCast_re, natCast_im, one_re, add_im, one_im, mul_zero, sub_zero]
    linarith
  · simp only [sub_re, add_re, mul_re, natCast_re, natCast_im, one_re, add_im, one_im, mul_zero,
      sub_zero]
    linarith
  · rw [show ((m : ℂ) + 1) * r + z - (((m : ℂ) + 1) * r - z) = 2 * z by ring, norm_mul,
      Complex.norm_ofNat, div_pow, mul_one_div, div_div_eq_mul_div, div_mul_eq_mul_div]
    exact le_of_eq (by ring)

/-- **The functional equation outside the strip.**  At `z = r - 1` there is an extra factor. -/
theorem invGamma_eq_sin_mul_of_ne (hr : 0 < r)
    (h : ∀ m n : ℕ, ((m : ℂ) + 1) * r + z ≠ -n ∧ ((m : ℂ) + 1) * r - z ≠ -n) :
    invGamma r z = (if z + 1 = r then exp (-(Real.log r / 2)) else 1) *
      (sin (Real.pi * z / r) * invGamma r (z + 1)) := by
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  set κ : ℂ := if z + 1 = r then exp (-(Real.log r / 2)) else 1 with hκ
  have hκ0 : κ ≠ 0 := by
    rw [hκ]; split_ifs
    · exact exp_ne_zero _
    · exact one_ne_zero
  have hfac : ∀ m : ℕ, exp (corrTerm r (z + 1) m) =
      exp (corrTerm r z m) * ((1 - (z / r) ^ 2 / ((m : ℂ) + 1) ^ 2) * if m = 0 then κ else 1) := by
    intro m
    set M : ℂ := ((m : ℂ) + 1) * r with hM
    have hMr : (0 : ℝ) < ((m : ℝ) + 1) * r := by positivity
    have a1 : M + z ≠ 0 := by simpa using (h m 0).1
    have a2 : M - z ≠ 0 := by simpa using (h m 0).2
    have a3 : M + (z + 1) ≠ 0 := fun h' => (h m 1).1 (by push_cast; linear_combination h')
    have c1 := corrTerm_eq hr a1
    rw [← hM, if_neg fun h' => a2 (sub_eq_zero.2 h'.symm), sub_zero, stirlingLogGamma_add_one] at c1
    have c2 := corrTerm_eq hr a3
    rw [← hM, show M - (z + 1) + 1 = M - z by ring, ← add_assoc, stirlingLogGamma_add_one] at c2
    have hL : exp (2 * (Real.log (((m : ℝ) + 1) * r) : ℂ)) = M ^ 2 := by
      rw [two_mul, exp_add, ← ofReal_exp, Real.exp_log hMr, hM]
      push_cast
      ring
    have hM0 : M ≠ 0 := mul_ne_zero (Nat.cast_add_one_ne_zero m) hr0
    have hκm : exp (-if z + 1 = M then (Real.log (((m : ℝ) + 1) * r) : ℂ) / 2 else 0) =
        if m = 0 then κ else 1 := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp only [hM, hκ]
        split_ifs <;> simp_all
      · rw [if_neg hm.ne', if_neg, neg_zero, exp_zero]
        intro h'
        obtain ⟨n, hn⟩ : ∃ n, m * r = n + 1 := ⟨m * r - 1, by
          have := Nat.mul_pos hm hr
          omega⟩
        refine (h 0 n).2 ?_
        have hn' : (m : ℂ) * r = n + 1 := by exact_mod_cast hn
        rw [hM] at h'
        push_cast
        linear_combination -h' - hn'
    rw [show corrTerm r (z + 1) m = corrTerm r z m + log (M + z) + log (M - z) -
      2 * (Real.log (((m : ℝ) + 1) * r) : ℂ) +
        -(if z + 1 = M then (Real.log (((m : ℝ) + 1) * r) : ℂ) / 2 else 0) by
      linear_combination c2 - c1, exp_add, exp_sub, exp_add, exp_add, exp_log a1, exp_log a2, hL,
      hκm]
    have e2 : (z / r) ^ 2 / ((m : ℂ) + 1) ^ 2 = z ^ 2 / M ^ 2 := by
      rw [hM, div_pow, div_div, mul_pow, mul_comm ((r : ℂ) ^ 2)]
    rw [e2]
    field_simp
    ring
  have hp : Tendsto (fun n : ℕ => ∏ m ∈ Finset.range n,
      (1 - (z / r) ^ 2 / ((m : ℂ) + 1) ^ 2)) atTop
      (𝓝 (exp (gammaCorr r (z + 1)) / exp (gammaCorr r z) / κ)) := by
    refine (((hasSum_corrTerm_of_pos hr (z + 1)).cexp.tendsto_prod_nat.div
      (hasSum_corrTerm_of_pos hr z).cexp.tendsto_prod_nat (exp_ne_zero _)).div_const κ).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp_apply, Pi.div_apply, hfac, Finset.prod_mul_distrib]
    rw [Finset.prod_ite_eq' (Finset.range n) 0 fun _ => κ, if_pos (Finset.mem_range.2 hn),
      mul_div_cancel_left₀ _ (Finset.prod_ne_zero_iff.2 fun m _ => exp_ne_zero _),
      mul_div_cancel_right₀ _ hκ0]
  have hsin : sin (Real.pi * z / r) =
      Real.pi * (z / r) * (exp (gammaCorr r (z + 1)) / exp (gammaCorr r z) / κ) := by
    rw [mul_div_assoc]
    exact tendsto_nhds_unique (Complex.tendsto_euler_sin_prod (z / r))
      (hp.const_mul ((Real.pi : ℂ) * (z / r)))
  have hpr : (0 : ℝ) < Real.pi / r := by positivity
  rw [invGamma, invGamma, one_div_Gamma_eq_self_mul_one_div_Gamma_add_one z, hsin,
    exp_sub (-(z * (Real.log (Real.pi / r) : ℂ))),
    exp_sub (-((z + 1) * (Real.log (Real.pi / r) : ℂ))),
    show -((z + 1) * (Real.log (Real.pi / r) : ℂ)) =
      -(z * (Real.log (Real.pi / r) : ℂ)) - (Real.log (Real.pi / r) : ℂ) by ring, exp_sub,
    ← ofReal_exp, Real.exp_log hpr]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have := exp_ne_zero (gammaCorr r (z + 1))
  have := exp_ne_zero (gammaCorr r z)
  field_simp

end Published.Links.QuantumGamma
