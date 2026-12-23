import Canon.Lemmas.BordismPresentation.Model.PlaneSmale

/-!
# Isotopies of the plane that fix the origin

By Smale's theorem a diffeomorphism of the plane with compact support is joined to the identity by
diffeomorphisms with one compact support. If it fixes the origin, the isotopy can be chosen to fix
the origin as well: the track of the origin is brought back by a family of small shears.

## Main result

* `Published.Links.PseudoAnosov.exists_isotopy_fixing_zero`
-/

noncomputable section

open Set Function Topology Complex
open scoped ContDiff

namespace Published.Links.PseudoAnosov

/-- A smooth cut-off of the plane, one on a given disc, zero outside a larger one, with small
slopes in all directions. -/
theorem exists_flatCutoff (R : ℝ) : ∃ (χ : ℂ → ℝ) (R' : ℝ), ContDiff ℝ ∞ χ ∧
    (∀ z, ‖z‖ ≤ R → χ z = 1) ∧ (∀ z, R' ≤ ‖z‖ → χ z = 0) ∧ (∀ z, |χ z| ≤ 1) ∧
    ∀ (a : ℝ) (z e : ℂ), |a| ≤ R → ‖e‖ = 1 → -1 < lineDeriv ℝ (fun w => a * χ w) z e := by
  set L : ℝ := 8 * (|R| + 1) with hL
  have hL0 : 0 < L := by positivity
  refine ⟨fun z => Real.smoothTransition (2 - ‖z‖ ^ 2 / L ^ 2), 2 * L,
    Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _)),
    fun z hz => ?_, fun z hz => ?_, fun z => ?_, fun a z e ha he => ?_⟩
  · refine Real.smoothTransition.one_of_one_le ?_
    have h1 : ‖z‖ ≤ L := by linarith [le_abs_self R, abs_nonneg R]
    have h2 : ‖z‖ ^ 2 / L ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg z) h1 2
    linarith
  · refine Real.smoothTransition.zero_of_nonpos ?_
    have h2 : 2 ≤ ‖z‖ ^ 2 / L ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [norm_nonneg z]
    linarith
  · rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · have h1 : HasDerivAt (fun t : ℝ => z + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z
    have h2 := h1.norm_sq
    rw [zero_smul, add_zero] at h2
    have h3 : HasDerivAt (fun t : ℝ => 2 - ‖z + t • e‖ ^ 2 / L ^ 2)
        (-(2 * inner ℝ z e / L ^ 2)) 0 := (h2.div_const _).const_sub 2
    have h4 := (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
      (2 - ‖z + (0 : ℝ) • e‖ ^ 2 / L ^ 2)).hasDerivAt.comp (0 : ℝ) h3).const_mul a
    have h5 : lineDeriv ℝ (fun w => a * Real.smoothTransition (2 - ‖w‖ ^ 2 / L ^ 2)) z e = _ :=
      h4.deriv
    rw [h5, zero_smul, add_zero]
    set u := 2 - ‖z‖ ^ 2 / L ^ 2 with hu
    rcases le_or_gt u 0 with h | h
    · rw [Real.deriv_smoothTransition_of_nonpos h]
      norm_num
    · have h6 : ‖z‖ ^ 2 < (2 * L) ^ 2 := by
        have : ‖z‖ ^ 2 / L ^ 2 < 2 := by linarith
        rw [div_lt_iff₀ (by positivity)] at this
        nlinarith
      have h7 : ‖z‖ < 2 * L := lt_of_pow_lt_pow_left₀ 2 (by positivity) h6
      have h8 : |inner ℝ z e| ≤ 2 * L := (abs_real_inner_le_norm z e).trans (by
        rw [he, mul_one]; exact h7.le)
      have h9 : |deriv Real.smoothTransition u| ≤ 2 := by
        rw [abs_of_nonneg (Real.deriv_smoothTransition_nonneg u)]
        exact Real.deriv_smoothTransition_le_two u
      have h10 : |a * (deriv Real.smoothTransition u * -(2 * inner ℝ z e / L ^ 2))| < 1 := by
        rw [abs_mul, abs_mul, abs_neg, abs_div, abs_mul, abs_two, abs_of_pos (pow_pos hL0 2)]
        have h11 : 2 * |inner ℝ z e| / L ^ 2 ≤ 4 / L := by
          rw [div_le_div_iff₀ (by positivity) hL0]
          nlinarith
        have h12 : |deriv Real.smoothTransition u| * (2 * |inner ℝ z e| / L ^ 2) ≤ 2 * (4 / L) :=
          mul_le_mul h9 h11 (by positivity) (by norm_num)
        have h13 : |a| * (|deriv Real.smoothTransition u| * (2 * |inner ℝ z e| / L ^ 2)) ≤
            |R| * (2 * (4 / L)) :=
          mul_le_mul (ha.trans (le_abs_self R)) h12 (by positivity) (abs_nonneg R)
        refine h13.trans_lt ?_
        rw [show |R| * (2 * (4 / L)) = 8 * |R| / L by ring, div_lt_one hL0]
        linarith
      exact (abs_lt.1 h10).1

/-- A smooth loop of points of the plane at the origin is undone by a smooth family of
diffeomorphisms with one compact support, which is the identity whenever the loop is at the
origin. -/
theorem exists_recentring {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) {R : ℝ} (hR : ∀ t, ‖w t‖ ≤ R) :
    ∃ T Ti : ℝ → ℂ → ℂ, ContDiff ℝ ∞ (fun p : ℝ × ℂ => T p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℂ => Ti p.1 p.2) ∧ (∀ t z, Ti t (T t z) = z) ∧
      (∀ t z, T t (Ti t z) = z) ∧ (∀ t, T t (w t) = 0) ∧ (∀ t, w t = 0 → ∀ z, T t z = z) ∧
      ∃ L, IsCompact L ∧ ∀ t, ∀ z ∉ L, T t z = z := by
  obtain ⟨χ, R', hχ, h1, h0, hle, hslope⟩ := exists_flatCutoff R
  have hre : ∀ t, |(w t).re| ≤ R := fun t => (abs_re_le_norm _).trans (hR t)
  have him : ∀ t, |(w t).im| ≤ R := fun t => (abs_im_le_norm _).trans (hR t)
  have hws : ContDiff ℝ ∞ fun p : ℝ × ℂ => w p.1 := hw.comp contDiff_fst
  obtain ⟨A, hA, hAl, hAr⟩ := BordismPresentation.PlaneSmale.exists_shearInverse (e := (1 : ℂ))
    (B := R) (u := fun t z => -(w t).re * χ z)
    ((reCLM.contDiff.comp hws).neg.mul (hχ.comp contDiff_snd))
    (fun t z => by
      rw [abs_mul, abs_neg]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hle z)).trans (hre t))
    fun t z => hslope _ z 1 (by rw [abs_neg]; exact hre t) (by simp)
  obtain ⟨B, hB, hBl, hBr⟩ := BordismPresentation.PlaneSmale.exists_shearInverse (e := I)
    (B := R) (u := fun t z => -(w t).im * χ z)
    ((imCLM.contDiff.comp hws).neg.mul (hχ.comp contDiff_snd))
    (fun t z => by
      rw [abs_mul, abs_neg]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hle z)).trans (him t))
    fun t z => hslope _ z I (by rw [abs_neg]; exact him t) (by simp)
  let a : ℝ → ℂ → ℂ := fun t z => z + (-(w t).re * χ z) • (1 : ℂ)
  let b : ℝ → ℂ → ℂ := fun t z => z + (-(w t).im * χ z) • I
  have ha : ContDiff ℝ ∞ fun p : ℝ × ℂ => a p.1 p.2 := contDiff_snd.add
    (((reCLM.contDiff.comp hws).neg.mul (hχ.comp contDiff_snd)).smul contDiff_const)
  have hb : ContDiff ℝ ∞ fun p : ℝ × ℂ => b p.1 p.2 := contDiff_snd.add
    (((imCLM.contDiff.comp hws).neg.mul (hχ.comp contDiff_snd)).smul contDiff_const)
  refine ⟨fun t z => b t (a t z), fun t z => A t (B t z), hb.comp (contDiff_fst.prodMk ha),
    hA.comp (contDiff_fst.prodMk hB), fun t z => ?_, fun t z => ?_, fun t => ?_, fun t ht z => ?_,
    Metric.closedBall 0 R', isCompact_closedBall 0 R', fun t z hz => ?_⟩
  · show A t (B t (b t (a t z))) = z
    rw [hBl, hAl]
  · show b t (a t (A t (B t z))) = z
    rw [show a t (A t (B t z)) = B t z from hAr t _]
    exact hBr t z
  · have e1 : a t (w t) = (w t).im * I := by
      simp only [a, h1 _ (hR t)]
      apply Complex.ext <;> simp
    show b t (a t (w t)) = 0
    rw [e1]
    simp only [b, h1 ((w t).im * I) (by simpa using him t)]
    apply Complex.ext <;> simp
  · simp [a, b, ht]
  · have hz' : χ z = 0 := h0 z (by simpa using (not_le.1 (by simpa using hz)).le)
    simp [a, b, hz']

/-- **Smale's theorem with a fixed point.** A diffeomorphism of the plane with compact support
which fixes the origin is joined to the identity by a smooth family of diffeomorphisms with one
compact support which fix the origin. -/
theorem exists_isotopy_fixing_zero {f fi : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hfi : ContDiff ℝ ∞ fi)
    (hl : LeftInverse fi f) {K : Set ℂ} (hK : IsCompact K) (hfK : ∀ z ∉ K, f z = z)
    (h0 : f 0 = 0) :
    ∃ G Gi : ℝ → ℂ → ℂ, ContDiff ℝ ∞ (fun p : ℝ × ℂ => G p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℂ => Gi p.1 p.2) ∧ (∀ t z, Gi t (G t z) = z) ∧
      (∀ t z, G t (Gi t z) = z) ∧ (∀ z, G 0 z = z) ∧ G 1 = f ∧ (∀ t, G t 0 = 0) ∧
      ∃ L, IsCompact L ∧ ∀ t, ∀ z ∉ L, G t z = z := by
  obtain ⟨G, Gi, hG, hGi, hGl, hGr, hG0, hG1, L, hL, hGL⟩ :=
    BordismPresentation.PlaneSmale.exists_isotopy_to_compactlySupported hf hfi hl hK hfK
  -- the track of the origin is bounded
  obtain ⟨R, hR⟩ := (hL.insert 0).isBounded.subset_closedBall (0 : ℂ)
  have hwR : ∀ t, ‖G t 0‖ ≤ R := fun t => by
    refine mem_closedBall_zero_iff.1 (hR ?_)
    by_contra h
    rw [mem_insert_iff, not_or] at h
    have h2 := hGL t _ h.2
    exact h.1 ((Function.LeftInverse.injective (hGl t)) h2)
  obtain ⟨T, Ti, hT, hTi, hTl, hTr, hTw, hTid, L', hL', hTL⟩ :=
    exists_recentring (w := fun t => G t 0) (hG.comp (contDiff_id.prodMk contDiff_const)) hwR
  refine ⟨fun t z => T t (G t z), fun t z => Gi t (Ti t z), hT.comp (contDiff_fst.prodMk hG),
    hGi.comp (contDiff_fst.prodMk hTi), fun t z => by simp only [hTl, hGl],
    fun t z => by simp only [hGr, hTr],
    fun z => ?_, funext fun z => ?_, hTw, L ∪ L', hL.union hL', fun t z hz => ?_⟩
  · simp only [hTid 0 (hG0 0), hG0]
  · simp only [hTid 1 (by rw [hG1, h0]), hG1]
  · rw [mem_union, not_or] at hz
    simp only [hGL t z hz.1, hTL t z hz.2]

end Published.Links.PseudoAnosov
