/-
Holomorphic sections of eigenlines on a cylinder.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CylinderDbar
import Canon.Lemmas.FurtherProofs.PropertyP.Number.LineProjection

/-!
# Holomorphic sections of eigenlines

Let the components of a line field on the cylinder converge exponentially at both ends.  Then the
eigenline has a holomorphic section without zeros which tends to a given eigenvector on the left
and, up to a factor `exp (π d z)`, to a multiple of a given eigenvector on the right.  A smooth
section with these ends is `σ`, and `∂̄ σ = σ β` with an exponentially small `β`.  So `σ exp η` is
holomorphic if `∂̄ η = -β`.

The quotient of two such sections is a holomorphic function on the cylinder without zeros, so the
section and the number `d` are unique.

## Main results

* `FurtherProofs.PropertyP.IsLineField.exists_isLineSection`: existence.
* `FurtherProofs.PropertyP.IsLineField.eq_of_isLineSection`: uniqueness.
-/

open Set Filter Topology
open scoped ContDiff Quaternion Real
open Complex (I)

noncomputable section

namespace FurtherProofs.PropertyP

variable {a b x y : ℂ → ℍ[ℝ]} {C δ : ℝ}

/-- A continuous function on the cylinder which is bounded near the ends is bounded. -/
theorem exists_forall_le_of_periodic {f : ℂ → ℝ} (hf : Continuous f)
    (hp : ∀ z, f (z + 2 * I) = f z) {r M : ℝ} (hM : ∀ z, r ≤ |z.re| → f z ≤ M) :
    ∃ K, ∀ z, f z ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc.reProdIm (isCompact_Icc (a := (0 : ℝ)) (b := 2))
    (s := Icc (-r) r)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max M K, fun z => ?_⟩
  rcases le_total r |z.re| with h1 | h1
  · exact (hM z h1).trans (le_max_left _ _)
  rw [← (show Function.Periodic f (2 * I) from hp).sub_zsmul_eq (x := z) ⌊z.im / 2⌋]
  refine (le_abs_self _).trans ((hK _ ⟨?_, ?_, ?_⟩).trans (le_max_right _ _))
  · simpa using abs_le.1 h1
  · have := Int.floor_le (z.im / 2)
    simp
    linarith
  · have := Int.lt_floor_add_one (z.im / 2)
    simp
    linarith

theorem dbar_eq_zero {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) :
    HolomorphicCurve.dbar g z = 0 := by
  have h1 : fderiv ℂ g z I = I * fderiv ℂ g z 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [HolomorphicCurve.dbar, hg.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.coe_restrictScalars', h1, smul_eq_mul]
  linear_combination fderiv ℂ g z 1 * Complex.I_mul_I

theorem contDiff_lineDbar {s : ℂ → ℍ[ℝ]} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hs : ContDiff ℝ ∞ s) : ContDiff ℝ ∞ (lineDbar a b s) := by
  have h1 : ∀ e, ContDiff ℝ ∞ fun z => fderiv ℝ s z e := fun e =>
    (hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact ((h1 1).add (ha.mul hs)).add (((h1 I).add (hb.mul hs)).mul contDiff_const)

/-- **Holomorphic sections of the eigenline** with given limits exist. -/
theorem IsLineField.exists_isLineSection (h : IsLineField a b x y) (hδ : 0 < δ)
    (ha : HasEnds C δ a 0 0) (hb : HasEnds C δ b 0 0) {x₀ y₀ x₁ y₁ : ℍ[ℝ]}
    (hx : HasEnds C δ x x₀ x₁) (hy : HasEnds C δ y y₀ y₁) {v w : ℍ[ℝ]} (hv : v ≠ 0)
    (hv' : lineEnd x₀ y₀ v = v * (I : ℂ)) (hw : w ≠ 0) (hw' : lineEnd x₁ y₁ w = w * (I : ℂ)) :
    ∃ (d : ℤ) (s : ℂ → ℍ[ℝ]) (u : ℂ), u ≠ 0 ∧ IsLineSection a b x y d s v (w * u) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (ha 0)
  set E : ℂ → ℝ := fun z => C * Real.exp (-(δ * |z.re|)) with hE
  have hlim : Tendsto (fun t : ℝ => C * Real.exp (-(δ * t))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hδ)).const_mul C
  have ha' : ∀ z, ‖a z‖ ≤ E z := fun z => by simpa using ha z
  have hb' : ∀ z, ‖b z‖ ≤ E z := fun z => by simpa using hb z
  -- the ends
  have hl : ∀ z : ℂ, z.re < 0 → ‖lineProj (x z) (y z) v - v‖ ≤ E z * ‖v‖ := fun z hz =>
    norm_lineProj_sub_le (lineProj_eq_iff.2 hv') (by simpa [hz] using hx z)
      (by simpa [hz] using hy z)
  have hr : ∀ z : ℂ, 0 ≤ z.re → ‖lineProj (x z) (y z) w - w‖ ≤ E z * ‖w‖ := fun z hz =>
    norm_lineProj_sub_le (lineProj_eq_iff.2 hw') (by simpa [not_lt.2 hz] using hx z)
      (by simpa [not_lt.2 hz] using hy z)
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 ≤ R ∧ C * Real.exp (-(δ * R)) ≤ 1 / 2 :=
    ((eventually_ge_atTop 1).and (hlim.eventually_le_const one_half_pos)).exists
  have hER : ∀ z : ℂ, R ≤ |z.re| → E z ≤ 1 / 2 := fun z hz => (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hz hδ.le))) hC).trans hR
  have hhalf : ∀ {z : ℂ} {u : ℍ[ℝ]}, R ≤ |z.re| → ‖lineProj (x z) (y z) u - u‖ ≤ E z * ‖u‖ →
      ‖u‖ / 2 ≤ ‖lineProj (x z) (y z) u‖ := fun {z u} hz hu => by
    have h1 := norm_sub_norm_le u (lineProj (x z) (y z) u)
    rw [norm_sub_rev] at h1
    nlinarith [norm_nonneg u, hER z hz]
  -- a smooth section
  set q : ℂ → ℍ[ℝ] := fun z => v + Real.smoothTransition z.re • (w - v)
  have hq : ContDiff ℝ ∞ q := contDiff_const.add
    ((Real.smoothTransition.contDiff.comp Complex.reCLM.contDiff).smul contDiff_const)
  have hql : ∀ z : ℂ, z.re ≤ 0 → q z = v := fun z hz => by
    simp [q, Real.smoothTransition.zero_of_nonpos hz]
  have hqr : ∀ z : ℂ, 1 ≤ z.re → q z = w := fun z hz => by
    simp [q, Real.smoothTransition.one_of_one_le hz]
  obtain ⟨k, σ, hσ, hσp, hσ0, hσP, hσl, hσr⟩ := h.exists_smooth_section
    (p := fun z => lineProj (x z) (y z) (q z))
    ((contDiff_lineProj h.contDiff.2.2.1 h.contDiff.2.2.2).clm_apply hq)
    (fun z => by simp [q, (h.add z).2.2.1, (h.add z).2.2.2])
    (fun z => lineProj_lineProj (h.sq_eq z) (h.mul_add z) _) (zero_le_one.trans hR1) fun z hz => by
      rw [← norm_pos_iff]
      rcases le_abs'.1 hz with h1 | h1
      · rw [hql z (by linarith)]
        exact (half_pos (norm_pos_iff.2 hv)).trans_le (hhalf hz (hl z (by linarith)))
      · rw [hqr z (by linarith)]
        exact (half_pos (norm_pos_iff.2 hw)).trans_le (hhalf hz (hr z (by linarith)))
  -- its derivative
  have hLs := contDiff_lineDbar h.contDiff.1 h.contDiff.2.1 hσ
  have hLP : ∀ z, lineProj (x z) (y z) (lineDbar a b σ z) = lineDbar a b σ z := fun z => by
    rw [← h.lineDbar_lineProj (hσ.differentiable (by simp) z)]
    simp only [hσP]
  set β : ℂ → ℂ := fun z => lineQuot (σ z) (lineDbar a b σ z)
  have hβe : ∀ z, σ z * (β z : ℂ) = lineDbar a b σ z := fun z =>
    mul_lineQuot (h.re_eq z).2.2.1 (h.re_eq z).2.2.2 (hσP z) (hLP z) (hσ0 z)
  have hβs : ContDiff ℝ ∞ β := contDiff_lineQuot hσ hLs hσ0
  have hβp : ∀ z, β (z + 2 * I) = β z := fun z => by
    have h1 : lineDbar a b σ (z + 2 * I) = lineDbar a b σ z := by
      rw [lineDbar, lineDbar, ← fderiv_comp_add_right]
      simp only [hσp, (h.add z).1, (h.add z).2.1]
    simp only [β, h1, hσp]
  -- the derivative decays
  set M := (1 + (C + (‖x₀‖ + ‖x₁‖) + (C + (‖y₀‖ + ‖y₁‖)))) / 2
  have hM : ∀ z u, ‖lineProj (x z) (y z) u‖ ≤ M * ‖u‖ := fun z u => by
    have h1 : ∀ {f : ℂ → ℍ[ℝ]} {f₀ f₁ : ℍ[ℝ]}, HasEnds C δ f f₀ f₁ →
        ‖f z‖ ≤ C + (‖f₀‖ + ‖f₁‖) := fun {f f₀ f₁} hf => by
      have h2 : C * Real.exp (-(δ * |z.re|)) ≤ C :=
        mul_le_of_le_one_right hC (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
      have h3 := (norm_le_norm_add_norm_sub' (f z) (if z.re < 0 then f₀ else f₁)).trans
        (add_le_add_right ((hf z).trans h2) _)
      split_ifs at h3 <;> linarith [norm_nonneg f₀, norm_nonneg f₁]
    refine (norm_lineProj_le _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    simp only [M]
    linarith [h1 hx, h1 hy]
  have hend : ∀ (z : ℂ) (u : ℍ[ℝ]) (g : ℂ → ℂ),
      σ =ᶠ[𝓝 z] (fun z => lineProj (x z) (y z) u * (g z : ℂ)) → DifferentiableAt ℂ g z →
        g z ≠ 0 → u ≠ 0 → ‖u‖ / 2 ≤ ‖lineProj (x z) (y z) u‖ → ‖β z‖ ≤ 4 * M * E z :=
    fun z u g hg hgd hg0 hu hu' => by
      have h1 : lineDbar a b σ z =
          lineProj (x z) (y z) (a z * u + b z * u * (I : ℂ)) * (g z : ℂ) := by
        have h2 : lineDbar a b σ z =
            lineDbar a b (fun z => lineProj (x z) (y z) u * (g z : ℂ)) z := by
          rw [lineDbar, lineDbar, hg.fderiv_eq, hg.eq_of_nhds]
        rw [h2, lineDbar_mul (((contDiff_lineProj h.contDiff.2.2.1 h.contDiff.2.2.2).clm_apply
          contDiff_const).differentiable (by simp) z) (hgd.restrictScalars ℝ), dbar_eq_zero hgd,
          h.lineDbar_lineProj (differentiableAt_const u)]
        simp [lineDbar]
      have h2 : ‖σ z‖ * ‖β z‖ = ‖lineDbar a b σ z‖ := by rw [← hβe, norm_mul, norm_coeComplex]
      rw [h1, hg.eq_of_nhds, norm_mul, norm_mul, mul_right_comm] at h2
      have h3 := mul_right_cancel₀ (norm_ne_zero_iff.2 (coeComplex_ne_zero hg0)) h2
      have h4 : ‖a z * u + b z * u * (I : ℂ)‖ ≤ 2 * E z * ‖u‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul_coeComplex_I, norm_mul, norm_mul]
        nlinarith [ha' z, hb' z, norm_nonneg u]
      have h5 : ‖u‖ / 2 * ‖β z‖ ≤ ‖u‖ / 2 * (4 * M * E z) := by
        refine (mul_le_mul_of_nonneg_right hu' (norm_nonneg _)).trans (h3.le.trans
          ((hM z _).trans ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq (by ring))))
      exact le_of_mul_le_mul_left h5 (half_pos (norm_pos_iff.2 hu))
  obtain ⟨K, hK⟩ := exists_forall_le_of_periodic (f := fun z => ‖β z‖ * Real.exp (δ * |z.re|))
    (r := R + 2) (M := 4 * M * C) (by
      have := hβs.continuous
      fun_prop) (fun z => by simp [hβp]) fun z hz => by
        have h1 : ‖β z‖ ≤ 4 * M * E z := by
          rcases le_abs'.1 hz with h1 | h1
          · refine hend z v (fun _ => 1) ?_ (differentiableAt_const _) one_ne_zero hv
              (hhalf (by linarith) (hl z (by linarith)))
            filter_upwards [Complex.continuous_re.continuousAt.eventually_lt_const
              (show z.re < -R by linarith)] with u hu
            rw [hσl u hu.le, hql u (by linarith), Quaternion.coeComplex_one, mul_one]
          · refine hend z w (fun z => Complex.exp (π * k * z)) ?_
              ((differentiableAt_id.const_mul _).cexp) (Complex.exp_ne_zero _) hw
              (hhalf (by linarith) (hr z (by linarith)))
            filter_upwards [Complex.continuous_re.continuousAt.eventually_const_lt
              (show R + 1 < z.re by linarith)] with u hu
            rw [hσr u hu.le, hqr u (by linarith)]
        refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq ?_
        rw [hE, mul_assoc, mul_assoc C, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  obtain ⟨η, hη, hηp, hηb, hη0, hη1⟩ := exists_dbar_eq_cylinder (b := fun z => -β z) hβs.neg
    (fun z => by simp only [hβp]) (C := K) hδ fun z => by
      rw [norm_neg, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      exact hK z
  have hηd := fun z => hη.differentiable (by simp) z
  set η₁ := ∫ z in {z : ℂ | z.im ∈ Ioc (-1 : ℝ) 1}, -β z / 2
  refine ⟨-k, fun z => σ z * (Complex.exp (η z) : ℂ), Complex.exp η₁, Complex.exp_ne_zero _,
    hσ.mul (coeCLM.contDiff.comp (Complex.contDiff_exp.comp hη)), fun z => by rw [hσp, hηp],
    fun z => mul_ne_zero (hσ0 z) (coeComplex_ne_zero (Complex.exp_ne_zero _)),
    fun z => lineProj_eq_iff.1 ((lineProj_mul _ _ _ _).trans (by rw [hσP])), fun z => ?_, ?_, ?_⟩
  · rw [lineDbar_mul (hσ.differentiable (by simp) z) (hηd z).cexp, dbar_exp (hηd z), hηb, ← hβe,
      mul_assoc, ← _root_.mul_add, ← Quaternion.coeComplex_mul, ← Quaternion.coeComplex_add]
    have h2 : β z * Complex.exp (η z) + Complex.exp (η z) * -β z = 0 := by ring
    rw [h2, Quaternion.coeComplex_zero, mul_zero]
  · have h1 : Tendsto σ (comap Complex.re atBot) (𝓝 v) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun z => norm_nonneg _)
        ?_ (g := fun z => E z * ‖v‖) ?_)
      · filter_upwards [tendsto_comap.eventually (eventually_le_atBot (-R))] with z hz
        rw [hσl z hz, hql z (by linarith)]
        exact hl z (by linarith)
      · simpa using ((hlim.comp tendsto_abs_atBot_atTop).comp tendsto_comap).mul_const ‖v‖
    simpa [coeCLM_apply] using h1.mul ((coeCLM.continuous.tendsto _).comp hη0.cexp)
  · have h1 : Tendsto (fun z => lineProj (x z) (y z) w) (comap Complex.re atTop) (𝓝 w) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun z => norm_nonneg _)
        ?_ (g := fun z => E z * ‖w‖) ?_)
      · filter_upwards [tendsto_comap.eventually (eventually_ge_atTop 0)] with z hz
        exact hr z hz
      · simpa using ((hlim.comp tendsto_abs_atTop_atTop).comp tendsto_comap).mul_const ‖w‖
    refine (h1.mul ((coeCLM.continuous.tendsto _).comp hη1.cexp)).congr' ?_
    filter_upwards [tendsto_comap.eventually (eventually_ge_atTop (R + 1))] with z hz
    have h2 : π * k * z + (η z + π * (-k : ℤ) * z) = η z := by
      push_cast
      ring
    rw [hσr z hz, hqr z (by linarith), mul_assoc, mul_assoc, ← Quaternion.coeComplex_mul,
      ← Quaternion.coeComplex_mul, ← Complex.exp_add, ← Complex.exp_add, h2]
    rfl

/-- **Holomorphic sections of the eigenline** are determined by the limit on the left. -/
theorem IsLineField.eq_of_isLineSection (h : IsLineField a b x y) {d d' : ℤ} {s s' : ℂ → ℍ[ℝ]}
    {v w w' : ℍ[ℝ]} (hv : v ≠ 0) (hw : w ≠ 0) (hw' : w' ≠ 0) (hs : IsLineSection a b x y d s v w)
    (hs' : IsLineSection a b x y d' s' v w') : d = d' ∧ s = s' := by
  wlog hd : d ≤ d' generalizing d d' s s' w w'
  · exact (this hw' hw hs' hs (le_of_not_ge hd)).imp Eq.symm Eq.symm
  -- the quotient
  set f : ℂ → ℂ := fun z => lineQuot (s z) (s' z)
  have hfe : ∀ z, s' z = s z * (f z : ℂ) := fun z =>
    (mul_lineQuot (h.re_eq z).2.2.1 (h.re_eq z).2.2.2 (lineProj_eq_iff.2 (hs.lineEnd_eq z))
      (lineProj_eq_iff.2 (hs'.lineEnd_eq z)) (hs.ne_zero z)).symm
  have hfs : ContDiff ℝ ∞ f := contDiff_lineQuot hs.contDiff hs'.contDiff hs.ne_zero
  have hfd : Differentiable ℂ f := fun z => by
    have h1 := lineDbar_mul (a := a) (b := b) (hs.contDiff.differentiable (by simp) z)
      (hfs.differentiable (by simp) z)
    rw [← funext hfe, hs'.lineDbar_eq, hs.lineDbar_eq, zero_mul, zero_add] at h1
    have h2 : HolomorphicCurve.dbar f z = 0 := by
      by_contra h0
      exact mul_ne_zero (hs.ne_zero z) (coeComplex_ne_zero h0) h1.symm
    refine differentiableAt_complex_iff_differentiableAt_real.2
      ⟨hfs.differentiable (by simp) z, ?_⟩
    rw [HolomorphicCurve.dbar, smul_eq_mul] at h2
    rw [smul_eq_mul]
    linear_combination -I * h2 + fderiv ℝ f z I * Complex.I_mul_I
  have hfn : ∀ z, ‖f z‖ = ‖s' z‖ / ‖s z‖ := fun z => by
    rw [hfe, norm_mul, norm_coeComplex, mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 (hs.ne_zero z))]
  have hexp : ∀ (n : ℤ) (z : ℂ), ‖(Complex.exp (π * n * z) : ℍ[ℝ])‖ = Real.exp (π * n * z.re) :=
    fun n z => by
      rw [norm_coeComplex, Complex.norm_exp]
      congr 1
      simp
  have hfb : Bornology.IsBounded (range f) := by
    have hl : Tendsto (fun z => ‖f z‖) (comap Complex.re atBot) (𝓝 1) := by
      simp only [hfn]
      rw [← div_self (norm_ne_zero_iff.2 hv)]
      exact hs'.tendsto_left.norm.div hs.tendsto_left.norm (norm_ne_zero_iff.2 hv)
    have hr : Tendsto (fun z => ‖f z‖ * Real.exp (π * (d' - d) * z.re)) (comap Complex.re atTop)
        (𝓝 (‖w'‖ / ‖w‖)) := by
      refine (hs'.tendsto_right.norm.div hs.tendsto_right.norm (norm_ne_zero_iff.2 hw)).congr
        fun z => ?_
      rw [Pi.div_apply, norm_mul, norm_mul, hexp, hexp, hfn, mul_div_mul_comm, ← Real.exp_sub]
      congr 2
      ring
    obtain ⟨r₀, hr₀⟩ := eventually_atBot.1 (eventually_comap.1
      (hl.eventually_le_const (lt_add_one 1)))
    obtain ⟨r₁, hr₁⟩ := eventually_atTop.1 (eventually_comap.1
      (hr.eventually_le_const (lt_add_one _)))
    obtain ⟨K, hK⟩ := exists_forall_le_of_periodic hfs.continuous.norm
      (fun z => by simp only [f, hs.add, hs'.add]) (r := max (-r₀) (max r₁ 0))
      (M := max (1 + 1) (‖w'‖ / ‖w‖ + 1)) fun z hz => by
        rcases le_abs'.1 hz with h1 | h1
        · exact (hr₀ _ (h1.trans (neg_le.1 (le_max_left _ _))) z rfl).trans (le_max_left _ _)
        · have h2 := (le_max_right _ _).trans h1
          refine le_trans (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp ?_))
            ((hr₁ _ ((le_max_left _ _).trans h2) z rfl).trans (le_max_right _ _))
          exact mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 (Int.cast_le.2 hd)))
            ((le_max_right _ _).trans h2)
    exact isBounded_iff_forall_norm_le.2 ⟨K, forall_mem_range.2 hK⟩
  have hfc : ∀ z, s' z = s z * (f 0 : ℂ) := fun z => by
    rw [hfe, hfd.apply_eq_apply_of_bounded hfb z 0]
  have hf0 : (f 0 : ℍ[ℝ]) = 1 := by
    have : (comap Complex.re atBot).NeBot := Filter.atBot_neBot.comap_of_surj Complex.re_surjective
    have h1 := tendsto_nhds_unique hs'.tendsto_left ((hs.tendsto_left.mul_const _).congr
      fun z => (hfc z).symm)
    exact (mul_eq_left₀ hv).1 h1.symm
  have hss : s = s' := funext fun z => by rw [hfc, hf0, mul_one]
  refine ⟨hd.antisymm (not_lt.1 fun hd => hw ?_), hss⟩
  have : (comap Complex.re atTop).NeBot := Filter.atTop_neBot.comap_of_surj Complex.re_surjective
  have h1 : Tendsto (fun z : ℂ => (Complex.exp (π * (d - d' : ℤ) * z) : ℍ[ℝ]))
      (comap Complex.re atTop) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [hexp]
    have h2 : π * ((d - d' : ℤ) : ℝ) < 0 :=
      mul_neg_of_pos_of_neg Real.pi_pos (Int.cast_lt_zero.2 (sub_neg.2 hd))
    exact (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg h2)).comp tendsto_comap
  have h2 := hs'.tendsto_right.mul h1
  rw [mul_zero] at h2
  refine tendsto_nhds_unique hs.tendsto_right (h2.congr fun z => ?_)
  rw [hss, mul_assoc, ← Quaternion.coeComplex_mul, ← Complex.exp_add]
  congr 3
  push_cast
  ring

end FurtherProofs.PropertyP
