/-
The energy of a multivalued curve with a moving edge in the chart of a birth.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.BirthForm
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.BranchSums
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Planar.StripEnergy
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The energy in the chart of a birth

Let the branches of a multivalued map on the strip be quasiconformal in a chart, with the right edge
on the line of height one and the left edge on the graph of a multiple of a function with compact
support, where the multiple depends on the height and varies on a compact interval only.  If the
energy in a collar is bounded, so is the energy in the box inside it.

## Main results

* `BorderedFloer.Isotopy.exists_branch_energy`.
-/

open scoped Topology Manifold ContDiff ENNReal
open Set Filter MeasureTheory FloerAnalysis.CPT

noncomputable section

namespace BorderedFloer.Isotopy

/-- The estimate of `StripEnergy` in the complex coordinate. -/
private theorem exists_lintegral_planeStrip_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {K A B : ℝ}
    {e w P Q : ℂ → ℝ} {Z : Set ℂ}, 0 < K → 0 ≤ A → 0 ≤ B → Z.Finite →
    (∀ z ∈ Z, z.re ∈ Ioo (0 : ℝ) 1) → ContinuousOn P (planeStrip \ Z) →
    ContinuousOn Q (planeStrip \ Z) → ContinuousOn e (planeStrip \ Z) →
    (∀ z ∉ Z, z.re ∈ Ioo (0 : ℝ) 1 → DifferentiableAt ℝ P z ∧ DifferentiableAt ℝ Q z ∧
      e z = fderiv ℝ Q z 1 - fderiv ℝ P z Complex.I) →
    Measurable w → (∀ z, 0 ≤ w z) →
    ∫⁻ z in planeStrip, ENNReal.ofReal (w z) ≤ ENNReal.ofReal A →
    (∀ z ∈ planeStrip \ Z, 0 ≤ e z + w z) →
    (∀ z ∈ planeStrip \ Z, P z ^ 2 ≤ K * (e z + w z) ∧ Q z ^ 2 ≤ K * (e z + w z)) →
    (∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → (∀ t, ψ t ∈ Icc (0 : ℝ) 1) →
      (∫ t : ℝ, ψ t * Q (1 + t * Complex.I)) - ∫ t : ℝ, ψ t * Q (t * Complex.I) ≤
        B * (1 + ∫ t, |deriv ψ t|)) →
    ∫⁻ z in planeStrip, ENNReal.ofReal (e z + w z) ≤ ENNReal.ofReal (2 * A + C * B + 1) := by
  obtain ⟨C, hC0, hC⟩ := StripEnergy.exists_lintegral_le
  refine ⟨C, hC0, fun {K A B e w P Q Z} hK hA hB hZ hZi hP hQ he hd hw hw0 hwA hpos hb hedge => ?_⟩
  set ι : ℝ × ℝ →L[ℝ] ℂ := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)
  have hι : ∀ p : ℝ × ℝ, ι p = p.1 + p.2 * Complex.I := fun p =>
    Complex.equivRealProdCLM_symm_apply p
  have hιre : ∀ p, (ι p).re = p.1 := fun p => by simp [hι]
  have hιi : Function.Injective ι := Complex.equivRealProdCLM.symm.injective
  have hιs : ∀ p, ι p ∈ planeStrip \ Z ↔ p ∈ StripEnergy.strip \ (ι ⁻¹' Z) := fun p => by
    simp [planeStrip, hιre, StripEnergy.strip]
  have hint : ∀ F : ℂ → ℝ≥0∞, ∫⁻ z in planeStrip, F z = ∫⁻ p in StripEnergy.strip, F (ι p) := by
    intro F
    have h := Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding F planeStrip
    rw [← h]
    congr 2
    ext p
    show (ι p).re ∈ Icc (0 : ℝ) 1 ↔ _
    simp [hιre, StripEnergy.strip]
  have hc : ∀ {F : ℂ → ℝ}, ContinuousOn F (planeStrip \ Z) →
      ContinuousOn (fun p => F (ι p)) (StripEnergy.strip \ (ι ⁻¹' Z)) := fun hF =>
    hF.comp ι.continuous.continuousOn fun p hp => (hιs p).2 hp
  have h10 : ι (1, 0) = 1 := by simp [hι]
  have h01 : ι (0, 1) = Complex.I := by simp [hι]
  rw [hint]
  refine hC hK hA hB (hZ.preimage hιi.injOn) (fun p hp => hιre p ▸ hZi _ hp) (hc hP) (hc hQ) (hc he)
    (fun p hp hpi => ?_) (hw.comp ι.continuous.measurable) (fun p => hw0 _)
    ((hint _).symm.trans_le hwA)
    (fun p hp => hpos _ ((hιs p).2 hp)) (fun p hp => hb _ ((hιs p).2 hp)) fun ψ hψ hψc hψ1 => ?_
  · obtain ⟨h1, h2, h3⟩ := hd (ι p) hp (by rwa [hιre])
    have h1' := h1.hasFDerivAt.comp p ι.hasFDerivAt
    have h2' := h2.hasFDerivAt.comp p ι.hasFDerivAt
    refine ⟨h1'.differentiableAt, h2'.differentiableAt, ?_⟩
    rw [show (fun p => Q (ι p)) = Q ∘ ι from rfl, show (fun p => P (ι p)) = P ∘ ι from rfl,
      h1'.fderiv, h2'.fderiv]
    simpa [h10, h01] using h3
  · have := hedge ψ hψ hψc hψ1
    simpa [hι] using this

/-- Points of the closed strip are limits of inner points. -/
private theorem mem_closure_inner {O : Set ℂ} {z : ℂ} (hz : z ∈ planeStrip)
    (hO : O ∈ 𝓝[planeStrip] z) : z ∈ closure (O ∩ {z | z.re ∈ Ioo (0 : ℝ) 1}) := by
  have h1 : z ∈ closure (Complex.re ⁻¹' Ioo (0 : ℝ) 1) := by
    rw [Complex.closure_preimage_re, closure_Ioo zero_ne_one]
    exact hz
  refine mem_closure_iff_frequently.2 ((mem_closure_iff_frequently.1 h1).and_eventually
    (eventually_nhdsWithin_iff.1 hO) |>.mono fun w hw => ?_)
  exact ⟨hw.2 (Ioo_subset_Icc_self hw.1), hw.1⟩

/-- Integration by parts against a bounded function. -/
private theorem abs_integral_mul_deriv_le {ψ Γ Γ' : ℝ → ℝ} {b : ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (hΓ : ∀ t, HasDerivAt Γ (Γ' t) t) (hΓ' : Continuous Γ')
    (hb : ∀ t, |Γ t| ≤ b) : |∫ t, ψ t * Γ' t| ≤ b * ∫ t, |deriv ψ t| := by
  have hΓc : Continuous Γ := continuous_iff_continuousAt.2 fun t => (hΓ t).continuousAt
  have hψ' := hψ.continuous_deriv le_rfl
  have hc : ∀ {F G : ℝ → ℝ}, Continuous F → HasCompactSupport F → Continuous G →
      Integrable (F * G) := fun hF hFc hG =>
    (hF.mul hG).integrable_of_hasCompactSupport hFc.mul_right
  rw [integral_mul_deriv_eq_deriv_mul_of_integrable (u := ψ) (v := Γ)
    (fun t _ => (hψ.differentiable one_ne_zero t).hasDerivAt) (fun t _ => hΓ t)
    (hc hψ.continuous hψc hΓ') (hc hψ' hψc.deriv hΓc) (hc hψ.continuous hψc hΓc), abs_neg,
    ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono ?_ ?_ fun t => ?_)
  · exact (hc hψ' hψc.deriv hΓc).abs
  · exact ((hψ'.integrable_of_hasCompactSupport hψc.deriv).abs).const_mul b
  · show |deriv ψ t * Γ t| ≤ b * |deriv ψ t|
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hb t) (abs_nonneg _)

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  {φ : OpenPartialHomeomorph S ℂ} {d : ℕ}

/-- **The energy in the chart of a birth.** -/
theorem exists_branch_energy (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S)
    (hφt : φ.target = univ) {m : ℝ} {p g : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ x, m ≤ |x| → p x = 0) (hpm : ∀ x, |p x| ≤ m) (hg : ContDiff ℝ ∞ g)
    (hg01 : ∀ t, |g t| ≤ 1) (hgc : HasCompactSupport (deriv g)) :
    ∃ (θ : ℂ → ℝ) (R : ℝ), m ≤ R ∧ Continuous θ ∧ (∀ y, θ y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y ∈ box m, θ y = 0) ∧ (∀ y ∉ box R, θ y = 0) ∧
      ∀ (d : ℕ) (c A : ℝ), 0 < c → 0 ≤ A → ∃ C : ℝ, ∀ (Z : Set ℂ) (f : ℂ → Fin d → ℂ → S),
        Z.Finite → (∀ z ∈ Z, z.re ∈ Ioo (0 : ℝ) 1) → IsBranching φ (planeStrip \ Z) f →
        (∀ z ∉ Z, z.re ∈ Ioo (0 : ℝ) 1 → ∀ j, f z j z ∈ φ.source → φ (f z j z) ∈ box R →
          c * gradNorm (fderiv ℝ (φ ∘ f z j) z) ≤ planeDet (fderiv ℝ (φ ∘ f z j) z)) →
        (∀ z : ℂ, z.re = 1 → ∀ j, f z j z ∈ φ.source → (φ (f z j z)).im = 1) →
        (∀ z : ℂ, z.re = 0 → ∀ j, f z j z ∈ φ.source →
          (φ (f z j z)).im = g z.im * p (φ (f z j z)).re) →
        ∫⁻ z in planeStrip, ENNReal.ofReal
          (branchSum φ (fun q => θ q.2.1 * gradNorm q.2.2) f z) ≤ ENNReal.ofReal A →
        ∃ G : ℂ → ℝ, Measurable G ∧ ∫⁻ z in planeStrip, ENNReal.ofReal (G z) ≤ ENNReal.ofReal C ∧
          ∀ z ∉ Z, z.re ∈ Ioo (0 : ℝ) 1 → ∀ j, f z j z ∈ φ.source → φ (f z j z) ∈ box m →
            gradNorm (fderiv ℝ (φ ∘ f z j) z) ≤ G z := by
  obtain ⟨A, Φ₀, Φ₁, θ, R, a, hmR, hA, hAa, hA0, hA1, hΦ₀, hΦ₁, hΦ0, hleft, hθc, hθ1, hθm, hθR,
    hform⟩ := exists_birthForm hp hp0 hpm hg hg01
  obtain ⟨C₀, hC₀, hstrip⟩ := exists_lintegral_planeStrip_le
  have hKR : IsCompact (box R) := isCompact_box R
  have hKt : box R ⊆ φ.target := hφt ▸ subset_univ _
  have hRo : ∀ y ∉ box R, ∀ᶠ y' in 𝓝 y, y' ∉ box R := fun y hy =>
    hKR.isClosed.isOpen_compl.mem_nhds hy
  have hev : ∀ v : ℂ, Continuous fun q : ℂ × ℂ × (ℂ →L[ℝ] ℂ) => q.2.2 v := fun v =>
    (ContinuousLinearMap.apply ℝ ℂ v).continuous.comp (continuous_snd.comp continuous_snd)
  have hpr : Continuous fun q : ℂ × ℂ × (ℂ →L[ℝ] ℂ) => (q.1, q.2.1) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  -- bounded primitives
  have hbd : ∀ {Φ : ℂ → ℝ}, ContDiff ℝ 1 Φ → (∀ y ∉ box R, Φ y = 0) →
      ∃ b, 0 ≤ b ∧ ∀ y, |Φ y| ≤ b := fun {Φ} hΦ h0 => by
    obtain ⟨b, hb⟩ := hKR.bddAbove_image hΦ.continuous.abs.continuousOn
    refine ⟨|b|, abs_nonneg b, fun y => ?_⟩
    by_cases hy : y ∈ box R
    · exact (hb (mem_image_of_mem _ hy)).trans (le_abs_self b)
    · rw [h0 y hy, abs_zero]
      exact abs_nonneg b
  obtain ⟨b₀, hb₀, hb₀'⟩ := hbd hΦ₀ fun y hy => (hΦ0 y hy).1
  obtain ⟨b₁, hb₁, hb₁'⟩ := hbd hΦ₁ fun y hy => (hΦ0 y hy).2
  -- the energy of the motion
  have hg' : Continuous (deriv g) := hg.continuous_deriv (by simp)
  set D : ℂ → ℝ := fun z => deriv g z.im ^ 2
  have hDc : Continuous D := (hg'.comp Complex.continuous_im).pow 2
  obtain ⟨E₀, hE₀, hE₀'⟩ : ∃ E₀, 0 ≤ E₀ ∧
      ∫⁻ z in planeStrip, ENNReal.ofReal (D z) ≤ ENNReal.ofReal E₀ := by
    have hc : IsCompact (Icc (0 : ℝ) 1 ×ℂ tsupport (deriv g)) := isCompact_Icc.reProdIm hgc
    have h1 : ∫⁻ z in planeStrip, ENNReal.ofReal (D z) ≤
        ∫⁻ z in Icc (0 : ℝ) 1 ×ℂ tsupport (deriv g), ENNReal.ofReal (D z) := by
      rw [← lintegral_indicator isClosed_planeStrip.measurableSet,
        ← lintegral_indicator hc.isClosed.measurableSet]
      refine lintegral_mono fun z => ?_
      by_cases hz : z ∈ planeStrip
      · rw [indicator_of_mem hz]
        by_cases hz' : z.im ∈ tsupport (deriv g)
        · rw [indicator_of_mem (show z ∈ Icc (0 : ℝ) 1 ×ℂ tsupport (deriv g) from ⟨hz, hz'⟩)]
        · simp [D, image_eq_zero_of_notMem_tsupport hz']
      · rw [indicator_of_notMem hz]
        exact zero_le
    have h2 : ∫⁻ z in Icc (0 : ℝ) 1 ×ℂ tsupport (deriv g), ENNReal.ofReal (D z) < ⊤ :=
      setLIntegral_lt_top_of_isCompact hc.measure_lt_top.ne hc
        (f := fun z => (D z).toNNReal) (continuous_real_toNNReal.comp hDc)
    refine ⟨_, ENNReal.toReal_nonneg, h1.trans (le_of_eq (ENNReal.ofReal_toReal h2.ne).symm)⟩
  refine ⟨θ, R, hmR, hθc, hθ1, hθm, hθR, fun d c E hc hE => ?_⟩
  obtain ⟨c', hc', K, hK, hpt⟩ := hform c hc
  set B : ℝ := d * (b₀ + b₁) * (1 + ∫ t, |deriv g t|)
  have hB : 0 ≤ B := by
    have : 0 ≤ ∫ t, |deriv g t| := integral_nonneg fun t => abs_nonneg _
    positivity
  refine ⟨c'⁻¹ * (2 * (K * (E + d * E₀)) + C₀ * B + 1),
    fun Z f hZ hZi hbr htame hright hleft' hθE => ?_⟩
  set O := planeStrip \ Z
  have hOm : MeasurableSet O := isClosed_planeStrip.measurableSet.diff hZ.measurableSet
  have hedge : ∀ z ∈ planeStrip, z.re ∉ Ioo (0 : ℝ) 1 → z ∈ O := fun z hz hi =>
    ⟨hz, fun hz' => hi (hZi z hz')⟩
  set ΘP : ℂ × ℂ × (ℂ →L[ℝ] ℂ) → ℝ := fun q => A (q.1, q.2.1) * (q.2.2 1).re
  set ΘQ : ℂ × ℂ × (ℂ →L[ℝ] ℂ) → ℝ := fun q => A (q.1, q.2.1) * (q.2.2 Complex.I).re
  set Θθ : ℂ × ℂ × (ℂ →L[ℝ] ℂ) → ℝ := fun q => θ q.2.1 * gradNorm q.2.2
  have hcP := hbr.continuousOn_branchSum hφ hKR hKt (Θ := ΘP)
    ((hA.continuous.comp hpr).mul (Complex.continuous_re.comp (hev 1)))
    fun z y hy L => by simp only [ΘP, hA0 z y hy, zero_mul]
  have hcQ := hbr.continuousOn_branchSum hφ hKR hKt (Θ := ΘQ)
    ((hA.continuous.comp hpr).mul (Complex.continuous_re.comp (hev _)))
    fun z y hy L => by simp only [ΘQ, hA0 z y hy, zero_mul]
  have hcθ := hbr.continuousOn_branchSum hφ hKR hKt (Θ := Θθ)
    ((hθc.comp (continuous_fst.comp continuous_snd)).mul
      ((Complex.continuous_normSq.comp (hev 1)).add (Complex.continuous_normSq.comp (hev _))))
    fun z y hy L => by simp only [Θθ, hθR y hy, zero_mul]
  have hce := hbr.continuousOn_branchSum hφ hKR hKt (Θ := formCurl A) (by
      have h1 : Continuous fun q : ℂ × ℂ × (ℂ →L[ℝ] ℂ) => fderiv ℝ A (q.1, q.2.1) :=
        (hA.continuous_fderiv (by simp)).comp hpr
      exact ((h1.clm_apply (continuous_const.prodMk (hev 1))).mul
        (Complex.continuous_re.comp (hev _))).sub
        ((h1.clm_apply (continuous_const.prodMk (hev _))).mul (Complex.continuous_re.comp (hev 1))))
    fun z y hy L => by
      have h1 : fderiv ℝ A (z, y) = 0 := by
        have : A =ᶠ[𝓝 (z, y)] fun _ => 0 :=
          (continuous_snd.continuousAt.eventually (hRo y hy)).mono fun q hq => hA0 q.1 q.2 hq
        rw [this.fderiv_eq, fderiv_fun_const]
        rfl
      simp [formCurl, h1]
  set e := branchSum φ (formCurl A) f
  set P := branchSum φ ΘP f
  set Q := branchSum φ ΘQ f
  set W : ℂ → ℝ := fun z => K * (branchSum φ Θθ f z + d * D z)
  have hWc : ContinuousOn W O := (hcθ.add (hDc.continuousOn.const_mul _)).const_mul _
  have hθ0 : ∀ z, 0 ≤ branchSum φ Θθ f z := fun z => Finset.sum_nonneg fun j _ => by
    rw [chartTerm]
    split_ifs
    exacts [mul_nonneg (hθ1 _).1 (gradNorm_nonneg _), le_rfl]
  have hW0 : ∀ z, 0 ≤ W z := fun z =>
    mul_nonneg hK (add_nonneg (hθ0 z) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
  -- inside, branch by branch
  have hbranch : ∀ z ∈ O, z.re ∈ Ioo (0 : ℝ) 1 → ∀ j,
      let t := chartTerm φ (formCurl A) (f z j) z + K * (chartTerm φ Θθ (f z j) z + D z)
      0 ≤ t ∧ chartTerm φ ΘP (f z j) z ^ 2 ≤ a ^ 2 / c' * t ∧
        chartTerm φ ΘQ (f z j) z ^ 2 ≤ a ^ 2 / c' * t ∧ (f z j z ∈ φ.source → φ (f z j z) ∈ box m →
          c' * gradNorm (fderiv ℝ (φ ∘ f z j) z) ≤ t) := by
    intro z hz hzi j t
    by_cases hs : f z j z ∈ φ.source
    · have ht : ∀ Θ, chartTerm φ Θ (f z j) z = Θ (z, φ (f z j z), fderiv ℝ (φ ∘ f z j) z) :=
        fun Θ => by rw [chartTerm, if_pos hs, fderivWithin_of_mem_nhds (planeStrip_mem_nhds hzi)]
      simp only [t, ht]
      set y := φ (f z j z)
      set L := fderiv ℝ (φ ∘ f z j) z
      obtain ⟨h1, h2⟩ := hpt z y L (htame z hz.2 hzi j hs)
      have h3 : ∀ v : ℂ, Complex.normSq (L v) ≤ gradNorm L →
          (A (z, y) * (L v).re) ^ 2 ≤
            a ^ 2 / c' * (formCurl A (z, y, L) + K * (θ y * gradNorm L + D z)) := fun v hv => by
        by_cases h0 : A (z, y) = 0
        · rw [h0, zero_mul, zero_pow two_ne_zero]
          exact mul_nonneg (by positivity) h2
        · have h4 := h1 (.inl h0)
          have h5 : A (z, y) ^ 2 ≤ a ^ 2 := sq_le_sq' (abs_le.1 (hAa _)).1 (abs_le.1 (hAa _)).2
          have h6 : (L v).re ^ 2 ≤ gradNorm L := by
            refine le_trans ?_ hv
            rw [Complex.normSq_apply]
            nlinarith [sq_nonneg (L v).im]
          rw [mul_pow, div_mul_eq_mul_div, le_div_iff₀ hc', mul_assoc]
          refine mul_le_mul h5 ?_ (mul_nonneg (sq_nonneg _) hc'.le) (sq_nonneg _)
          refine le_trans ?_ h4
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left h6 hc'.le
      exact ⟨h2, h3 1 (le_add_of_nonneg_right (Complex.normSq_nonneg _)),
        h3 _ (le_add_of_nonneg_left (Complex.normSq_nonneg _)), fun _ hm => h1 (.inr hm)⟩
    · have ht : ∀ Θ, chartTerm φ Θ (f z j) z = 0 := fun Θ => if_neg hs
      have h0 : 0 ≤ t := by
        simp only [t, ht]
        exact add_nonneg le_rfl (mul_nonneg hK (add_nonneg le_rfl (sq_nonneg _)))
      refine ⟨h0, ?_, ?_, fun h => (hs h).elim⟩ <;> rw [ht, zero_pow two_ne_zero] <;> positivity
  have hsum : ∀ z, e z + W z = ∑ j,
      (chartTerm φ (formCurl A) (f z j) z + K * (chartTerm φ Θθ (f z j) z + D z)) := fun z => by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, e, W, branchSum]
    simp
  set K' : ℝ := d * (a ^ 2 / c') + 1
  have hin : ∀ z ∈ O ∩ {z | z.re ∈ Ioo (0 : ℝ) 1}, 0 ≤ e z + W z ∧ P z ^ 2 ≤ K' * (e z + W z) ∧
      Q z ^ 2 ≤ K' * (e z + W z) := fun z hz => by
    have h0 := hbranch z hz.1 hz.2
    have h1 : 0 ≤ e z + W z := hsum z ▸ Finset.sum_nonneg fun j _ => (h0 j).1
    have h2 : ∀ F : Fin d → ℝ, (∀ j, F j ^ 2 ≤ a ^ 2 / c' * (chartTerm φ (formCurl A) (f z j) z +
        K * (chartTerm φ Θθ (f z j) z + D z))) → (∑ j, F j) ^ 2 ≤ K' * (e z + W z) := fun F hF => by
      refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)).trans ?_
      rw [Finset.card_univ, Fintype.card_fin]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hF j)
        (Nat.cast_nonneg d)).trans ?_
      rw [← Finset.mul_sum, ← hsum, ← mul_assoc, add_mul, one_mul]
      exact le_add_of_nonneg_right h1
    exact ⟨h1, h2 _ fun j => (h0 j).2.1, h2 _ fun j => (h0 j).2.2.1⟩
  have hall : ∀ z ∈ O, 0 ≤ e z + W z ∧ P z ^ 2 ≤ K' * (e z + W z) ∧
      Q z ^ 2 ≤ K' * (e z + W z) := fun z hz => by
    have hcl := mem_closure_inner (hbr.subset hz) (hbr.mem_nhdsWithin z hz)
    have hr : ∀ {F : ℂ → ℝ}, ContinuousOn F O →
        ContinuousWithinAt F (O ∩ {z | z.re ∈ Ioo (0 : ℝ) 1}) z := fun hF =>
      (hF z hz).mono inter_subset_left
    have hs := hr (hce.add hWc)
    exact ⟨ContinuousWithinAt.closure_le hcl continuousWithinAt_const hs fun w hw => (hin w hw).1,
      ContinuousWithinAt.closure_le hcl ((hr hcP).pow 2) (hs.const_mul K') fun w hw =>
        (hin w hw).2.1,
      ContinuousWithinAt.closure_le hcl ((hr hcQ).pow 2) (hs.const_mul K') fun w hw =>
        (hin w hw).2.2⟩
  -- the measurable energy of the collar and of the motion
  set w : ℂ → ℝ := O.indicator W
  have hwO : ∀ z ∈ O, w z = W z := fun z hz => indicator_of_mem hz _
  have hind : ∀ {F : ℂ → ℝ}, ContinuousOn F O → Measurable (O.indicator F) := fun {F} hF => by
    classical
    rw [← piecewise_eq_indicator]
    exact hF.measurable_piecewise continuousOn_const hOm
  have hwE : ∫⁻ z in planeStrip, ENNReal.ofReal (w z) ≤ ENNReal.ofReal (K * (E + d * E₀)) := by
    have h1 : ∀ z, ENNReal.ofReal (w z) ≤ ENNReal.ofReal K *
        (ENNReal.ofReal (branchSum φ Θθ f z) + d * ENNReal.ofReal (D z)) := fun z => by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d),
        ← ENNReal.ofReal_add (hθ0 z) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)),
        ← ENNReal.ofReal_mul hK]
      exact ENNReal.ofReal_le_ofReal (indicator_le_self' (fun _ _ => hW0 _) z)
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _
      ((hDc.measurable.ennreal_ofReal).const_mul _), lintegral_const_mul' _ _ (by simp),
      ENNReal.ofReal_mul hK, ENNReal.ofReal_add hE (by positivity),
      ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
    gcongr
  have hmain := hstrip (K := K') (A := K * (E + d * E₀)) (B := B) (e := e) (w := w) (P := P)
    (Q := Q) (Z := Z) (by positivity) (by positivity) hB hZ hZi hcP hcQ hce (fun z hz hzi =>
      have h := hbr.curl_branchSum hφ hKR hKt (hA.of_le (by simp)) hA0
        ⟨Ioo_subset_Icc_self hzi, hz⟩ hzi
      ⟨h.1, h.2.1, h.2.2.symm⟩) (hind hWc)
    (fun z => indicator_nonneg (fun _ _ => hW0 _) z) hwE (fun z hz => hwO z hz ▸ (hall z hz).1)
    (fun z hz => hwO z hz ▸ (hall z hz).2) fun ψ hψ hψc hψ1 => ?_
  · -- the energy in the box
    refine ⟨O.indicator fun z => c'⁻¹ * (e z + W z), hind ((hce.add hWc).const_mul _), ?_,
      fun z hz hzi j hs hm => ?_⟩
    · have h1 : ∀ z ∈ planeStrip, ENNReal.ofReal (O.indicator (fun z => c'⁻¹ * (e z + W z)) z) ≤
          ENNReal.ofReal c'⁻¹ * ENNReal.ofReal (e z + w z) := fun z hz => by
        by_cases hzO : z ∈ O
        · rw [indicator_of_mem hzO, hwO z hzO, ENNReal.ofReal_mul (inv_nonneg.2 hc'.le)]
        · rw [indicator_of_notMem hzO, ENNReal.ofReal_zero]
          exact zero_le
      refine (setLIntegral_mono' isClosed_planeStrip.measurableSet h1).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (inv_nonneg.2 hc'.le)]
      gcongr
    · have hzO : z ∈ O := ⟨Ioo_subset_Icc_self hzi, hz⟩
      have h0 := hbranch z hzO hzi
      rw [indicator_of_mem hzO, le_inv_mul_iff₀ hc', hsum]
      exact ((h0 j).2.2.2 hs hm).trans
        (Finset.single_le_sum (f := fun j => chartTerm φ (formCurl A) (f z j) z +
          K * (chartTerm φ Θθ (f z j) z + D z)) (fun i _ => (h0 i).1) (Finset.mem_univ j))
  · -- the edges
    have hO0 : ∀ t : ℝ, (t * Complex.I : ℂ) ∈ O := fun t => hedge _ (by simp [planeStrip]) (by simp)
    have hO1 : ∀ t : ℝ, (1 + t * Complex.I : ℂ) ∈ O := fun t =>
      hedge _ (by simp [planeStrip]) (by simp)
    have hQ1 : ∀ t : ℝ, Q (1 + t * Complex.I) = 0 := fun t => Finset.sum_eq_zero fun j _ => by
      rw [chartTerm]
      split_ifs with hs
      · show A (_, _) * _ = 0
        rw [hA1 _ _ (hright _ (by simp) j hs), zero_mul]
      · rfl
    set Γ : (ℂ → ℝ) → ℝ → ℝ := fun Φ t => branchSum φ (fun q => Φ q.2.1) f (t * Complex.I)
    set Γ' : (ℂ → ℝ) → ℝ → ℝ := fun Φ t =>
      branchSum φ (fun q => fderiv ℝ Φ q.2.1 (q.2.2 Complex.I)) f (t * Complex.I)
    have hΓ : ∀ {Φ : ℂ → ℝ} {b : ℝ}, ContDiff ℝ 1 Φ → (∀ y ∉ box R, Φ y = 0) → 0 ≤ b →
        (∀ y, |Φ y| ≤ b) → (∀ t, HasDerivAt (Γ Φ) (Γ' Φ t) t) ∧ Continuous (Γ' Φ) ∧
          ∀ t, |Γ Φ t| ≤ d * b := fun {Φ b} hΦ h0 hb hbΦ => by
      refine ⟨fun t => hbr.hasDerivAt_branchSum hφ hKR hKt hΦ h0 (hO0 t), ?_, fun t => ?_⟩
      · refine (hbr.continuousOn_branchSum hφ hKR hKt ?_ fun z y hy L => ?_).comp_continuous
          (by fun_prop) hO0
        · exact ((hΦ.continuous_fderiv one_ne_zero).comp
            (continuous_fst.comp continuous_snd)).clm_apply (hev _)
        · have : Φ =ᶠ[𝓝 y] fun _ => 0 := (hRo y hy).mono h0
          show fderiv ℝ Φ y _ = 0
          rw [this.fderiv_eq, fderiv_fun_const]
          rfl
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ b
          fun j _ => ?_).trans (le_of_eq (by simp)))
        rw [chartTerm]
        split_ifs
        exacts [hbΦ _, by rwa [abs_zero]]
    obtain ⟨hd₀, hc₀, hl₀⟩ := hΓ hΦ₀ (fun y hy => (hΦ0 y hy).1) hb₀ hb₀'
    obtain ⟨hd₁, hc₁, hl₁⟩ := hΓ hΦ₁ (fun y hy => (hΦ0 y hy).2) hb₁ hb₁'
    have hQ0 : ∀ t : ℝ, Q (t * Complex.I) = Γ' Φ₀ t + g t * Γ' Φ₁ t := fun t => by
      simp only [Q, Γ', branchSum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [chartTerm]
      split_ifs with hs
      · exact hleft t _ _ (by simpa using hleft' _ (by simp) j hs)
      · simp
    have hgψ : ContDiff ℝ 1 fun t => ψ t * g t := hψ.mul (hg.of_le (by simp))
    have hgψc : HasCompactSupport fun t => ψ t * g t := hψc.mul_right
    have h0 := abs_integral_mul_deriv_le hψ hψc hd₀ hc₀ hl₀
    have h1 := abs_integral_mul_deriv_le hgψ hgψc hd₁ hc₁ hl₁
    have hψ' : Integrable (deriv ψ) :=
      (hψ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hψc.deriv
    have hgi : Integrable (deriv g) := hg'.integrable_of_hasCompactSupport hgc
    have h2 : ∫ t, |deriv (fun t => ψ t * g t) t| ≤ (∫ t, |deriv ψ t|) + ∫ t, |deriv g t| := by
      rw [← integral_add hψ'.abs hgi.abs]
      refine integral_mono ((hgψ.continuous_deriv le_rfl).integrable_of_hasCompactSupport
        hgψc.deriv).abs (hψ'.abs.add hgi.abs) fun t => ?_
      rw [deriv_fun_mul (hψ.differentiable one_ne_zero t) (hg.differentiable (by simp) t)]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hg01 t)
      · rw [abs_mul, abs_of_nonneg (hψ1 t).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hψ1 t).2
    have h3 : ∫ t : ℝ, ψ t * Q (t * Complex.I) =
        (∫ t, ψ t * Γ' Φ₀ t) + ∫ t, ψ t * g t * Γ' Φ₁ t := by
      have hi₀ : Integrable fun t => ψ t * Γ' Φ₀ t :=
        (hψ.continuous.mul hc₀).integrable_of_hasCompactSupport hψc.mul_right
      have hi₁ : Integrable fun t => ψ t * g t * Γ' Φ₁ t :=
        (hgψ.continuous.mul hc₁).integrable_of_hasCompactSupport hgψc.mul_right
      rw [← integral_add hi₀ hi₁]
      refine integral_congr_ae (.of_forall fun t => ?_)
      show ψ t * Q (t * Complex.I) = ψ t * Γ' Φ₀ t + ψ t * g t * Γ' Φ₁ t
      rw [hQ0]
      ring
    simp only [hQ1, mul_zero, integral_zero, zero_sub, h3]
    have hp₀ : 0 ≤ ∫ t, |deriv ψ t| := integral_nonneg fun t => abs_nonneg _
    have hp₁ : 0 ≤ ∫ t, |deriv g t| := integral_nonneg fun t => abs_nonneg _
    have h4 := h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg (Nat.cast_nonneg d) hb₁))
    have h5 := neg_abs_le (∫ t, ψ t * Γ' Φ₀ t)
    have h6 := neg_abs_le (∫ t, ψ t * g t * Γ' Φ₁ t)
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have h7 : d * b₀ * ∫ t, |deriv ψ t| ≤
        d * b₀ * ((1 + ∫ t, |deriv g t|) * (1 + ∫ t, |deriv ψ t|)) := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hd hb₀)
      nlinarith [mul_nonneg hp₀ hp₁]
    have h8 : d * b₁ * ((∫ t, |deriv ψ t|) + ∫ t, |deriv g t|) ≤
        d * b₁ * ((1 + ∫ t, |deriv g t|) * (1 + ∫ t, |deriv ψ t|)) := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hd hb₁)
      nlinarith [mul_nonneg hp₀ hp₁]
    calc -((∫ t, ψ t * Γ' Φ₀ t) + ∫ t, ψ t * g t * Γ' Φ₁ t)
        ≤ d * b₀ * ((1 + ∫ t, |deriv g t|) * (1 + ∫ t, |deriv ψ t|)) +
          d * b₁ * ((1 + ∫ t, |deriv g t|) * (1 + ∫ t, |deriv ψ t|)) := by linarith
      _ = B * (1 + ∫ t, |deriv ψ t|) := by
        simp only [B]
        ring

end BorderedFloer.Isotopy
