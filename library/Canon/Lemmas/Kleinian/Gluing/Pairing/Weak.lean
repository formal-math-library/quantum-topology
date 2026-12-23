/-
Locally Lipschitz maps of bounded dilatation are quasiconformal in the weak sense.
-/
import Canon.Lemmas.Kleinian.Gluing.Data
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Plane
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Quasiconformality of locally Lipschitz maps

A locally Lipschitz function of the plane is differentiable almost everywhere and its derivatives
are its weak derivatives, by integration by parts for Lipschitz functions.  So it is
quasiconformal in the weak sense as soon as the dilatation of its derivative is bounded almost
everywhere, which follows from two-sided bounds of the derivative and the sign of its determinant.

## Main results

* `Kleinian.Gluing.norm_wirtingerBar_le_of_bounds`: the dilatation from bounds of the derivative.
* `Kleinian.Gluing.isQuasiconformalOn_of_locallyLipschitzOn`: the criterion.
-/

open Set MeasureTheory Filter Topology Complex StableMappingClass.Moduli
open scoped ContDiff ComplexConjugate NNReal

noncomputable section

namespace Kleinian.Gluing

/-- **The dilatation.** A derivative with positive determinant which changes lengths by factors
between `m` and `M` has dilatation bounded in terms of `(M / m) ^ 2`. -/
theorem norm_wirtingerBar_le_of_bounds {g : ℂ → ℂ} {z : ℂ} {m M : ℝ} (hm : 0 < m)
    (hM : ∀ v, ‖fderiv ℝ g z v‖ ≤ M * ‖v‖) (hm' : ∀ v, m * ‖v‖ ≤ ‖fderiv ℝ g z v‖)
    (hdet : 0 < (fderiv ℝ g z 1).re * (fderiv ℝ g z I).im -
      (fderiv ℝ g z 1).im * (fderiv ℝ g z I).re) :
    ‖wirtingerBar g z‖ ≤
      √(((M / m) ^ 2 - 1) / ((M / m) ^ 2 + 1)) * ‖wirtinger g z‖ := by
  set a := fderiv ℝ g z 1
  set b := fderiv ℝ g z I
  set δ := a.re * b.im - a.im * b.re
  set p := wirtinger g z
  set q := wirtingerBar g z
  have ha : m ≤ ‖a‖ := by simpa using hm' 1
  have ha' : ‖a‖ ≤ M := by simpa using hM 1
  have hb' : ‖b‖ ≤ M := by simpa using hM I
  have hM0 : 0 ≤ M := (norm_nonneg a).trans ha'
  have hδ : m ^ 2 ≤ δ := by
    have h := hm' (((‖a‖ ^ 2 : ℝ) : ℂ) * I - ((a.re * b.re + a.im * b.im : ℝ) : ℂ))
    have e : fderiv ℝ g z (((‖a‖ ^ 2 : ℝ) : ℂ) * I - ((a.re * b.re + a.im * b.im : ℝ) : ℂ)) =
        ((‖a‖ ^ 2 : ℝ) : ℂ) * b - ((a.re * b.re + a.im * b.im : ℝ) : ℂ) * a := by
      rw [← Complex.real_smul, ← Complex.real_smul, ← Complex.real_smul,
        show ((a.re * b.re + a.im * b.im : ℝ) : ℂ) = (a.re * b.re + a.im * b.im : ℝ) • (1 : ℂ) by
          rw [Complex.real_smul, mul_one], map_sub, map_smul, map_smul]
    rw [e] at h
    have h2 := pow_le_pow_left₀ (by positivity) h 2
    simp only [mul_pow, Complex.sq_norm] at h2
    simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
      at h2
    have hn : m ^ 2 ≤ a.re * a.re + a.im * a.im := by
      have := pow_le_pow_left₀ hm.le ha 2
      rwa [Complex.sq_norm, normSq_apply] at this
    have hna : 0 < a.re * a.re + a.im * a.im := lt_of_lt_of_le (by positivity) hn
    have h3 : m ^ 2 * (a.re * a.re + a.im * a.im) ≤ δ ^ 2 := by
      refine le_of_mul_le_mul_right ?_ hna
      nlinarith [mul_nonneg (sq_nonneg m) (sq_nonneg (a.re * b.re + a.im * b.im))]
    nlinarith
  have hp : ‖p‖ ^ 2 + ‖q‖ ^ 2 = (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
    simp only [p, q, wirtinger, wirtingerBar, Complex.sq_norm, normSq_apply, a, b, sub_re, sub_im,
      add_re, add_im, div_ofNat_re, div_ofNat_im, mul_re, mul_im, I_re, I_im]
    ring
  have hq : ‖p‖ ^ 2 - ‖q‖ ^ 2 = δ := by
    simp only [p, q, wirtinger, wirtingerBar, Complex.sq_norm, normSq_apply, δ, a, b, sub_re,
      sub_im, add_re, add_im, div_ofNat_re, div_ofNat_im, mul_re, mul_im, I_re, I_im]
    ring
  set K := (M / m) ^ 2
  have hK : 1 ≤ K := one_le_pow₀ ((one_le_div hm).2 (ha.trans ha'))
  have hsum : ‖p‖ ^ 2 + ‖q‖ ^ 2 ≤ K * δ := by
    calc ‖p‖ ^ 2 + ‖q‖ ^ 2 ≤ M ^ 2 := by
          rw [hp]
          nlinarith [norm_nonneg a, norm_nonneg b]
      _ = K * m ^ 2 := by simp only [K, div_pow]; field_simp
      _ ≤ K * δ := mul_le_mul_of_nonneg_left hδ (by positivity)
  have h2 : ‖q‖ ^ 2 ≤ (K - 1) / (K + 1) * ‖p‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    rw [← hq] at hsum
    linarith
  calc ‖q‖ = √(‖q‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √((K - 1) / (K + 1) * ‖p‖ ^ 2) := Real.sqrt_le_sqrt h2
    _ = _ := by rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- A locally Lipschitz function with compact support is Lipschitz. -/
theorem exists_lipschitzWith_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    {F : ℂ → E} (hF : ∀ z, ∃ C : ℝ≥0, ∃ t ∈ 𝓝 z, LipschitzOnWith C F t)
    (hc : HasCompactSupport F) : ∃ C : ℝ≥0, LipschitzWith C F := by
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall 0
  have hloc : LocallyLipschitzOn (Metric.closedBall (0 : ℂ) (|R| + 1)) F := fun z _ => by
    obtain ⟨C, t, ht, h⟩ := hF z
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, h⟩
  obtain ⟨C, hC⟩ := hloc.exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous (continuous_iff_continuousAt.2 fun z => by
    obtain ⟨C, t, ht, h⟩ := hF z
    exact h.continuousOn.continuousAt ht)
  have hout : ∀ y : ℂ, |R| + 1 < ‖y‖ → F y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport
    fun h => by
      have := mem_closedBall_zero_iff.1 (hR h)
      linarith [le_abs_self R]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨C + ⟨B, hB0⟩, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have key : ∀ x y : ℂ, |R| + 1 < ‖y‖ → dist (F x) (F y) ≤ (C + B) * dist x y := by
    intro x y hy
    rw [hout y hy, dist_zero_right]
    by_cases hx : x ∈ tsupport F
    · have h1 : 1 ≤ dist x y := by
        have := mem_closedBall_zero_iff.1 (hR hx)
        have := norm_le_norm_add_norm_sub x y
        rw [dist_eq_norm]
        linarith [le_abs_self R]
      calc ‖F x‖ ≤ B * 1 := by simpa using hB x
        _ ≤ (C + B) * dist x y :=
          mul_le_mul (le_add_of_nonneg_left C.2) h1 zero_le_one (by positivity)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      positivity
  by_cases hy : |R| + 1 < ‖y‖
  · exact key x y hy
  by_cases hx : |R| + 1 < ‖x‖
  · rw [dist_comm, dist_comm x]
    exact key y x hx
  refine (hC.dist_le_mul x (by simpa using hx) y (by simpa using hy)).trans ?_
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB0) dist_nonneg

/-- A derivative of a Lipschitz function with compact support has integral zero. -/
theorem integral_fderiv_apply_eq_zero_of_lipschitzWith {F : ℂ → ℂ} {C : ℝ≥0}
    (hF : LipschitzWith C F) (hc : HasCompactSupport F) (v : ℂ) :
    Integrable (fun z => fderiv ℝ F z v) ∧ ∫ z, fderiv ℝ F z v = 0 := by
  have hint : Integrable fun z => fderiv ℝ F z v := by
    refine (integrableOn_iff_integrable_of_support_subset ?_).1
      (Measure.integrableOn_of_bounded hc.measure_lt_top.ne
        (measurable_fderiv_apply_const ℝ F v).aestronglyMeasurable (M := C * ‖v‖) ?_)
    · intro z hz
      by_contra h
      exact hz (by simp [fderiv_of_notMem_tsupport ℝ h])
    · refine Eventually.of_forall fun z => (ContinuousLinearMap.le_opNorm _ _).trans ?_
      exact mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hF) (norm_nonneg v)
  refine ⟨hint, ?_⟩
  have hpart : ∀ T : ℂ →L[ℝ] ℝ, T (∫ z, fderiv ℝ F z v) = 0 := fun T => by
    rw [← T.integral_comp_comm hint]
    have h := LipschitzWith.integral_lineDeriv_mul_eq (μ := volume) (LipschitzWith.const (1 : ℝ))
      (T.lipschitz.comp hF) (hc.comp_left (map_zero T)) (-v)
    simp only [lineDeriv, deriv_const', zero_mul, integral_zero, neg_neg,
      mul_one] at h
    rw [h]
    refine integral_congr_ae ?_
    filter_upwards [hF.ae_differentiableAt] with z hz
    exact ((T.hasFDerivAt.comp z hz.hasFDerivAt).hasLineDerivAt v).lineDeriv.symm
  exact Complex.ext (hpart reCLM) (hpart imCLM)

/-- **The criterion.** A locally Lipschitz function on an open set whose derivative has dilatation
at most `k` almost everywhere is quasiconformal there. -/
theorem isQuasiconformalOn_of_locallyLipschitzOn {k : ℝ} (hk : 0 ≤ k ∧ k < 1) {g : ℂ → ℂ}
    {W : Set ℂ} (hW : IsOpen W) (hlip : ∀ z ∈ W, ∃ C : ℝ≥0, ∃ t ∈ 𝓝 z, LipschitzOnWith C g t)
    (hdil : ∀ᵐ z ∂volume.restrict W, DifferentiableAt ℝ g z →
      ‖wirtingerBar g z‖ ≤ k * ‖wirtinger g z‖) :
    IsQuasiconformalOn k g W := by
  have hdiff : ∀ᵐ z ∂volume.restrict W, DifferentiableAt ℝ g z := by
    rw [ae_restrict_iff' hW.measurableSet, ae_iff]
    refine measure_null_of_locally_null _ fun z hz => ?_
    obtain ⟨hzW, -⟩ := Classical.not_imp.1 hz
    obtain ⟨C, t, ht, h⟩ := hlip z hzW
    obtain ⟨u, hut, hu, hzu⟩ := mem_nhds_iff.1 ht
    refine ⟨u ∩ {x | ¬DifferentiableAt ℝ g x}, ?_, ?_⟩
    · exact mem_nhdsWithin.2 ⟨u, hu, hzu, fun x hx => ⟨hx.1, (Classical.not_imp.1 hx.2).2⟩⟩
    · refine measure_mono_null (fun x hx => ?_)
        (ae_iff.1 ((h.mono hut).ae_differentiableWithinAt_of_mem (μ := volume)))
      exact Classical.not_imp.2 ⟨hx.1, fun hw => hx.2 (hw.differentiableAt (hu.mem_nhds hx.1))⟩
  have hmem : ∀ v : ℂ, ∀ K ⊆ W, IsCompact K →
      MemLp (fun z => fderiv ℝ g z v) 2 (volume.restrict K) := by
    intro v K hKW hK
    obtain ⟨B, hB⟩ : ∃ B, ∀ z ∈ K, ‖fderiv ℝ g z v‖ ≤ B := by
      refine hK.induction_on (p := fun s => ∃ B, ∀ z ∈ s, ‖fderiv ℝ g z v‖ ≤ B) ⟨0, by simp⟩
        (fun s t hst ⟨B, hB⟩ => ⟨B, fun z hz => hB z (hst hz)⟩)
        (fun s t ⟨B, hB⟩ ⟨B', hB'⟩ => ⟨max B B', fun z hz => hz.elim
          (fun h => (hB z h).trans (le_max_left _ _))
          fun h => (hB' z h).trans (le_max_right _ _)⟩) fun z hz => ?_
      obtain ⟨C, t, ht, h⟩ := hlip z (hKW hz)
      obtain ⟨u, hut, hu, hzu⟩ := mem_nhds_iff.1 ht
      refine ⟨u, mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hzu), C * ‖v‖, fun x hx => ?_⟩
      refine (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
      exact norm_fderiv_le_of_lipschitzOn ℝ (hu.mem_nhds hx) (h.mono hut)
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    exact MemLp.of_bound (measurable_fderiv_apply_const ℝ g v).aestronglyMeasurable B
      (ae_restrict_of_forall_mem hK.measurableSet hB)
  have hparts : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W → ∀ v,
      Integrable (fun z => g z * fderiv ℝ φ z v) ∧
      Integrable (fun z => fderiv ℝ g z v * φ z) ∧
      ∫ z, g z * fderiv ℝ φ z v = -∫ z, fderiv ℝ g z v * φ z := by
    intro φ hφ hφc hφW v
    have hF : ∀ z, ∃ C : ℝ≥0, ∃ t ∈ 𝓝 z, LipschitzOnWith C (fun z => g z * φ z) t := by
      intro z
      by_cases hz : z ∈ W
      · obtain ⟨C, t, ht, h⟩ := hlip z hz
        obtain ⟨D, s, hs, h'⟩ := (hφ.of_le (by simp)).locallyLipschitz z
        obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem ht hs)
        obtain ⟨Bg, hBg⟩ := (isCompact_closedBall z r).exists_bound_of_continuousOn
          ((h.mono (hball.trans inter_subset_left)).continuousOn)
        obtain ⟨Bφ, hBφ⟩ := (isCompact_closedBall z r).exists_bound_of_continuousOn
          hφ.continuous.continuousOn
        have hBg0 := (norm_nonneg _).trans (hBg z (Metric.mem_closedBall_self hr.le))
        have hBφ0 := (norm_nonneg _).trans (hBφ z (Metric.mem_closedBall_self hr.le))
        refine ⟨C * ⟨Bφ, hBφ0⟩ + ⟨Bg, hBg0⟩ * D, _, Metric.closedBall_mem_nhds z hr,
          LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
        have h1 := h.dist_le_mul x (hball hx).1 y (hball hy).1
        have h2 := h'.dist_le_mul x (hball hx).2 y (hball hy).2
        rw [dist_eq_norm] at h1 h2 ⊢
        calc ‖g x * φ x - g y * φ y‖ = ‖(g x - g y) * φ x + g y * (φ x - φ y)‖ := by ring_nf
          _ ≤ ‖g x - g y‖ * ‖φ x‖ + ‖g y‖ * ‖φ x - φ y‖ := by
            refine (norm_add_le _ _).trans (le_of_eq ?_)
            rw [norm_mul, norm_mul]
          _ ≤ (C * dist x y) * Bφ + Bg * (D * dist x y) := by
            gcongr
            · exact hBφ x hx
            · exact hBg y hy
          _ = ((C : ℝ) * Bφ + Bg * D) * dist x y := by ring
          _ = _ := by rw [dist_eq_norm]; rfl
      · refine ⟨0, (tsupport φ)ᶜ, hφc.isClosed.isOpen_compl.mem_nhds fun h => hz (hφW h),
          LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
        simp [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hy]
    have hFc : HasCompactSupport fun z => g z * φ z := hφc.mul_left
    obtain ⟨C, hC⟩ := exists_lipschitzWith_of_hasCompactSupport hF hFc
    obtain ⟨hi, h0⟩ := integral_fderiv_apply_eq_zero_of_lipschitzWith hC hFc v
    have hi1 : Integrable fun z => g z * fderiv ℝ φ z v := by
      have hd : Continuous fun z => fderiv ℝ φ z v :=
        (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
      refine Continuous.integrable_of_hasCompactSupport ?_ (hφc.fderiv_apply ℝ v).mul_left
      refine continuous_iff_continuousAt.2 fun z => ?_
      by_cases hz : z ∈ W
      · obtain ⟨C, t, ht, h⟩ := hlip z hz
        exact (h.continuousOn.continuousAt ht).mul hd.continuousAt
      · refine continuousAt_const (y := (0 : ℂ)).congr ?_
        filter_upwards [hφc.isClosed.isOpen_compl.mem_nhds fun h => hz (hφW h)] with x hx
        rw [fderiv_of_notMem_tsupport ℝ hx]
        simp
    have hae : (fun z => fderiv ℝ (fun z => g z * φ z) z v) =ᵐ[volume]
        (fun z => g z * fderiv ℝ φ z v + fderiv ℝ g z v * φ z) := by
      filter_upwards [(ae_restrict_iff' hW.measurableSet).1 hdiff] with z hz
      by_cases hzW : z ∈ W
      · rw [fderiv_fun_mul (hz hzW) (hφ.differentiable (by simp)).differentiableAt]
        simp [mul_comm (φ z)]
      · have hzφ : z ∉ tsupport φ := fun h => hzW (hφW h)
        have hzF : z ∉ tsupport fun z => g z * φ z := fun h =>
          hzφ (tsupport_mul_subset_right h)
        rw [fderiv_of_notMem_tsupport ℝ hzF, fderiv_of_notMem_tsupport ℝ hzφ,
          image_eq_zero_of_notMem_tsupport hzφ]
        simp
    have hi2 : Integrable fun z => fderiv ℝ g z v * φ z := by
      refine ((hi.congr hae).sub hi1).congr (Eventually.of_forall fun z => ?_)
      simp
    refine ⟨hi1, hi2, ?_⟩
    rw [eq_neg_iff_add_eq_zero, ← integral_add hi1 hi2, ← integral_congr_ae hae, h0]
  refine ⟨hk, wirtinger g, wirtingerBar g, fun K hKW hK => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · simpa [show wirtinger g = fun z => (fderiv ℝ g z 1 - I * fderiv ℝ g z I) / 2 from rfl, div_eq_inv_mul] using
      ((hmem 1 K hKW hK).sub ((hmem I K hKW hK).const_mul I)).const_mul (2⁻¹ : ℂ)
  · simpa [show wirtingerBar g = fun z => (fderiv ℝ g z 1 + I * fderiv ℝ g z I) / 2 from rfl, div_eq_inv_mul] using
      ((hmem 1 K hKW hK).add ((hmem I K hKW hK).const_mul I)).const_mul (2⁻¹ : ℂ)
  · intro φ hφ hφc hφW
    obtain ⟨a1, b1, e1⟩ := hparts φ hφ hφc hφW 1
    obtain ⟨a2, b2, e2⟩ := hparts φ hφ hφc hφW I
    have h1 : ∀ z, g z * wirtinger φ z =
        2⁻¹ * (g z * fderiv ℝ φ z 1 - I * (g z * fderiv ℝ φ z I)) := fun z => by
      rw [wirtinger]; ring
    have h2 : ∀ z, wirtinger g z * φ z =
        2⁻¹ * (fderiv ℝ g z 1 * φ z - I * (fderiv ℝ g z I * φ z)) := fun z => by
      rw [wirtinger]; ring
    simp only [h1, h2, integral_const_mul, integral_sub a1 (a2.const_mul I),
      integral_sub b1 (b2.const_mul I), e1, e2]
    ring
  · intro φ hφ hφc hφW
    obtain ⟨a1, b1, e1⟩ := hparts φ hφ hφc hφW 1
    obtain ⟨a2, b2, e2⟩ := hparts φ hφ hφc hφW I
    have h1 : ∀ z, g z * wirtingerBar φ z =
        2⁻¹ * (g z * fderiv ℝ φ z 1 + I * (g z * fderiv ℝ φ z I)) := fun z => by
      rw [wirtingerBar]; ring
    have h2 : ∀ z, wirtingerBar g z * φ z =
        2⁻¹ * (fderiv ℝ g z 1 * φ z + I * (fderiv ℝ g z I * φ z)) := fun z => by
      rw [wirtingerBar]; ring
    simp only [h1, h2, integral_const_mul, integral_add a1 (a2.const_mul I),
      integral_add b1 (b2.const_mul I), e1, e2]
    ring
  · filter_upwards [hdil, hdiff] with z h1 h2 using h1 h2

end Kleinian.Gluing
