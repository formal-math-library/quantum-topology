/-
Maps near a cylinder: bounds for the derivative, and translations.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Composition
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Maps near a cylinder

A map of a half-cylinder to the product of a line with a normed space that converges exponentially
to a cylinder has bounded derivatives, and it nearly commutes with the translations.

## Main results

* `FarFloer.Taubes.exists_cylinder_estimates`: these bounds.
-/

open EmbeddedContact.Ends Filter Metric Set
open scoped ContDiff Topology

noncomputable section

namespace FarFloer.Taubes

/-- Smooth functions of an angle and of a decaying quantity are bounded and Lipschitz, and along
lines of constant angle they change exponentially little. -/
theorem exists_norm_sub_le_of_hasDecay {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {H : ℝ × F → G}
    (hH : ContDiff ℝ 1 H) {r : ℝ × ℝ → F} {δ : ℝ} (hδ : 0 < δ) (hr : HasDecay δ r) (C : ℝ) :
    ∃ K s₀ : ℝ, 0 ≤ K ∧ 0 ≤ s₀ ∧ ∀ q : ℝ × ℝ, s₀ < q.1 → |q.2| ≤ C → ‖H (q.2, r q)‖ ≤ K ∧
      ∀ q' : ℝ × ℝ, s₀ < q'.1 → |q'.2| ≤ C → ‖H (q.2, r q) - H (q'.2, r q')‖ ≤
        K * (|q.2 - q'.2| + Real.exp (-δ * min q.1 q'.1) * ‖q - q'‖) := by
  have := FiniteDimensional.proper_real F
  set B := closedBall (0 : ℝ × F) (max C 1)
  have hB : IsCompact B := isCompact_closedBall _ _
  obtain ⟨L, hL⟩ := (hH.locallyLipschitz.locallyLipschitzOn
    (s := B)).exists_lipschitzOnWith_of_compact hB
  obtain ⟨K₁, hK₁⟩ := hB.exists_bound_of_continuousOn hH.continuous.continuousOn
  obtain ⟨K₂, h1⟩ := hr.fderiv.isBigO_zero.bound
  obtain ⟨s₁, h2⟩ := eventually_comap_fst.1 (h1.and (((hr.tendsto hδ).eventually
    (closedBall_mem_nhds (0 : F) one_pos)).and hr.eventually_contDiffAt))
  have h3 (q : ℝ × ℝ) (hq : s₁ < q.1) (hq' : |q.2| ≤ C) : (q.2, r q) ∈ B := by
    rw [mem_closedBall_zero_iff]
    exact max_le_max hq' (mem_closedBall_zero_iff.1 (h2 q hq).2.1)
  have h4 (q q' : ℝ × ℝ) (hq : s₁ < q.1) (hq' : s₁ < q'.1) :
      ‖r q - r q'‖ ≤ |K₂| * (Real.exp (-δ * min q.1 q'.1) * ‖q - q'‖) := by
    have h5 : Convex ℝ {z : ℝ × ℝ | min q.1 q'.1 ≤ z.1} :=
      convex_halfSpace_ge (LinearMap.fst ℝ ℝ ℝ).isLinear _
    rw [← mul_assoc]
    refine h5.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z hz => ?_) (fun z hz => ?_)
      (min_le_right q.1 q'.1) (min_le_left q.1 q'.1)
    · exact (h2 z ((lt_min hq hq').trans_le hz)).2.2.differentiableAt (by simp)
    · refine (h2 z ((lt_min hq hq').trans_le hz)).1.trans ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul (le_abs_self K₂) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg K₂)
      have := mul_le_mul_of_nonneg_left (show min q.1 q'.1 ≤ z.1 from hz) hδ.le
      linarith
  refine ⟨max K₁ (L * (1 + |K₂|)), max s₁ 0, (by positivity : (0 : ℝ) ≤ L * (1 + |K₂|)).trans
    (le_max_right _ _), le_max_right _ _, fun q hq hqC => ?_⟩
  have h5 := h3 q ((le_max_left _ _).trans_lt hq) hqC
  refine ⟨(hK₁ _ h5).trans (le_max_left _ _), fun q' hq' hqC' => ?_⟩
  refine (hL.norm_sub_le h5 (h3 q' ((le_max_left _ _).trans_lt hq') hqC')).trans ?_
  have h6 := h4 q q' ((le_max_left _ _).trans_lt hq) ((le_max_left _ _).trans_lt hq')
  set E := Real.exp (-δ * min q.1 q'.1) * ‖q - q'‖
  have hE : 0 ≤ E := by positivity
  have h7 : ‖(q.2, r q) - (q'.2, r q')‖ ≤ |q.2 - q'.2| + |K₂| * E :=
    max_le (le_add_of_nonneg_right (by positivity))
      (h6.trans (le_add_of_nonneg_left (abs_nonneg _)))
  calc _ ≤ L * (|q.2 - q'.2| + |K₂| * E) := by gcongr
    _ ≤ L * (1 + |K₂|) * (|q.2 - q'.2| + E) := by
      rw [mul_assoc]
      gcongr
      nlinarith [abs_nonneg K₂, abs_nonneg (q.2 - q'.2),
        mul_nonneg (abs_nonneg K₂) (abs_nonneg (q.2 - q'.2))]
    _ ≤ _ := by gcongr; exact le_max_right _ _

/-- **Maps near a cylinder**: the derivative is bounded and Lipschitz, and a translation along the
cylinder is one of the values, up to an exponentially small error. -/
theorem exists_cylinder_estimates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ × ℂ → E} (hΦ : ContDiff ℝ ∞ Φ) {w : ℝ × ℝ → ℝ × ℝ × ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hw : HasDecay δ w) {T c : ℝ} {Q : ℝ × ℝ → ℝ × E} {s₁ : ℝ}
    (hQ : ∀ q, s₁ < q.1 → Q q = (T * (q.1 + c + (w q).1), Φ ((q.2, 0) + (w q).2))) (C : ℝ) :
    ∃ K s₀ : ℝ, 0 ≤ K ∧ 0 ≤ s₀ ∧ ∀ q : ℝ × ℝ, s₀ < q.1 → |q.2| ≤ C → DifferentiableAt ℝ Q q ∧
      ‖fderiv ℝ Q q‖ ≤ K ∧ |T| / 2 ≤ |(fderiv ℝ Q q (1, 0)).1| ∧
      (∀ q' : ℝ × ℝ, s₀ < q'.1 → |q'.2| ≤ C → ‖fderiv ℝ Q q - fderiv ℝ Q q'‖ ≤ K * ‖q - q'‖) ∧
      ∀ a : ℝ, |a| ≤ 1 → s₀ < q.1 + a →
        ‖Q (q.1 + a, q.2) - Q q - (T * a, 0)‖ ≤ K * Real.exp (-δ * q.1) * |a| ∧
        ‖fderiv ℝ Q (q.1 + a, q.2) - fderiv ℝ Q q‖ ≤ K * Real.exp (-δ * q.1) * |a| := by
  let B : ℝ × ℝ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0
  let H (x : ℝ × (ℝ × ℝ × ℂ) × (ℝ × ℝ →L[ℝ] ℝ × ℝ × ℂ)) : (ℝ × E) × (ℝ × ℝ →L[ℝ] ℝ × E) :=
    ((T * x.2.1.1, Φ ((x.1, 0) + x.2.1.2)), (ContinuousLinearMap.inl ℝ ℝ E).comp
        (T • (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)).comp x.2.2) +
      (ContinuousLinearMap.inr ℝ ℝ E).comp ((fderiv ℝ Φ ((x.1, 0) + x.2.1.2)).comp
        (B + (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)).comp x.2.2)))
  have hH : ContDiff ℝ 1 H := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ Φ) := hΦ.fderiv_right (by norm_cast)
    have h2 : ContDiff ℝ 1 fun x : ℝ × (ℝ × ℝ × ℂ) × (ℝ × ℝ →L[ℝ] ℝ × ℝ × ℂ) =>
      ((x.1, 0) + x.2.1.2 : ℝ × ℂ) := by fun_prop
    have h3 : ContDiff ℝ 1 fun x : ℝ × (ℝ × ℝ × ℂ) × (ℝ × ℝ →L[ℝ] ℝ × ℝ × ℂ) => x.2.2 :=
      contDiff_snd.snd
    have h4 : ContDiff ℝ 1 fun x : ℝ × (ℝ × ℝ × ℂ) × (ℝ × ℝ →L[ℝ] ℝ × ℝ × ℂ) =>
      T • (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)).comp x.2.2 :=
      (contDiff_const.clm_comp h3).const_smul T
    have h5 : ContDiff ℝ 1 fun x : ℝ × (ℝ × ℝ × ℂ) × (ℝ × ℝ →L[ℝ] ℝ × ℝ × ℂ) =>
      B + (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)).comp x.2.2 :=
      contDiff_const.add (contDiff_const.clm_comp h3)
    have h6 : ContDiff ℝ 1 fun x : ℝ × (ℝ × ℝ × ℂ) × (ℝ × ℝ →L[ℝ] ℝ × ℝ × ℂ) =>
      fderiv ℝ Φ ((x.1, 0) + x.2.1.2) := h1.comp h2
    have h7 : ContDiff ℝ 1 fun x : ℝ × (ℝ × ℝ × ℂ) × (ℝ × ℝ →L[ℝ] ℝ × ℝ × ℂ) =>
      Φ ((x.1, 0) + x.2.1.2) := (hΦ.of_le (by simp)).comp h2
    have h8 : ContDiff ℝ 1 fun x : ℝ × (ℝ × ℝ × ℂ) × (ℝ × ℝ →L[ℝ] ℝ × ℝ × ℂ) =>
      T * x.2.1.1 := contDiff_const.mul contDiff_snd.fst.fst
    exact (h8.prodMk h7).prodMk ((contDiff_const.clm_comp h4).add
      (contDiff_const.clm_comp (h6.clm_comp h5)))
  obtain ⟨K, s₂, hK, hs₂, h⟩ := exists_norm_sub_le_of_hasDecay hH hδ (hw.prodMk hw.fderiv) C
  obtain ⟨s₃, h3⟩ := eventually_comap_fst.1 (((hw.fderiv.tendsto hδ).eventually
    (closedBall_mem_nhds 0 (half_pos one_pos))).and hw.eventually_contDiffAt)
  let L : ℝ × ℝ →L[ℝ] ℝ × E :=
    (ContinuousLinearMap.inl ℝ ℝ E).comp (T • ContinuousLinearMap.fst ℝ ℝ ℝ)
  set s₀ := max (max s₁ s₃) s₂
  have hQ' {q : ℝ × ℝ} (hq : s₀ < q.1) :
      Q q = (T * (q.1 + c), 0) + (H (q.2, w q, fderiv ℝ w q)).1 := by
    rw [hQ q (((le_max_left _ _).trans (le_max_left _ _)).trans_lt hq)]
    refine Prod.ext ?_ (zero_add _).symm
    change _ = T * (q.1 + c) + T * (w q).1
    ring
  have hd {q : ℝ × ℝ} (hq : s₀ < q.1) :
      HasFDerivAt Q (L + (H (q.2, w q, fderiv ℝ w q)).2) q := by
    have h4 := ((h3 q (((le_max_right _ _).trans (le_max_left _ _)).trans_lt hq)).2.differentiableAt
      (by simp)).hasFDerivAt
    have h5 : HasFDerivAt (fun q : ℝ × ℝ => ((q.2, 0) + (w q).2 : ℝ × ℂ))
        (B + (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)).comp (fderiv ℝ w q)) q :=
      (hasFDerivAt_snd.prodMk (hasFDerivAt_const 0 q)).add h4.snd
    have h6 := ((hΦ.differentiable (by simp) ((q.2, 0) + (w q).2)).hasFDerivAt.comp q h5)
    have h7 := (((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).add_const c).add h4.fst).const_mul T
    refine ((h7.prodMk h6).congr_of_eventuallyEq ?_).congr_fderiv ?_
    · filter_upwards [(isOpen_lt_fst s₁).mem_nhds
        (((le_max_left _ _).trans (le_max_left _ _)).trans_lt hq)] with q hq
      exact hQ q hq
    · refine ContinuousLinearMap.ext fun a => ?_
      simp [L, H]
  refine ⟨‖L‖ + (2 * K + K * Real.exp δ), s₀, by positivity, hs₂.trans (le_max_right _ _),
    fun q hq hqC => ?_⟩
  have hq₂ : s₂ < q.1 := (le_max_right _ _).trans_lt hq
  obtain ⟨h4, h5⟩ := h q hq₂ hqC
  have hKe : 0 ≤ K * Real.exp δ := by positivity
  refine ⟨(hd hq).differentiableAt, ?_, ?_, fun q' hq' hqC' => ?_, fun a ha hqa => ?_⟩
  · rw [(hd hq).fderiv]
    exact (norm_add_le _ _).trans (add_le_add_right (((norm_snd_le _).trans h4).trans
      (le_add_of_le_of_nonneg (le_mul_of_one_le_left hK one_le_two) hKe)) _)
  · have h6 := (h3 q (((le_max_right _ _).trans (le_max_left _ _)).trans_lt hq)).1
    rw [dist_zero_right] at h6
    have h7 : |(fderiv ℝ w q (1, 0)).1| ≤ 1 / 2 := by
      refine (norm_fst_le _).trans (((fderiv ℝ w q).le_of_opNorm_le h6 _).trans (le_of_eq ?_))
      simp [Prod.norm_def]
    have h8 : (fderiv ℝ Q q (1, 0)).1 = T * (1 + (fderiv ℝ w q (1, 0)).1) := by
      rw [(hd hq).fderiv]
      simp [L, H, mul_add]
    rw [h8, abs_mul, div_eq_mul_one_div]
    gcongr
    exact le_trans (sub_le_iff_le_add'.1 (le_trans (by norm_num) (abs_le.1 h7).1)) (le_abs_self _)
  · have hq₂' : s₂ < q'.1 := (le_max_right _ _).trans_lt hq'
    rw [(hd hq).fderiv, (hd hq').fderiv, add_sub_add_left_eq_sub]
    have h6 : Real.exp (-δ * min q.1 q'.1) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := hs₂.trans (lt_min hq₂ hq₂').le
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hδ.le) this)
    calc _ ≤ _ := (norm_snd_le _).trans (h5 q' hq₂' hqC')
      _ ≤ K * (‖q - q'‖ + 1 * ‖q - q'‖) := by gcongr; exact norm_snd_le (q - q')
      _ = 2 * K * ‖q - q'‖ := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_of_le (norm_nonneg L) (le_add_of_nonneg_right hKe)
  · have h6 := h5 (q.1 + a, q.2) ((le_max_right _ _).trans_lt hqa) hqC
    have h7 : ‖q - (q.1 + a, q.2)‖ = |a| := by simp [Prod.norm_def]
    have h8 : Real.exp (-δ * min q.1 (q.1 + a)) ≤ Real.exp δ * Real.exp (-δ * q.1) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have : q.1 - 1 ≤ min q.1 (q.1 + a) := le_min (sub_le_self _ zero_le_one)
          (sub_le_iff_le_add'.1 ((sub_le_iff_le_add'.2 le_rfl).trans (abs_le.1 ha).1))
      nlinarith
    simp only [sub_self, abs_zero, zero_add] at h6
    rw [h7, norm_sub_rev] at h6
    have h9 : K * (Real.exp (-δ * min q.1 (q.1 + a)) * |a|) ≤
        (‖L‖ + (2 * K + K * Real.exp δ)) * Real.exp (-δ * q.1) * |a| := by
      calc _ ≤ K * (Real.exp δ * Real.exp (-δ * q.1) * |a|) := by gcongr
        _ = K * Real.exp δ * Real.exp (-δ * q.1) * |a| := by ring
        _ ≤ _ := by gcongr; linarith [norm_nonneg L]
    constructor
    · rw [hQ' hqa, hQ' hq]
      refine (le_of_eq (congrArg norm ?_)).trans ((norm_fst_le _).trans (h6.trans h9))
      refine Prod.ext ?_ (by simp)
      change T * (q.1 + a + c) + _ - (T * (q.1 + c) + _) - T * a = _ - _
      ring
    · rw [(hd hqa).fderiv, (hd hq).fderiv, add_sub_add_left_eq_sub]
      exact (norm_snd_le _).trans (h6.trans h9)

end FarFloer.Taubes
