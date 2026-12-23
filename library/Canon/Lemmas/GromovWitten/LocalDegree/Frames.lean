/-
Isolated zeros of degree one in different coordinates.
-/
import Canon.Lemmas.GromovWitten.LocalDegree.Basic

/-!
# Degree one in other coordinates

That a zero of a map between trivial vector bundles has degree one does not depend on continuous
frames of the bundles.  A part of the values matters only where the other part is zero.

## Main results

* `GromovWitten.HasDegreeOneAt.comp_linear`: linear coordinates of the source.
* `GromovWitten.HasDegreeOneAt.of_frame_source`, `GromovWitten.HasDegreeOneAt.of_frame_target`:
  continuous frames.
* `GromovWitten.HasDegreeOneAt.congr_snd`: the second part of the values.
-/

open Set Filter Topology Metric

noncomputable section

namespace GromovWitten

variable {T V V' W W' : Type*} [NormedAddCommGroup T] [NormedSpace ℂ T] [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup V'] [NormedSpace ℂ V'] [NormedAddCommGroup W]
  [NormedSpace ℂ W] [NormedAddCommGroup W'] [NormedSpace ℂ W']

/-- Linear coordinates of the source do not matter. -/
theorem HasDegreeOneAt.comp_linear {F : V → W} (M : V' ≃L[ℂ] V) {x : V'}
    (h : HasDegreeOneAt F (M x)) : HasDegreeOneAt (fun y => F (M y)) x := by
  obtain ⟨r, hr, H, L, hc, he, hz⟩ := h
  obtain ⟨r', hr', hsub⟩ := nhds_basis_closedBall.mem_iff.1
    (M.continuous.continuousAt.preimage_mem_nhds (closedBall_mem_nhds (M x) hr))
  refine ⟨r', hr', fun q => H (q.1, M q.2), M.trans L, ?_, fun y hy => ⟨(he _ (hsub hy)).1, ?_⟩,
    fun t ht y hy h0 => M.injective (hz t ht _ (hsub hy) h0)⟩
  · exact hc.comp (by fun_prop) fun q hq => ⟨hq.1, hsub hq.2⟩
  · simp [(he _ (hsub hy)).2, map_sub]

/-- **The second part of the values** matters only where the first part is zero. -/
theorem HasDegreeOneAt.congr_snd {s : V → W} {θ θ' : V → W'} {x : V}
    (h : HasDegreeOneAt (fun y => (s y, θ y)) x) (hs : ∀ᶠ y in 𝓝 x, ContinuousAt s y)
    (hθ : ∀ᶠ y in 𝓝 x, ContinuousAt θ y) (hθ' : ∀ᶠ y in 𝓝 x, ContinuousAt θ' y)
    (heq : ∀ᶠ y in 𝓝 x, s y = 0 → θ' y = θ y) : HasDegreeOneAt (fun y => (s y, θ' y)) x := by
  refine h.of_segment ?_ ?_ ?_
  · filter_upwards [hs, hθ'] with y h₁ h₂ using h₁.prodMk h₂
  · filter_upwards [hs, hθ] with y h₁ h₂ using h₁.prodMk h₂
  · filter_upwards [heq, h.eventually_eq] with y h₁ h₂ t ht h0
    have h₃ : s y = 0 := by
      have := congrArg Prod.fst h0
      simpa only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero, ← add_smul, sub_add_cancel,
        one_smul] using this
    refine h₂ ?_
    rw [h₁ h₃, ← add_smul, sub_add_cancel, one_smul] at h0
    exact h0

/-- A continuous frame of the source does not matter. -/
theorem HasDegreeOneAt.of_frame_source {F : T × V → W} {t₀ : T} {v₀ : V'} {A : T → V' →L[ℂ] V}
    (hA : ∀ᶠ t in 𝓝 t₀, ContinuousAt A t) {A₀ : V' ≃L[ℂ] V} (hA₀ : A t₀ = A₀)
    (hF : ∀ᶠ x in 𝓝 (t₀, A₀ v₀), ContinuousAt F x) (h : HasDegreeOneAt F (t₀, A₀ v₀)) :
    HasDegreeOneAt (fun x => F (x.1, A x.1 x.2)) (t₀, v₀) := by
  have h₂ : HasDegreeOneAt (fun x : T × V' => F (x.1, A₀ x.2)) (t₀, v₀) :=
    HasDegreeOneAt.comp_linear ((ContinuousLinearEquiv.refl ℂ T).prodCongr A₀) (x := (t₀, v₀)) h
  refine h₂.of_homotopy (H := fun q => F (q.2.1, A₀ q.2.2 + (1 - q.1 : ℂ) •
    (A q.2.1 q.2.2 - A₀ q.2.2))) ?_ (by simp) (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hF.and h.eventually_eq)
  have hc₁ : Tendsto (Prod.fst : T × V' → T) (𝓝 (t₀, v₀)) (𝓝 t₀) := continuous_fst.tendsto _
  have hc₂ : ContinuousAt (fun x : T × V' => A₀ x.2) (t₀, v₀) := by fun_prop
  have hc₃ : ContinuousAt (fun x : T × V' => A x.1 x.2 - A₀ x.2) (t₀, v₀) :=
    ((hA.self_of_nhds.comp (x := (t₀, v₀)) continuousAt_fst).clm_apply continuousAt_snd).sub hc₂
  filter_upwards [hc₁.eventually hA, hc₁.eventually (ball_mem_nhds t₀ hr),
    hc₂.eventually (ball_mem_nhds _ (half_pos hr)),
    hc₃.eventually (ball_mem_nhds _ (half_pos hr))] with x hxA hx₁ hx₂ hx₃ s hs
  simp only [hA₀, ContinuousLinearEquiv.coe_coe, sub_self, dist_zero_right] at hx₃
  have hmem : (x.1, A₀ x.2 + (1 - s : ℂ) • (A x.1 x.2 - A₀ x.2)) ∈ ball (t₀, A₀ v₀) r := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨hx₁, ?_⟩
    rw [dist_eq_norm, add_sub_right_comm]
    refine (norm_add_le _ _).trans_lt ?_
    have h₃ : ‖(1 - s : ℂ) • (A x.1 x.2 - A₀ x.2)‖ ≤ ‖A x.1 x.2 - A₀ x.2‖ := by
      rw [norm_smul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hs.2])]
      linarith [hs.1]
    have h₄ : ‖A₀ x.2 - (t₀, A₀ v₀).2‖ < r / 2 := by
      rw [← dist_eq_norm]
      exact hx₂
    linarith
  refine ⟨ContinuousAt.comp (g := F) (f := fun q : ℝ × T × V' => (q.2.1, A₀ q.2.2 + (1 - q.1 : ℂ) •
    (A q.2.1 q.2.2 - A₀ q.2.2))) (hball hmem).1 ?_, fun h0 => ?_⟩
  · have hAx : ContinuousAt (fun q : ℝ × T × V' => A q.2.1 q.2.2) (s, x) :=
      (hxA.comp (x := (s, x)) (f := fun q : ℝ × T × V' => q.2.1) (by fun_prop)).clm_apply
        (by fun_prop)
    have hA₀x : ContinuousAt (fun q : ℝ × T × V' => A₀ q.2.2) (s, x) := by fun_prop
    exact ContinuousAt.prodMk (by fun_prop) (hA₀x.add (ContinuousAt.smul (by fun_prop)
      (hAx.sub hA₀x)))
  · have h₅ := (hball hmem).2 h0
    have h₆ : x.1 = t₀ := congrArg Prod.fst h₅
    have h₇ := congrArg Prod.snd h₅
    simp only [h₆, hA₀, ContinuousLinearEquiv.coe_coe, sub_self, smul_zero, add_zero] at h₇
    exact Prod.ext h₆ (A₀.injective h₇)

/-- A continuous frame of the target does not matter. -/
theorem HasDegreeOneAt.of_frame_target {F : V → W} {x₀ : V} {B : V → W →L[ℂ] W'}
    (hB : ∀ᶠ x in 𝓝 x₀, ContinuousAt B x) {B₀ : W ≃L[ℂ] W'} (hB₀ : B x₀ = B₀)
    (hF : ∀ᶠ x in 𝓝 x₀, ContinuousAt F x) (h : HasDegreeOneAt F x₀) :
    HasDegreeOneAt (fun x => B x (F x)) x₀ := by
  have h₂ : HasDegreeOneAt (fun x => B₀ (F x)) x₀ :=
    HasDegreeOneAt.of_comp B₀.symm (by simpa using h)
  refine h₂.of_homotopy (H := fun q => B₀ (F q.2) + (1 - q.1 : ℂ) • (B q.2 (F q.2) - B₀ (F q.2)))
    ?_ (by simp) (by simp)
  set N := ‖(B₀.symm : W' →L[ℂ] W)‖
  have hN : 0 < N + 1 := by positivity
  have hsmall : ∀ᶠ x in 𝓝 x₀, ‖B x - B₀‖ < 1 / (N + 1) := by
    have hc : ContinuousAt (fun x => ‖B x - B₀‖) x₀ := (hB.self_of_nhds.sub continuousAt_const).norm
    refine hc.eventually (gt_mem_nhds ?_)
    simp only [hB₀, sub_self, norm_zero]
    positivity
  filter_upwards [hB, hF, hsmall, h.eventually_eq] with x hx₁ hx₂ hx₃ hx₄ s hs
  refine ⟨?_, fun h0 => hx₄ ?_⟩
  · have h₁ : ContinuousAt (fun q : ℝ × V => F q.2) (s, x) := hx₂.comp continuousAt_snd
    have h₃ : ContinuousAt (fun q : ℝ × V => B q.2 (F q.2)) (s, x) :=
      (hx₁.comp (x := (s, x)) continuousAt_snd).clm_apply h₁
    have h₄ : ContinuousAt (fun q : ℝ × V => B₀ (F q.2)) (s, x) :=
      B₀.continuous.continuousAt.comp h₁
    exact h₄.add (ContinuousAt.smul (by fun_prop) (h₃.sub h₄))
  · by_contra hne
    have hpos : 0 < ‖F x‖ := norm_pos_iff.2 hne
    have h₅ : ‖B₀ (F x)‖ ≤ 1 / (N + 1) * ‖F x‖ := by
      rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_smul]
      have h₆ : ‖(1 - s : ℂ)‖ ≤ 1 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [hs.2])]
        linarith [hs.1]
      refine (mul_le_of_le_one_left (norm_nonneg _) h₆).trans ?_
      exact ((B x - B₀).le_opNorm (F x)).trans (by gcongr)
    have h₇ : ‖F x‖ ≤ N * ‖B₀ (F x)‖ := by
      simpa using (B₀.symm : W' →L[ℂ] W).le_opNorm (B₀ (F x))
    have h₈ : N * (1 / (N + 1)) < 1 := by
      rw [mul_one_div, div_lt_one hN]
      linarith
    have h₉ : ‖F x‖ ≤ N * (1 / (N + 1)) * ‖F x‖ := by
      rw [mul_assoc]
      exact h₇.trans (mul_le_mul_of_nonneg_left h₅ (norm_nonneg _))
    nlinarith

end GromovWitten
