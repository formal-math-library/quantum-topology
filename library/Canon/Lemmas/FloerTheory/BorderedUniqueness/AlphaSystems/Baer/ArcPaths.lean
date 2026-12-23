/-
Regular loops along the arcs of a system, straight at the puncture.
-/
import Canon.Lemmas.Analysis.MorseModel
import Canon.Lemmas.BorderedFloer.Gluing.ArcBody
import Canon.Lemmas.FloerTheory.BorderedMoves.Positioning
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Chain
import Canon.Lemmas.Topology.CircleDegree

/-!
# Loops along the arcs

An arc is run once by a regular loop which near its two ends runs along the rays at any constant
speed.  The loop runs the circle of the arc once, in the sense in which the arc leaves the
puncture by the first ray.

## Main results

* `FloerTheory.BorderedUniqueness.Baer.exists_arcLoop`: the loop of an arc of a diagram.
* `FloerTheory.BorderedUniqueness.Baer.exists_systemLoop`: the loop of an arc of a system.
* `FloerTheory.BorderedUniqueness.Baer.exists_turns`: its turn on the circle of the arc.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Function BorderedFloer BorderedFloer.Gluing HeegaardFloer FloerAnalysis
  FloerTheory.BorderedMoves

noncomputable section

namespace FloerTheory.BorderedUniqueness.Baer

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

variable (H) in
/-- The point at the signed distance `u` on the line of the ray `q`. -/
def linePoint (q : Fin (4 * k)) (u : ℝ) : H.Surface :=
  H.endChart.symm ((u : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I))

/-- The coordinate of a point of a line. -/
theorem norm_line (q : Fin (4 * k)) (u : ℝ) :
    ‖(u : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I)‖ = |u| := by
  simp [Complex.norm_exp_ofReal_mul_I]

/-- Short lines lie in the chart. -/
theorem line_mem_target (q : Fin (4 * k)) {u : ℝ} (hu : |u| < 1) :
    (u : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I) ∈ H.endChart.target := by
  rw [H.endChart_spec.2.2.1, mem_ball_zero_iff, norm_line]
  exact hu

/-- A regular function of the distance runs regularly along a line. -/
theorem linePoint_regular (q : Fin (4 * k)) {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ ∞ f t)
    (hd : deriv f t ≠ 0) (hn : |f t| < 1) :
    ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (fun u => linePoint H q (f u)) t ∧
      mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun u => linePoint H q (f u)) t ≠ 0 := by
  set d : ℂ := Complex.exp ((H.angle q : ℂ) * Complex.I)
  have hg : ContDiffAt ℝ ∞ (fun u => (f u : ℂ) * d) t :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp t hf).mul contDiffAt_const
  have hmem := line_mem_target (H := H) q hn
  obtain ⟨he, he'⟩ := contMDiffOn_endChart H
  have := SmoothEmbedding.isManifold_real H.Surface
  have hs := he'.contMDiffAt (H.endChart.open_target.mem_nhds hmem)
  refine ⟨hs.comp (f := fun u => (f u : ℂ) * d) t hg.contMDiffAt,
    SmoothEmbedding.mfderiv_comp_ne_zero_of_injective (f := H.endChart.symm)
      (γ := fun u => (f u : ℂ) * d) (hs.mdifferentiableAt (by simp))
      (hg.contMDiffAt.mdifferentiableAt (by simp))
      ((OpenPartialHomeomorph.MDifferentiable.mfderiv_bijective (e := H.endChart.symm)
        ⟨he'.mdifferentiableOn (by simp), he.mdifferentiableOn (by simp)⟩) hmem).1 ?_⟩
  have hD : HasDerivAt (fun u => (f u : ℂ) * d) (((deriv f t : ℝ) : ℂ) * d) t :=
    ((hf.differentiableAt (by simp)).hasDerivAt.ofReal_comp).mul_const d
  rw [mfderiv_eq_fderiv, hD.hasFDerivAt.fderiv]
  intro h
  have h1 := DFunLike.congr_fun h (1 : ℝ)
  have h2 : (1 : ℝ) • (((deriv f t : ℝ) : ℂ) * d) = 0 := h1
  simp [d] at h2
  exact hd h2

/-- The rays of an arc are on it. -/
theorem linePoint_mem (q : Fin (4 * k)) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    linePoint H q u ∈ range (H.arc (Z.matching q)) := by
  have hz : (u : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_line, abs_of_nonneg hu.1]; exact hu.2
  refine (H.arc_rays _ _ hz).2 (Or.inr ⟨q, rfl, ?_⟩)
  rw [norm_line, abs_of_nonneg hu.1]

variable (H) in
/-- **The loop of an arc of a diagram.** -/
theorem exists_arcLoop (q : Fin (4 * k)) {s : ℝ} (hs : 0 < s) :
    ∃ Γ : ℝ → H.Surface, ∃ ε > (0 : ℝ),
      (∀ t ∈ Ioo (-ε) (1 + ε), ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ Γ t ∧
        mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) Γ t ≠ 0) ∧
      InjOn Γ (Ico 0 1) ∧ Γ '' Icc 0 1 = range (H.arc (Z.matching q)) ∧
      (∀ t ∈ Ioo (-ε) (1 + ε), Γ t ∈ range (H.arc (Z.matching q)) ∪ H.endChart.source) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), Γ t = linePoint H q (s * t)) ∧
      ∀ᶠ t in 𝓝 (1 : ℝ), Γ t = linePoint H (Z.partner q) (s * (1 - t)) := by
  obtain ⟨δ, b, r₀, r₁, hb⟩ := exists_arcBody H q (ρ := 1 / 2) (by norm_num)
  set q' := Z.partner q
  -- the radii before and after the body
  have ha : ∀ᶠ t in 𝓝 (1 / 3 : ℝ), r₀ (3 * t - 1) ∈ Ioo (0 : ℝ) 1 ∧
      b (3 * t - 1) = rayPoint H q (r₀ (3 * t - 1)) ∧ ContDiffAt ℝ ∞ r₀ (3 * t - 1) ∧
      0 < deriv r₀ (3 * t - 1) :=
    ((by fun_prop : Continuous fun t : ℝ => 3 * t - 1).tendsto' (1 / 3 : ℝ) 0
      (by norm_num)).eventually hb.start
  have hc : ∀ᶠ u in 𝓝 (1 / 3 : ℝ), r₁ (2 - 3 * u) ∈ Ioo (0 : ℝ) 1 ∧
      b (2 - 3 * u) = rayPoint H q' (r₁ (2 - 3 * u)) ∧ ContDiffAt ℝ ∞ r₁ (2 - 3 * u) ∧
      deriv r₁ (2 - 3 * u) < 0 :=
    ((by fun_prop : Continuous fun u : ℝ => 2 - 3 * u).tendsto' (1 / 3 : ℝ) 1
      (by norm_num)).eventually hb.finish
  have hlin : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ (fun t : ℝ => s * t) t ∧
      0 < deriv (fun t : ℝ => s * t) t := Eventually.of_forall fun t =>
    ⟨contDiffAt_const.mul contDiffAt_id, by
      rw [((hasDerivAt_id' t).const_mul s).deriv, mul_one]; exact hs⟩
  obtain ⟨κ, hκs, hκd, hκ0, hκ1⟩ := MorseModel.exists_contDiff_deriv_pos_eventuallyEq
    (κ₁ := fun t => s * t) (κ₂ := fun t => r₀ (3 * t - 1))
    (by norm_num : (0 : ℝ) < 1 / 3) hlin
    (by
      filter_upwards [ha] with t ⟨_, _, h1, h2⟩
      have hd := (h1.differentiableAt (by simp)).hasDerivAt.comp t
        (((hasDerivAt_id' t).const_mul 3).sub_const 1)
      refine ⟨h1.comp (f := fun t : ℝ => 3 * t - 1) t (by fun_prop), ?_⟩
      rw [show deriv (fun t => r₀ (3 * t - 1)) t = _ from hd.deriv]
      linarith)
    (by norm_num [hb.start_eq])
  obtain ⟨η, hηs, hηd, hη0, hη1⟩ := MorseModel.exists_contDiff_deriv_pos_eventuallyEq
    (κ₁ := fun t => s * t) (κ₂ := fun u => r₁ (2 - 3 * u))
    (by norm_num : (0 : ℝ) < 1 / 3) hlin
    (by
      filter_upwards [hc] with u ⟨_, _, h1, h2⟩
      have hd := (h1.differentiableAt (by simp)).hasDerivAt.comp u
        (((hasDerivAt_id' u).const_mul 3).const_sub 2)
      refine ⟨h1.comp (f := fun u : ℝ => 2 - 3 * u) u (by fun_prop), ?_⟩
      rw [show deriv (fun u => r₁ (2 - 3 * u)) u = _ from hd.deriv]
      linarith)
    (by norm_num [hb.finish_eq])
  have hκv : κ 0 = 0 ∧ κ (1 / 3) = 1 / 2 :=
    ⟨by rw [hκ0.self_of_nhds]; simp, by rw [hκ1.self_of_nhds]; norm_num [hb.start_eq]⟩
  have hηv : η 0 = 0 ∧ η (1 / 3) = 1 / 2 :=
    ⟨by rw [hη0.self_of_nhds]; simp, by rw [hη1.self_of_nhds]; norm_num [hb.finish_eq]⟩
  have hκm : StrictMono κ := strictMono_of_deriv_pos hκd
  have hηm : StrictMono η := strictMono_of_deriv_pos hηd
  have hrange : ∀ {f : ℝ → ℝ}, StrictMono f → f 0 = 0 → f (1 / 3) = 1 / 2 →
      ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) (1 / 3) → f t ∈ Ico (0 : ℝ) (1 / 2) :=
    fun hf h0 h1 t ht => ⟨h0 ▸ hf.monotone ht.1, h1 ▸ hf ht.2⟩
  obtain ⟨ε, hε, hεκ⟩ : ∃ ε > (0 : ℝ), ∀ t ∈ Ioo (-ε) (0 : ℝ), |κ t| < 1 / 2 ∧ |η t| < 1 / 2 := by
    have h0 : ∀ {f : ℝ → ℝ}, Continuous f → f 0 = 0 → ∀ᶠ t in 𝓝 (0 : ℝ), |f t| < 1 / 2 :=
      fun hf e => (hf.abs.tendsto' (0 : ℝ) 0 (by simp [e])).eventually
        (Iio_mem_nhds (by norm_num))
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1
      ((h0 hκs.continuous hκv.1).and (h0 hηs.continuous hηv.1))
    exact ⟨ε, hε, fun t ht => h (show dist t 0 < ε by
      rw [Real.dist_eq, sub_zero, abs_of_neg ht.2]; linarith [ht.1])⟩
  have hbound : ∀ {f : ℝ → ℝ}, StrictMono f → f 0 = 0 → f (1 / 3) = 1 / 2 →
      (∀ t ∈ Ioo (-ε) (0 : ℝ), |f t| < 1 / 2) → ∀ {t : ℝ}, t ∈ Ioo (-ε) (1 / 3) →
        |f t| < 1 / 2 := fun {f} hf h0 h1 hneg {t} ht => by
    rcases lt_or_ge t 0 with h | h
    · exact hneg t ⟨ht.1, h⟩
    · obtain ⟨a, b⟩ := hrange hf h0 h1 ⟨h, ht.2⟩
      rw [abs_of_nonneg a]; exact b
  have hκb := fun {t : ℝ} (ht : t ∈ Ioo (-ε) (1 / 3)) =>
    hbound hκm hκv.1 hκv.2 (fun t ht => (hεκ t ht).1) ht
  have hηb := fun {t : ℝ} (ht : t ∈ Ioo (-ε) (1 / 3)) =>
    hbound hηm hηv.1 hηv.2 (fun t ht => (hεκ t ht).2) ht
  set Γ : ℝ → H.Surface := fun t =>
    if t < 1 / 3 then linePoint H q (κ t) else if t ≤ 2 / 3 then b (3 * t - 1)
    else linePoint H q' (η (1 - t)) with hΓ
  have j1 : ∀ᶠ t in 𝓝 (1 / 3 : ℝ), linePoint H q (κ t) = b (3 * t - 1) := by
    filter_upwards [hκ1, ha] with t e ⟨_, h, _, _⟩
    rw [e, h]; rfl
  have j2 : ∀ᶠ t in 𝓝 (2 / 3 : ℝ), linePoint H q' (η (1 - t)) = b (3 * t - 1) := by
    filter_upwards [((continuous_sub_left (1 : ℝ)).tendsto' (2 / 3 : ℝ) (1 / 3)
      (by norm_num)).eventually (hη1.and hc)] with t ⟨e, _, h, _, _⟩
    rw [e, show 3 * t - 1 = 2 - 3 * (1 - t) by ring, h]; rfl
  have hout : ∀ t ∈ Icc (1 / 3 : ℝ) (2 / 3), b (3 * t - 1) ∈ range (H.arc (Z.matching q)) ∧
      b (3 * t - 1) ∉ H.endChart.symm '' ball 0 (1 / 2) := fun t ht =>
    hb.image_eq.subset ⟨_, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
  have hin : ∀ (p : Fin (4 * k)) {u : ℝ}, |u| < 1 / 2 →
      linePoint H p u ∈ H.endChart.symm '' ball 0 (1 / 2) := fun p u hu =>
    ⟨_, mem_ball_zero_iff.2 ((norm_line p u).trans_lt hu), rfl⟩
  refine ⟨Γ, ε, hε, fun t ht => ?_, ?_, ?_, fun t ht => ?_, ?_, ?_⟩
  · -- regular
    suffices ∃ f : ℝ → H.Surface, Γ =ᶠ[𝓝 t] f ∧
        ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ f t ∧ mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) f t ≠ 0 by
      obtain ⟨f, he, h1, h2⟩ := this
      exact ⟨h1.congr_of_eventuallyEq he, by rw [he.mfderiv_eq]; exact h2⟩
    have hmid : ∀ u ∈ Icc (1 / 3 : ℝ) (2 / 3),
        ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (fun t => b (3 * t - 1)) u ∧
          mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun t => b (3 * t - 1)) u ≠ 0 := fun u hu => by
      have hI : 3 * u - 1 ∈ Ioo (-δ) (1 + δ) :=
        ⟨by linarith [hu.1, hb.pos], by linarith [hu.2, hb.pos]⟩
      have hl : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ => 3 * t - 1) u :=
        (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 3 * t - 1).contMDiff.contMDiffAt
      have hbs := hb.contMDiffOn.contMDiffAt (Ioo_mem_nhds hI.1 hI.2)
      refine ⟨hbs.comp (f := fun t : ℝ => 3 * t - 1) u hl, fun h => hb.mfderiv_ne_zero _ hI ?_⟩
      rw [show (fun t => b (3 * t - 1)) = b ∘ fun t : ℝ => 3 * t - 1 from rfl,
        mfderiv_comp u (hbs.mdifferentiableAt (by simp)) (hl.mdifferentiableAt (by simp)),
        mfderiv_eq_fderiv, (((hasDerivAt_id' u).const_mul 3).sub_const 1).hasFDerivAt.fderiv] at h
      exact eq_zero_of_comp_toSpanSingleton (by norm_num : (3 * 1 : ℝ) ≠ 0) _ h
    rcases lt_trichotomy t (1 / 3) with h | rfl | h
    · refine ⟨_, ?_, linePoint_regular q hκs.contDiffAt (hκd t).ne'
        ((hκb ⟨ht.1, h⟩).trans (by norm_num))⟩
      filter_upwards [Iio_mem_nhds h] with u hu
      simp only [hΓ, if_pos (show u < 1 / 3 from hu)]
    · refine ⟨_, ?_, hmid _ ⟨le_rfl, by norm_num⟩⟩
      filter_upwards [j1, Iio_mem_nhds (by norm_num : (1 / 3 : ℝ) < 2 / 3)] with u hu hu'
      simp only [hΓ, if_pos (le_of_lt (show u < 2 / 3 from hu'))]
      split_ifs
      exacts [hu, rfl]
    rcases lt_trichotomy t (2 / 3) with h' | rfl | h'
    · refine ⟨_, ?_, hmid t ⟨h.le, h'.le⟩⟩
      filter_upwards [Ioo_mem_nhds h h'] with u hu
      simp only [hΓ, if_neg (not_lt.2 hu.1.le), if_pos hu.2.le]
    · refine ⟨_, ?_, hmid _ ⟨by norm_num, le_rfl⟩⟩
      filter_upwards [j2, Ioi_mem_nhds (by norm_num : (1 / 3 : ℝ) < 2 / 3)] with u hu hu'
      simp only [hΓ, if_neg (not_lt.2 (le_of_lt (show 1 / 3 < u from hu')))]
      split_ifs
      exacts [rfl, hu]
    · have hd : HasDerivAt (fun t => η (1 - t)) (-deriv η (1 - t)) t := by
        simpa [Function.comp_def] using ((hηs.differentiable (by simp) (1 - t)).hasDerivAt.comp t
          ((hasDerivAt_id' t).const_sub 1))
      refine ⟨_, ?_, linePoint_regular q' (f := fun t => η (1 - t))
        (hηs.contDiffAt.comp t (by fun_prop)) (by rw [hd.deriv]; simpa using (hηd _).ne')
        ((hηb ⟨by linarith [ht.2], by linarith⟩).trans (by norm_num))⟩
      filter_upwards [Ioi_mem_nhds h'] with u hu
      simp only [hΓ, if_neg (show ¬ u < 1 / 3 by linarith [show 2 / 3 < u from hu]),
        if_neg (not_le.2 (show 2 / 3 < u from hu))]
  · -- injective
    have hdir : ∀ {p p' : Fin (4 * k)} {u v : ℝ}, |u| < 1 / 2 → |v| < 1 / 2 →
        linePoint H p u = linePoint H p' v → (u : ℂ) * Complex.exp ((H.angle p : ℂ) * Complex.I) =
          (v : ℂ) * Complex.exp ((H.angle p' : ℂ) * Complex.I) := fun hu hv h =>
      H.endChart.symm.injOn (line_mem_target _ (hu.trans (by norm_num)))
        (line_mem_target _ (hv.trans (by norm_num))) h
    have hsame : ∀ {p : Fin (4 * k)} {u v : ℝ}, |u| < 1 / 2 → |v| < 1 / 2 →
        linePoint H p u = linePoint H p v → u = v := fun hu hv h => by
      simpa using mul_right_cancel₀ (Complex.exp_ne_zero _) (hdir hu hv h)
    have hdiff : ∀ {u v : ℝ}, u ∈ Ico (0 : ℝ) (1 / 2) → v ∈ Ioo (0 : ℝ) (1 / 2) →
        linePoint H q u ≠ linePoint H q' v := fun {u v} hu hv h => by
      rcases hu.1.eq_or_lt with rfl | hu0
      · have := hdir (by norm_num) (by rw [abs_of_pos hv.1]; exact hv.2) h
        simp [hv.1.ne'] at this
      · exact (Z.partner_ne q) (rayPoint_injective H ⟨hv.1, hv.2.trans (by norm_num)⟩
          ⟨hu0, hu.2.trans (by norm_num)⟩ h.symm).1
    have hA : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) (1 / 3) → κ t ∈ Ico (0 : ℝ) (1 / 2) :=
      hrange hκm hκv.1 hκv.2
    have hB : ∀ {t : ℝ}, t ∈ Ioo (2 / 3 : ℝ) 1 → η (1 - t) ∈ Ioo (0 : ℝ) (1 / 2) := fun ht =>
      ⟨hηv.1 ▸ hηm (by linarith [ht.2]), hηv.2 ▸ hηm (by linarith [ht.1])⟩
    have habs : ∀ {u : ℝ}, u ∈ Ico (0 : ℝ) (1 / 2) → |u| < 1 / 2 := fun hu => by
      rw [abs_of_nonneg hu.1]; exact hu.2
    intro t ht u hu he
    simp only [hΓ] at he
    split_ifs at he with a c d a' c d c d
    · exact hκm.injective (hsame (habs (hA ⟨ht.1, a⟩)) (habs (hA ⟨hu.1, c⟩)) he)
    · exact absurd (he ▸ hin q (habs (hA ⟨ht.1, a⟩))) (hout u ⟨not_lt.1 c, d⟩).2
    · exact absurd he (hdiff (hA ⟨ht.1, a⟩) (hB ⟨not_le.1 d, hu.2⟩))
    · exact absurd (he ▸ hin q (habs (hA ⟨hu.1, c⟩))) (hout t ⟨not_lt.1 a, a'⟩).2
    · linarith [hb.injOn (⟨by linarith [hb.pos], by linarith [hb.pos]⟩ :
          3 * t - 1 ∈ Ioo (-δ) (1 + δ))
        (⟨by linarith [hb.pos], by linarith [hb.pos]⟩ : 3 * u - 1 ∈ Ioo (-δ) (1 + δ)) he]
    · exact absurd (he ▸ hin q' (habs (Ioo_subset_Ico_self (hB ⟨not_le.1 d, hu.2⟩))))
        (hout t ⟨not_lt.1 a, a'⟩).2
    · exact absurd he.symm (hdiff (hA ⟨hu.1, c⟩) (hB ⟨not_le.1 a', ht.2⟩))
    · exact absurd (he ▸ hin q' (habs (Ioo_subset_Ico_self (hB ⟨not_le.1 a', ht.2⟩))))
        (hout u ⟨not_lt.1 c, d⟩).2
    · linarith [hηm.injective (hsame (habs (Ioo_subset_Ico_self (hB ⟨not_le.1 a', ht.2⟩)))
        (habs (Ioo_subset_Ico_self (hB ⟨not_le.1 d, hu.2⟩))) he)]
  · -- the image
    have hq' : Z.matching q' = Z.matching q := Z.matching_partner q
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨t, ht, rfl⟩
      simp only [hΓ]
      split_ifs with a c
      · exact linePoint_mem q (Ico_subset_Ico_right (by norm_num)
          (hrange hκm hκv.1 hκv.2 ⟨ht.1, a⟩))
      · exact (hout t ⟨not_lt.1 a, c⟩).1
      · exact hq' ▸ linePoint_mem q' (Ico_subset_Ico_right (by norm_num)
          (hrange hηm hηv.1 hηv.2 (t := 1 - t) ⟨by linarith [ht.2], by linarith⟩))
    by_cases hd : x ∈ H.endChart.symm '' ball 0 (1 / 2)
    · obtain ⟨z, hz, rfl⟩ := hd
      have hz' : z ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hz
      rcases (H.arc_rays _ _ hz').1 hx with rfl | ⟨p, hp, hzp⟩
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hΓ, hκv.1, linePoint]⟩
      have hn : ‖z‖ ∈ Ico (0 : ℝ) (1 / 2) := ⟨norm_nonneg z, mem_ball_zero_iff.1 hz⟩
      have hsol : ∀ {f : ℝ → ℝ}, Continuous f → f 0 = 0 → f (1 / 3) = 1 / 2 →
          ∃ t ∈ Ico (0 : ℝ) (1 / 3), f t = ‖z‖ := fun hf h0 h1 =>
        intermediate_value_Ico (by norm_num) hf.continuousOn (by rw [h0, h1]; exact hn)
      rcases Z.eq_or_eq_partner hp with rfl | rfl
      · obtain ⟨t, ht, e⟩ := hsol hκs.continuous hκv.1 hκv.2
        refine ⟨t, ⟨ht.1, by linarith [ht.2]⟩, ?_⟩
        simp only [hΓ, if_pos ht.2, e, linePoint, ← hzp]
      · obtain ⟨t, ht, e⟩ := hsol hηs.continuous hηv.1 hηv.2
        refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
        simp only [hΓ, if_neg (show ¬ 1 - t < 1 / 3 by linarith [ht.2]),
          if_neg (show ¬ 1 - t ≤ 2 / 3 by linarith [ht.2]), sub_sub_cancel, e, linePoint, q', ← hzp]
    · obtain ⟨u, hu, rfl⟩ := hb.image_eq.symm.subset ⟨hx, hd⟩
      refine ⟨(u + 1) / 3, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
      simp only [hΓ, if_neg (show ¬ (u + 1) / 3 < 1 / 3 by linarith [hu.1]),
        if_pos (show (u + 1) / 3 ≤ 2 / 3 by linarith [hu.2])]
      ring_nf
  · -- where it runs
    have hsrc : ∀ (p : Fin (4 * k)) {u : ℝ}, |u| < 1 / 2 →
        linePoint H p u ∈ H.endChart.source := fun p u hu =>
      H.endChart.map_target (line_mem_target p (hu.trans (by norm_num)))
    simp only [hΓ]
    split_ifs with a c
    · exact Or.inr (hsrc q (hκb ⟨ht.1, a⟩))
    · exact Or.inl (hout t ⟨not_lt.1 a, c⟩).1
    · exact Or.inr (hsrc q' (hηb ⟨by linarith [ht.2], by linarith⟩))
  · filter_upwards [hκ0, Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)] with t e ht
    simp only [hΓ, if_pos (show t < 1 / 3 from ht), e]
  · filter_upwards [((continuous_sub_left (1 : ℝ)).tendsto' (1 : ℝ) 0
      (by norm_num)).eventually hη0, Ioi_mem_nhds (by norm_num : (2 / 3 : ℝ) < 1)] with t e ht
    simp only [hΓ, if_neg (show ¬ t < 1 / 3 by linarith [show 2 / 3 < t from ht]),
      if_neg (not_le.2 (show 2 / 3 < t from ht)), e, q']

/-- **The loop of an arc of a system.** -/
theorem exists_systemLoop (A : AlphaSystem H) (q : Fin (4 * k)) {s : ℝ} (hs : 0 < s) :
    ∃ Γ : ℝ → H.Surface, ∃ ε > (0 : ℝ),
      (∀ t ∈ Ioo (-ε) (1 + ε), ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ Γ t ∧
        mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) Γ t ≠ 0 ∧ Γ t ∉ ⋃ i, range (A.2.alpha i)) ∧
      InjOn Γ (Ico 0 1) ∧ Γ '' Icc 0 1 = range (A.2.arc (Z.matching q)) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), Γ t = linePoint H q (s * t)) ∧
      ∀ᶠ t in 𝓝 (1 : ℝ), Γ t = linePoint H (Z.partner q) (s * (1 - t)) := by
  obtain ⟨⟨r, hr⟩, A⟩ := A
  obtain ⟨ρ, hρ, hρr, B', -, hB'⟩ :=
    exists_position hr (fun _ : Unit => A) ((BetaCurves.self H).shrink hr.2)
  obtain ⟨h, -⟩ := hB' ()
  set D := (A.shrink hρ.1 hρr).diagram B' hρ h
  obtain ⟨Γ, ε, hε, hreg, hinj, him, hwhere, h0, h1⟩ :=
    exists_arcLoop D q (div_pos hs hρ.1)
  have hline : ∀ (p : Fin (4 * k)) (u : ℝ),
      linePoint D p (s / ρ * u) = linePoint H p (s * u) := fun p u => by
    show (H.shrunkChart hρ.1.ne').symm _ = _
    rw [AnalyticBorderedDiagram.shrunkChart_symm_apply, linePoint, ← mul_assoc,
      ← Complex.ofReal_mul, ← mul_assoc, mul_div_cancel₀ s hρ.1.ne']
    rfl
  refine ⟨Γ, ε, hε, fun t ht => ⟨(hreg t ht).1, (hreg t ht).2, ?_⟩, hinj, him,
    h0.mono fun t e => e.trans (hline q t), h1.mono fun t e => e.trans (hline _ _)⟩
  intro hmem
  obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
  rcases hwhere t ht with h' | h'
  · exact disjoint_left.1 ((D.arc_spec.1 (Z.matching q)).2.2.2 i) h' hi
  · exact disjoint_left.1 (D.circle_spec.2.1 i).2 hi h'

/-- **The turn of a loop on the circle of its arc.**  It runs once from zero to one or minus
one. -/
theorem exists_turns (A : AlphaSystem H) {q : Fin (4 * k)} {Γ : ℝ → H.Surface}
    (hc : ContinuousOn Γ (Icc 0 1)) (hinj : InjOn Γ (Ico 0 1))
    (him : Γ '' Icc 0 1 = range (A.2.arc (Z.matching q))) (h0 : Γ 0 = H.puncture)
    (h1 : Γ 1 = H.puncture) :
    ∃ s : ℝ, |s| = 1 ∧ ∃ u : ℝ → ℝ, Continuous u ∧ u 0 = 0 ∧ u 1 = s ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        A.2.arc (Z.matching q) (Circle.exp (2 * π * u t)) = Γ t := by
  obtain ⟨hemb, harc1, -, -⟩ := A.2.arc_spec.1 (Z.matching q)
  set a := A.2.arc (Z.matching q)
  let e := hemb.toHomeomorph
  let c : ℝ → Circle := fun t => e.symm ⟨Γ (projIcc (0 : ℝ) 1 zero_le_one t),
    him.subset (mem_image_of_mem Γ (projIcc (0 : ℝ) 1 zero_le_one t).2)⟩
  have hΓc : Continuous fun t => Γ (projIcc (0 : ℝ) 1 zero_le_one t) :=
    hc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2
  have hcc : Continuous c := e.symm.continuous.comp (hΓc.subtype_mk _)
  have hac : ∀ t ∈ Icc (0 : ℝ) 1, a (c t) = Γ t := fun t ht => by
    show (e (e.symm _) : H.Surface) = _
    rw [e.apply_symm_apply]
    simp [projIcc_of_mem _ ht]
  have hends : c 0 = 1 ∧ c 1 = 1 :=
    ⟨hemb.injective ((hac 0 ⟨le_rfl, zero_le_one⟩).trans (h0.trans harc1.symm)),
      hemb.injective ((hac 1 ⟨zero_le_one, le_rfl⟩).trans (h1.trans harc1.symm))⟩
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨c, hcc⟩ : C(ℝ, Circle)) (0 : ℝ) (0 : ℝ) (by simp [hends.1])
  have hFe : ∀ t, Circle.exp (F t) = c t := fun t => congrFun hF t
  have hcinj : InjOn c (Ico 0 1) := fun x hx y hy h => hinj hx hy (by
    rw [← hac x (Ico_subset_Icc_self hx), ← hac y (Ico_subset_Icc_self hy), h])
  obtain ⟨n, hn⟩ : ∃ n : ℤ, F 1 = n * (2 * π) := by
    have := (hFe 1).trans hends.2
    rwa [Circle.exp_eq_one] at this
  have hFi : InjOn F (Ico 0 1) := fun x hx y hy h => hcinj hx hy (by rw [← hFe, ← hFe, h])
  -- strictly between the ends the circle is left
  have hne : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ m : ℤ, F t ≠ m * (2 * π) := fun t ht m h => by
    have := hcinj (Ioo_subset_Ico_self ht) ⟨le_rfl, one_pos⟩ (by
      rw [← hFe t, h, Circle.exp_int_mul_two_pi, hends.1])
    exact ht.1.ne' this
  have hone : ∀ σ : ℝ, |σ| = 1 → (∀ t ∈ Ioo (0 : ℝ) 1, 0 < σ * F t) → σ * F 1 = 2 * π := by
    intro σ hσ hpos
    have hg : Continuous fun t => σ * F t := continuous_const.mul F.continuous
    have hlt : ∀ t ∈ Ioo (0 : ℝ) 1, σ * F t < 2 * π := fun t ht => by
      by_contra hle
      obtain ⟨u, hu, hue⟩ := intermediate_value_Ioc ht.1.le hg.continuousOn
        (show 2 * π ∈ Ioc (σ * F 0) (σ * F t) by
          rw [hF0, mul_zero]; exact ⟨Real.two_pi_pos, not_lt.1 hle⟩)
      rcases abs_eq (zero_le_one : (0 : ℝ) ≤ 1) |>.1 hσ with rfl | rfl
      · exact hne u ⟨hu.1, hu.2.trans_lt ht.2⟩ 1 (by simpa using hue)
      · exact hne u ⟨hu.1, hu.2.trans_lt ht.2⟩ (-1) (by push_cast; linarith)
    have hle : σ * F 1 ∈ Icc 0 (2 * π) := by
      have hm : closure (Ioo (0 : ℝ) 1) ⊆ (fun t => σ * F t) ⁻¹' Icc 0 (2 * π) :=
        closure_minimal (fun t ht => ⟨(hpos t ht).le, (hlt t ht).le⟩) (isClosed_Icc.preimage hg)
      rw [closure_Ioo zero_ne_one] at hm
      exact hm ⟨zero_le_one, le_rfl⟩
    refine hle.2.antisymm (not_lt.1 fun h => ?_)
    -- otherwise the turn comes back and is not injective
    obtain ⟨m, hm⟩ : ∃ m : ℤ, σ * F 1 = m * (2 * π) := by
      rcases abs_eq (zero_le_one : (0 : ℝ) ≤ 1) |>.1 hσ with rfl | rfl
      exacts [⟨n, by rw [one_mul, hn]⟩, ⟨-n, by rw [hn]; push_cast; ring⟩]
    have hF1 : σ * F 1 = 0 := by
      rw [hm] at hle h ⊢
      have h1 : (0 : ℝ) ≤ m := nonneg_of_mul_nonneg_left hle.1 Real.two_pi_pos
      have h2 : (m : ℝ) < 1 := by nlinarith [Real.two_pi_pos]
      have h1' : 0 ≤ m := by exact_mod_cast h1
      have h2' : m < 1 := by exact_mod_cast h2
      rw [show m = 0 by omega, Int.cast_zero, zero_mul]
    have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    set v := σ * F (1 / 2) / 2
    have hv : 0 < v ∧ v < σ * F (1 / 2) := ⟨half_pos (hpos _ hhalf), half_lt_self (hpos _ hhalf)⟩
    obtain ⟨x, hx, hxe⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2) hg.continuousOn
      (show v ∈ Ioo (σ * F 0) (σ * F (1 / 2)) by rw [hF0, mul_zero]; exact hv)
    obtain ⟨y, hy, hye⟩ := intermediate_value_Ioo' (by norm_num : (1 / 2 : ℝ) ≤ 1) hg.continuousOn
      (show v ∈ Ioo (σ * F 1) (σ * F (1 / 2)) by rw [hF1]; exact hv)
    have hσ0 : σ ≠ 0 := fun e => by simp [e] at hσ
    have := hFi ⟨hx.1.le, by linarith [hx.2]⟩ ⟨by linarith [hy.1], hy.2⟩
      (mul_left_cancel₀ hσ0 (hxe.trans hye.symm))
    linarith [hx.2, hy.1]
  have hsign : (∀ t ∈ Ioo (0 : ℝ) 1, 0 < 1 * F t) ∨ ∀ t ∈ Ioo (0 : ℝ) 1, 0 < -1 * F t := by
    by_contra hh
    simp only [not_or, not_forall, not_lt] at hh
    obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := hh
    obtain ⟨z, hz, hz'⟩ := isPreconnected_Ioo.intermediate_value hx hy
      F.continuous.continuousOn (show (0 : ℝ) ∈ Icc (F x) (F y) from ⟨by linarith, by linarith⟩)
    exact hne z hz 0 (by simpa using hz')
  obtain ⟨σ, hσ, hσF⟩ : ∃ σ : ℝ, |σ| = 1 ∧ F 1 = σ * (2 * π) := by
    rcases hsign with h | h
    · exact ⟨1, abs_one, by linarith [hone 1 abs_one h]⟩
    · exact ⟨-1, by simp, by linarith [hone (-1) (by simp) h]⟩
  refine ⟨σ, hσ, fun t => F t / (2 * π), F.continuous.div_const _, by simp [hF0],
    by show F 1 / (2 * π) = σ; rw [hσF]; field_simp, fun t ht => ?_⟩
  rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hFe, hac t ht]

/-- A loop which starts along a ray gives the sense in which the arc starts by it. -/
theorem startsBy_of_turns {A : AlphaSystem H} {q : Fin (4 * k)} {Γ : ℝ → H.Surface} {c s : ℝ}
    (hc : 0 < c) (hs : |s| = 1) {u : ℝ → ℝ} (hu : Continuous u) (hu0 : u 0 = 0)
    (hinj : InjOn Γ (Ico 0 1))
    (hΓ : ∀ᶠ t in 𝓝 (0 : ℝ), Γ t = linePoint H q (c * t)) (hu1 : u 1 = s)
    (harc : ∀ t ∈ Icc (0 : ℝ) 1, A.2.arc (Z.matching q) (Circle.exp (2 * π * u t)) = Γ t) :
    StartsBy A q s := by
  obtain ⟨δ, hδ, hline⟩ := Metric.eventually_nhds_iff.1 hΓ
  set d := min (δ / 2) (min (1 / 2) (1 / (2 * c)))
  have hd : 0 < d := lt_min (half_pos hδ) (lt_min (by norm_num) (by positivity))
  have hd2 : d ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  -- before the first turn is over the parameter is only zero at zero
  have hnz : ∀ t ∈ Ioo (0 : ℝ) 1, u t ≠ 0 := fun t ht h => by
    have h1 := harc t (Ioo_subset_Icc_self ht)
    have h2 := harc 0 ⟨le_rfl, zero_le_one⟩
    rw [h] at h1
    rw [hu0] at h2
    exact ht.1.ne' (hinj (Ioo_subset_Ico_self ht) ⟨le_rfl, one_pos⟩ (h1.symm.trans h2))
  have hg : Continuous fun t => s * u t := continuous_const.mul hu
  have hss : s * s = 1 := by
    rw [← abs_mul_abs_self s, hs, one_mul]
  have hsd : 0 < s * u d := by
    by_contra hle
    obtain ⟨z, hz, hz'⟩ := intermediate_value_Icc (by linarith : d ≤ 1) hg.continuousOn
      (show (0 : ℝ) ∈ Icc (s * u d) (s * u 1) by
        rw [hu1, hss]; exact ⟨not_lt.1 hle, zero_le_one⟩)
    have hz1 : z < 1 := lt_of_le_of_ne hz.2 fun e => by simp [e, hu1, hss] at hz'
    exact hnz z ⟨hd.trans_le hz.1, hz1⟩
      (mul_left_cancel₀ (fun e : s = 0 => by rw [e] at hss; simp at hss)
        (hz'.trans (mul_zero s).symm))
  refine ⟨hs, mem_of_superset (Ioo_mem_nhdsGT hsd) fun t ht => ?_⟩
  obtain ⟨a, ha, hae⟩ := intermediate_value_Ioo hd.le hg.continuousOn
    (show t ∈ Ioo (s * u 0) (s * u d) by rwa [hu0, mul_zero])
  have ha1 : a ≤ 1 := by linarith [ha.2]
  refine ⟨c * a, ⟨mul_pos hc ha.1, ?_⟩, ?_⟩
  · have : a < 1 / (2 * c) := ha.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith
  · have hst : s * t = u a := by rw [← hae, ← mul_assoc, hss, one_mul]
    show A.2.arc _ (Circle.exp (2 * π * (s * t))) = _
    rw [hst, harc a ⟨ha.1.le, ha1⟩, hline]
    · rfl
    · rw [Real.dist_eq, sub_zero, abs_of_pos ha.1]
      linarith [ha.2.trans_le (min_le_left _ _)]

end FloerTheory.BorderedUniqueness.Baer

end
