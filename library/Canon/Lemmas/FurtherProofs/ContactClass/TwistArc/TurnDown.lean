/-
A strip of the plane turned down to a line.
-/
import Canon.Lemmas.Analysis.PlanePartials
import Canon.Lemmas.Analysis.ReparamGluing
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph

/-!
# Turning a strip down to a line

A strip of the plane crosses a parabola about the first axis downwards.  Under the parabola it is
turned so that it goes on to the second axis, straight down in the end.

## Main results

* `FurtherProofs.ContactClass.exists_turnDown`: the strip that goes on.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- A map of the plane that is smooth near a point and has independent partial derivatives there
is a local diffeomorphism there. -/
theorem isLocalDiffeomorphAt_of_partials {h : ℝ × ℝ → ℝ × ℝ} {s u : ℝ} {A B : ℝ × ℝ}
    (hh : ∀ᶠ p in 𝓝 (s, u), ContDiffAt ℝ ∞ h p) (hA : HasDerivAt (fun t => h (t, u)) A s)
    (hB : HasDerivAt (fun t => h (s, t)) B u) (hdet : A.1 * B.2 - A.2 * B.1 ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ h (s, u) := by
  have hd : DifferentiableAt ℝ h (s, u) := hh.self_of_nhds.differentiableAt (by simp)
  have hi := injective_fderiv_of_partials hd hA hB hdet
  exact Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective hh hd.hasFDerivAt
    ⟨hi, LinearMap.surjective_of_injective (f := (fderiv ℝ h (s, u)).toLinearMap) hi⟩

/-- **Turning down.**  A strip `G` that crosses at the time `s₁` a parabola downwards goes on to the
second axis, which it reaches at the time `1`, straight and at unit third speed. -/
theorem exists_turnDown {G : ℝ × ℝ → ℝ × ℝ} {C s₁ : ℝ} (hC : 0 ≤ C) (h1 : s₁ < 1)
    (hG : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ G (s₁, 0))
    (hneg : deriv (fun s => (G (s, 0)).1 + C * (G (s, 0)).2 ^ 2) s₁ < 0)
    (hpos : 0 < (G (s₁, 0)).1) :
    ∃ (H : ℝ × ℝ → ℝ × ℝ) (t c : ℝ), c ≠ 0 ∧ (∀ᶠ s in 𝓝 s₁, ∀ u, H (s, u) = G (s, u)) ∧
      (∀ᶠ s in 𝓝 1, ∀ u, H (s, u) = ((1 - s) / 3, t + c * u)) ∧
      (∀ s ∈ Icc s₁ 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ H (s, 0)) ∧
      StrictAnti (fun s => (H (s, 0)).1 + C * (H (s, 0)).2 ^ 2) ∧
      ∀ s ∈ Ico s₁ 1, 0 < (H (s, 0)).1 := by
  obtain ⟨Φ, hx, hΦ⟩ := id hG
  have hGs : ∀ p ∈ Φ.source, ContDiffAt ℝ ∞ G p := fun p hp =>
    (IsLocalDiffeomorphAt.contMDiffAt ⟨Φ, hp, hΦ⟩).contDiffAt
  let g : ℝ → ℝ × ℝ := fun s => G (s, 0)
  have hgs : ∀ s, (s, (0 : ℝ)) ∈ Φ.source → ContDiffAt ℝ ∞ g s := fun s hs =>
    (hGs _ hs).comp s (contDiffAt_id.prodMk contDiffAt_const)
  have hline : Continuous fun s : ℝ => ((s, 0) : ℝ × ℝ) := by fun_prop
  have hnear : ∀ᶠ s in 𝓝 s₁, (s, (0 : ℝ)) ∈ Φ.source :=
    hline.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds hx)
  set y₁ := (g s₁).2 with hy₁
  -- the height of the middle above the parabolas
  obtain ⟨Λ, hΛ, hΛd, hΛ₀, hΛ₁⟩ := MonotoneInterpolation.exists_contDiff_deriv_neg_between h1
    (ψ₀ := fun s => (g s).1 + C * (g s).2 ^ 2) (ψ₁ := fun s => C * y₁ ^ 2 + (1 - s) / 3)
    (hnear.mono fun s hs => (contDiffAt_fst.comp s (hgs s hs)).add
      (contDiffAt_const.mul ((contDiffAt_snd.comp s (hgs s hs)).pow 2)))
    (Eventually.of_forall fun s => by fun_prop)
    (by
      have : 0 < (g s₁).1 := hpos
      rw [← hy₁]
      exact lt_add_of_pos_of_le hpos (add_le_of_le_of_nonpos le_rfl (by norm_num))) hneg
    (by
      have : HasDerivAt (fun s : ℝ => C * y₁ ^ 2 + (1 - s) / 3) (-1 / 3) 1 :=
        (((hasDerivAt_id (1 : ℝ)).const_sub 1).div_const 3).const_add _
      rw [this.deriv]
      norm_num)
  -- the partial derivatives along the middle
  let B : ℝ → ℝ × ℝ := fun s => fderiv ℝ G (s, 0) (0, 1)
  let D : ℝ → ℝ := fun s => (deriv g s).1 * (B s).2 - (deriv g s).2 * (B s).1
  have hA : ∀ s, (s, (0 : ℝ)) ∈ Φ.source → fderiv ℝ G (s, 0) (1, 0) = deriv g s := fun s hs =>
    fderiv_apply_one_zero ((hGs _ hs).differentiableAt (by simp))
      ((hgs s hs).differentiableAt (by simp)).hasDerivAt
  have hD0 : D s₁ ≠ 0 := by
    intro h0
    have hi : Injective (fderiv ℝ G (s₁, 0)) := by
      have h : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) G (s₁, 0)) :=
        (hG.mfderivToContinuousLinearEquiv (by simp)).injective
      rw [mfderiv_eq_fderiv] at h
      exact h
    have hL : ∀ a c : ℝ, a * (deriv g s₁).1 + c * (B s₁).1 = 0 →
        a * (deriv g s₁).2 + c * (B s₁).2 = 0 → a = 0 ∧ c = 0 := fun a c h1 h2 => by
      refine Prod.ext_iff.1 (hi (a₁ := (a, c)) (a₂ := 0) ?_)
      rw [map_zero, show ((a, c) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + c • ((0 : ℝ), (1 : ℝ)) by
        simp, map_add, map_smul, map_smul, hA s₁ hx]
      exact Prod.ext (by simpa using h1) (by simpa using h2)
    have h2 := hL (B s₁).2 (-(deriv g s₁).2) (by simp only [D] at h0; linarith) (by ring)
    have h3 := hL (B s₁).1 (-(deriv g s₁).1) (by ring) (by simp only [D] at h0; linarith)
    exact one_ne_zero (hL 1 0 (by linarith [h3.2]) (by linarith [h2.2])).1
  have hDc : ContinuousAt D s₁ := by
    have h1 : ContinuousAt (fun s => fderiv ℝ G (s, 0)) s₁ :=
      ContinuousAt.comp (f := fun s : ℝ => ((s, 0) : ℝ × ℝ))
        ((hGs _ hx).fderiv_right (m := 0) (by simp)).continuousAt hline.continuousAt
    have h2 : ContinuousAt (deriv g) s₁ :=
      (((hgs _ hx).fderiv_right (m := 0) (by simp)).continuousAt).clm_apply continuousAt_const
    have h3 : ContinuousAt B s₁ := h1.clm_apply continuousAt_const
    exact (h2.fst.mul h3.snd).sub (h2.snd.mul h3.fst)
  obtain ⟨b, hb, hb1, hnb⟩ : ∃ b > 0, s₁ + 6 * b < 1 ∧ ∀ s, |s - s₁| < 6 * b →
      (s, (0 : ℝ)) ∈ Φ.source ∧ Λ s = (g s).1 + C * (g s).2 ^ 2 ∧ 0 < (g s).1 ∧
        C * y₁ ^ 2 < Λ s ∧ 0 < D s₁ * D s := by
    have h2 : ∀ᶠ s in 𝓝 s₁, 0 < (g s).1 :=
      (hgs _ hx).continuousAt.fst.eventually (lt_mem_nhds hpos)
    have h3 : ∀ᶠ s in 𝓝 s₁, C * y₁ ^ 2 < Λ s := by
      refine hΛ.continuous.continuousAt.eventually (lt_mem_nhds ?_)
      rw [hΛ₀.eq_of_nhds]
      have : 0 < (g s₁).1 := hpos
      rw [← hy₁]
      exact lt_add_of_pos_left _ hpos
    have h4 : ∀ᶠ s in 𝓝 s₁, 0 < D s₁ * D s :=
      (continuousAt_const.mul hDc).eventually (lt_mem_nhds (mul_self_pos.2 hD0))
    obtain ⟨e, he, h⟩ := Metric.eventually_nhds_iff.1
      (hnear.and (hΛ₀.and (h2.and (h3.and h4))))
    refine ⟨min (e / 6) ((1 - s₁) / 12), lt_min (div_pos he (by norm_num))
        (div_pos (sub_pos.2 h1) (by norm_num)), ?_, fun s hs => ?_⟩
    · linarith [min_le_right (e / 6) ((1 - s₁) / 12)]
    · exact h (by rw [Real.dist_eq]; linarith [min_le_left (e / 6) ((1 - s₁) / 12)])
  let η₁ := SmoothReparam.step (s₁ + b) (s₁ + 2 * b)
  let η₂ := SmoothReparam.step (s₁ + 3 * b) (s₁ + 4 * b)
  let Y : ℝ → ℝ := fun s => (g s).2 + η₂ s * (y₁ - (g s).2)
  let q : ℝ → ℝ × ℝ := fun s => (Λ s - C * Y s ^ 2, Y s)
  let H : ℝ × ℝ → ℝ × ℝ := fun p => q p.1 + (1 - η₁ p.1) • (G p - g p.1) +
    (η₁ p.1 * D s₁ * p.2) • (-(deriv q p.1).2, (deriv q p.1).1)
  have hH0 : ∀ s, H (s, 0) = q s := fun s => by simp [H, g]
  have hqY : ∀ s, (q s).1 + C * (q s).2 ^ 2 = Λ s := fun s => by simp [q]
  -- the middle before and after the second switch
  have hq₀ : ∀ s, |s - s₁| < 6 * b → s ≤ s₁ + 3 * b → q s = g s := fun s hs hs' => by
    have : η₂ s = 0 := SmoothReparam.step_of_le
        (add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_right (by norm_num) hb)) hs'
    refine Prod.ext ?_ ?_ <;> simp [q, Y, this, (hnb s hs).2.1]
  have hY₁ : ∀ s, s₁ + 4 * b ≤ s → Y s = y₁ := fun s hs => by
    have : η₂ s = 1 := SmoothReparam.step_of_ge
        (add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_right (by norm_num) hb)) hs
    simp [Y, this]
  have hqs : ∀ s, s₁ - 6 * b < s → ContDiffAt ℝ ∞ q s := by
    intro s hs
    have hY : ContDiffAt ℝ ∞ Y s := by
      rcases lt_or_ge s (s₁ + 6 * b) with h | h
      · have hg := contDiffAt_snd.comp s
          (hgs s (hnb s (abs_lt.2 ⟨lt_sub_iff_add_lt'.2 hs, sub_lt_iff_lt_add'.2 h⟩)).1)
        exact hg.add ((SmoothReparam.contDiff_step _ _).contDiffAt.mul (contDiffAt_const.sub hg))
      · refine (contDiffAt_const (c := y₁)).congr_of_eventuallyEq ?_
        filter_upwards [lt_mem_nhds (by linarith : s₁ + 4 * b < s)] with r hr using hY₁ r hr.le
    exact (hΛ.contDiffAt.sub (contDiffAt_const.mul (hY.pow 2))).prodMk hY
  have hdq : ∀ s, s₁ - 6 * b < s → ContDiffAt ℝ ∞ (deriv q) s := fun s hs =>
    ((hqs s hs).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  refine ⟨H, y₁, -(D s₁ / 3), by simpa using hD0, ?_, ?_, fun s hs => ?_, ?_, fun s hs => ?_⟩
  · filter_upwards [Metric.ball_mem_nhds s₁ hb] with s hs u
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have h2 : η₁ s = 0 := SmoothReparam.step_of_le
        (add_lt_add_of_le_of_lt le_rfl (lt_mul_of_one_lt_left hb one_lt_two))
        (sub_le_iff_le_add'.1 (abs_lt.1 hs).2.le)
    simp [H, h2, hq₀ s (hs.trans_le (le_mul_of_one_le_left hb.le (by norm_num)))
        (by linarith [(abs_lt.1 hs).2])]
  · have hev : ∀ᶠ s in 𝓝 1, q s = ((1 - s) / 3, y₁) := by
      filter_upwards [hΛ₁, lt_mem_nhds (by linarith : s₁ + 4 * b < 1)] with s hs hs'
      simp [q, hY₁ s hs'.le, hs]
    filter_upwards [hev.eventually_nhds, lt_mem_nhds (by linarith : s₁ + 4 * b < 1)] with s hs hs' u
    have h2 : η₁ s = 1 := SmoothReparam.step_of_ge
        (add_lt_add_of_le_of_lt le_rfl (lt_mul_of_one_lt_left hb one_lt_two)) (by linarith)
    have h3 : deriv q s = (-1 / 3, 0) := by
      rw [EventuallyEq.deriv_eq hs]
      exact ((((hasDerivAt_id s).const_sub 1).div_const 3).prodMk (hasDerivAt_const s y₁)).deriv
    refine Prod.ext ?_ ?_ <;> simp [H, h2, h3, hs.self_of_nhds]
    ring
  · have hs6 : s₁ - 6 * b < s := sub_lt_iff_lt_add.2
      (lt_add_of_le_of_pos hs.1 (mul_pos (by norm_num) hb))
    have hη₁ : ContDiff ℝ ∞ η₁ := SmoothReparam.contDiff_step _ _
    have hM : (∀ᶠ p : ℝ × ℝ in 𝓝 (s, (0 : ℝ)),
        ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (1 - η₁ p.1) • (G p - g p.1)) p) ∧
        HasDerivAt (fun u => (1 - η₁ s) • (G (s, u) - g s)) ((1 - η₁ s) • B s) 0 := by
      rcases lt_or_ge s (s₁ + 6 * b) with h | h
      · have hsΦ := (hnb s (abs_lt.2 ⟨lt_sub_iff_add_lt'.2 hs6, sub_lt_iff_lt_add'.2 h⟩)).1
        refine ⟨?_, ?_⟩
        · have hc : Continuous fun p : ℝ × ℝ => (p.1, (0 : ℝ)) := by fun_prop
          filter_upwards [Φ.open_source.mem_nhds hsΦ,
            hc.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds hsΦ)] with p hp hp'
          exact (contDiffAt_const.sub (hη₁.contDiffAt.comp p contDiffAt_fst)).smul
            ((hGs p hp).sub ((hgs p.1 hp').comp p contDiffAt_fst))
        · exact ((((hGs _ hsΦ).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
            ((hasDerivAt_const 0 s).prodMk (hasDerivAt_id 0))).sub_const (g s)).const_smul
              (1 - η₁ s)
      · have h1 : ∀ r, s₁ + 2 * b ≤ r → 1 - η₁ r = 0 := fun r hr => by
          rw [sub_eq_zero]
          exact (SmoothReparam.step_of_ge
              (add_lt_add_of_le_of_lt le_rfl (lt_mul_of_one_lt_left hb one_lt_two)) hr).symm
        refine ⟨?_, ?_⟩
        · have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, (0 : ℝ)),
              (1 - η₁ p.1) • (G p - g p.1) = 0 := by
            filter_upwards [continuousAt_fst.eventually
              (lt_mem_nhds (by linarith : s₁ + 2 * b < (s, (0 : ℝ)).1))] with p hp
            rw [h1 p.1 hp.le, zero_smul]
          filter_upwards [hev.eventually_nhds] with p hp
          exact contDiffAt_const.congr_of_eventuallyEq hp
        · simp only [h1 s (by linarith), zero_smul]
          exact hasDerivAt_const _ _
    refine isLocalDiffeomorphAt_of_partials (A := deriv q s) (B := (1 - η₁ s) • B s +
      (η₁ s * D s₁) • (-(deriv q s).2, (deriv q s).1)) ?_ ?_ ?_ ?_
    · have hf : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, (0 : ℝ)), s₁ - 6 * b < p.1 :=
        continuousAt_fst.eventually (lt_mem_nhds hs6)
      filter_upwards [hM.1, hf] with p hp hp'
      have h2 := (hdq p.1 hp').comp p contDiffAt_fst
      exact (((hqs p.1 hp').comp p contDiffAt_fst).add hp).add
        ((((hη₁.contDiffAt.comp p contDiffAt_fst).mul contDiffAt_const).mul contDiffAt_snd).smul
          ((contDiffAt_snd.comp p h2).neg.prodMk (contDiffAt_fst.comp p h2)))
    · simp only [hH0]
      exact ((hqs s hs6).differentiableAt (by simp)).hasDerivAt
    · have h2 : HasDerivAt (fun u : ℝ => (η₁ s * D s₁ * u) • (-(deriv q s).2, (deriv q s).1))
          ((η₁ s * D s₁) • (-(deriv q s).2, (deriv q s).1)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (η₁ s * D s₁)).smul_const
          (-(deriv q s).2, (deriv q s).1)
      exact (hM.2.const_add (q s)).add h2
    · set A := deriv q s with hAs
      have hA0 : 0 < A.1 ^ 2 + A.2 ^ 2 := by
        have h2 : HasDerivAt q A s := ((hqs s hs6).differentiableAt (by simp)).hasDerivAt
        have h3 : HasDerivAt Λ (A.1 + C * (2 * (q s).2 * A.2)) s := by
          have h5 : HasDerivAt (fun r => (q r).1) A.1 s :=
            (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h2
          have h6 : HasDerivAt (fun r => (q r).2) A.2 s :=
            (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h2
          have h7 := h5.add ((h6.pow 2).const_mul C)
          simpa [hqY, Pi.pow_def, Pi.add_def] using h7
        have h4 := hΛd s
        rw [h3.deriv] at h4
        by_contra! h5
        have h6 : A.1 = 0 := by nlinarith [sq_nonneg A.1, sq_nonneg A.2]
        have h7 : A.2 = 0 := by nlinarith [sq_nonneg A.1, sq_nonneg A.2]
        rw [h6, h7] at h4
        simp at h4
      have he : A.1 * ((1 - η₁ s) • B s + (η₁ s * D s₁) • (-A.2, A.1)).2 -
          A.2 * ((1 - η₁ s) • B s + (η₁ s * D s₁) • (-A.2, A.1)).1 =
          (1 - η₁ s) * (A.1 * (B s).2 - A.2 * (B s).1) +
            η₁ s * D s₁ * (A.1 ^ 2 + A.2 ^ 2) := by
        simp
        ring
      rw [he]
      have h0 : 0 ≤ η₁ s := SmoothReparam.step_nonneg _ _ _
      rcases lt_or_ge s (s₁ + 3 * b) with h | h
      · have hsb : |s - s₁| < 6 * b := abs_lt.2 ⟨lt_sub_iff_add_lt'.2 hs6, by linarith⟩
        have h2 : A = deriv g s := by
          refine EventuallyEq.deriv_eq ?_
          filter_upwards [lt_mem_nhds hs6, gt_mem_nhds h] with r hr hr'
          exact hq₀ r (abs_lt.2 ⟨lt_sub_iff_add_lt'.2 hr, by linarith⟩) hr'.le
        have h3 : 0 < D s₁ * (A.1 * (B s).2 - A.2 * (B s).1) := h2 ▸ (hnb s hsb).2.2.2.2
        have h4 : η₁ s ≤ 1 := SmoothReparam.step_le_one _ _ _
        intro h5
        have h6 := congrArg (D s₁ * ·) h5
        simp only [mul_zero] at h6
        rcases h0.eq_or_lt with h7 | h7
        · rw [← h7] at h6
          linarith
        · have h8 : 0 < D s₁ ^ 2 * (A.1 ^ 2 + A.2 ^ 2) := mul_pos (by positivity) hA0
          nlinarith [mul_nonneg (sub_nonneg.2 h4) h3.le, mul_pos h7 h8]
      · have h2 : η₁ s = 1 := SmoothReparam.step_of_ge
          (add_lt_add_of_le_of_lt le_rfl (lt_mul_of_one_lt_left hb one_lt_two))
          ((add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) hb.le)).trans h)
        rw [h2, sub_self, zero_mul, zero_add, one_mul]
        exact mul_ne_zero hD0 hA0.ne'
  · simp only [hH0, hqY]
    exact strictAnti_of_deriv_neg hΛd
  · rw [hH0]
    rcases le_or_gt (s₁ + 4 * b) s with h | h
    · have h2 : Λ 1 < Λ s := strictAnti_of_deriv_neg hΛd hs.2
      rw [hΛ₁.eq_of_nhds] at h2
      simp only [q, hY₁ s h]
      exact sub_pos.2 ((le_add_of_nonneg_right (by norm_num)).trans_lt h2)
    · obtain ⟨-, h2, h3, h4, -⟩ := hnb s (abs_lt.2 ⟨by linarith [hs.1], by linarith⟩)
      have h5 : 0 ≤ η₂ s := SmoothReparam.step_nonneg _ _ _
      have h6 : η₂ s ≤ 1 := SmoothReparam.step_le_one _ _ _
      have h7 : (q s).1 = (1 - η₂ s) * (g s).1 + η₂ s * (Λ s - C * y₁ ^ 2) +
          C * (η₂ s * (1 - η₂ s) * ((g s).2 - y₁) ^ 2) := by
        simp only [q, Y, h2]
        ring
      have h8 : 0 ≤ C * (η₂ s * (1 - η₂ s) * ((g s).2 - y₁) ^ 2) :=
        mul_nonneg hC (mul_nonneg (mul_nonneg h5 (sub_nonneg.2 h6)) (sq_nonneg _))
      rw [h7]
      rcases h5.eq_or_lt with h9 | h9
      · rw [← h9] at h8 ⊢
        linarith
      · linarith [mul_pos h9 (sub_pos.2 h4), mul_nonneg (sub_nonneg.2 h6) h3.le]

end FurtherProofs.ContactClass

end
