/-
A band about a circle of points of one angle, with the smaller angles on one side.
-/
import Canon.Lemmas.FloerApplications.Signs.Tangency.Sublevels
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining
import Canon.Lemmas.FloerAnalysis.SURG.CircleLabel
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds

/-!
# Bands about level circles

A map of a surface to the circle, which is `1` on one embedded circle only and runs through `1`
along a curve, is below `1` on one side of this circle and above it on the other.

## Main results

* `FurtherProofs.ContactClass.exists_angleBand`: a band that shows the sides.
* `FurtherProofs.ContactClass.exists_interval_off_arc`: the angles off an arc of the circle.
-/

open Set Function Filter Topology
open FloerAnalysis.Isotopy (IsBand)
open scoped ContDiff Manifold Real

noncomputable section

namespace FurtherProofs.ContactClass

/-- A function without zeros does not change its sign. -/
theorem neg_of_ne_zero {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (h0 : ∀ r ∈ Icc (0 : ℝ) 1, f r ≠ 0) (h : f 0 < 0) : f 1 < 0 := by
  by_contra! h1
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc zero_le_one hf ⟨h.le, h1⟩
  exact h0 r hr hr0

/-- In the right half of the circle only `1` is real. -/
theorem eq_one_of_im_eq_zero {u : Circle} (h : 0 < (u : ℂ).re) (h0 : (u : ℂ).im = 0) : u = 1 := by
  have h1 := Circle.normSq_coe u
  rw [Complex.normSq_apply, h0] at h1
  refine Circle.ext (Complex.ext ?_ (by simpa using h0))
  rw [Circle.coe_one, Complex.one_re]
  nlinarith

/-- **Angles off an arc.**  Finitely many points of the circle off an arc have angles in one
interval, the angles of which are off the arc. -/
theorem exists_interval_off_arc {u : ℝ → Circle} {t₀ t₁ : ℝ} (h01 : t₀ ≤ t₁)
    (hu : ContinuousOn u (Icc t₀ t₁)) (hi : InjOn u (Icc t₀ t₁)) {ι : Type*} [Finite ι]
    {P : ι → Circle} (hP : ∀ i, P i ∉ u '' Icc t₀ t₁) :
    ∃ x₀ x₁ : ℝ, x₁ ≤ x₀ + 2 * π ∧ (∀ i, ∃ x ∈ Ioo x₀ x₁, Circle.exp x = P i) ∧
      ∀ x ∈ Icc x₀ x₁, Circle.exp x ∉ u '' Icc t₀ t₁ := by
  obtain ⟨H, hH, hHu⟩ := FloerAnalysis.Surgery.exists_continuous_exp_eq
    (φ := IccExtend h01 ((Icc t₀ t₁).domRestrict u)) (hu.domRestrict.Icc_extend' (h := h01))
  have hHe : ∀ t ∈ Icc t₀ t₁, Circle.exp (H t) = u t := fun t ht => by
    rw [hHu, IccExtend_of_mem _ _ ht]
    rfl
  obtain ⟨a, b, hab⟩ : ∃ a b, H '' Icc t₀ t₁ = Icc a b := ⟨_, _, hH.continuousOn.image_Icc h01⟩
  have hle : a ≤ b := by
    rw [← nonempty_Icc, ← hab]
    exact (nonempty_Icc.2 h01).image H
  have hlt : b < a + 2 * π := by
    by_contra! h1
    obtain ⟨t, ht, hta⟩ := hab.symm.subset (left_mem_Icc.2 hle)
    obtain ⟨t', ht', hta'⟩ := hab.symm.subset
      (show a + 2 * π ∈ Icc a b from ⟨by linarith [Real.two_pi_pos], h1⟩)
    have h2 : u t = u t' := by
      rw [← hHe t ht, ← hHe t' ht', hta, hta', Circle.periodic_exp]
    rw [hi ht ht' h2, hta'] at hta
    linarith [Real.two_pi_pos]
  have hx : ∀ i, ∃ x ∈ Ioo b (a + 2 * π), Circle.exp x = P i := fun i => by
    obtain ⟨y, hy⟩ := Circle.exp_surjective (P i)
    obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos y a
    have h1 : Circle.exp (y + m • (2 * π)) = P i := by
      rw [← hy]
      exact (Circle.periodic_exp.zsmul m) y
    refine ⟨_, ⟨?_, hm.2⟩, h1⟩
    by_contra! h2
    obtain ⟨t, ht, hty⟩ := hab.symm.subset ⟨hm.1, h2⟩
    exact hP i ⟨t, ht, by rw [← hHe t ht, hty, h1]⟩
  choose x hx hxP using hx
  obtain ⟨ε, hε, hε0⟩ : ∃ ε : ℝ, (∀ i, b + ε < x i ∧ x i < a + 2 * π - ε) ∧ 0 < ε := by
    refine (((eventually_all.2 fun i => ?_).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
    exact (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const
      (by simpa using (hx i).1)).and (ContinuousAt.eventually_lt continuousAt_const (by fun_prop)
        (by simpa using (hx i).2))
  refine ⟨b + ε, a + 2 * π - ε, by linarith, fun i => ⟨x i, hε i, hxP i⟩, fun y hy => ?_⟩
  rintro ⟨t, ht, hty⟩
  have h1 := hab.subset (mem_image_of_mem H ht)
  rw [← hHe t ht] at hty
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hty
  have h2 : m < 0 := by
    by_contra! h2
    have h3 : (0 : ℝ) ≤ m := by exact_mod_cast h2
    nlinarith [hy.1, h1.2, Real.two_pi_pos]
  have h3 : -1 < m := by
    by_contra! h3
    have h4 : (m : ℝ) ≤ -1 := by exact_mod_cast h3
    nlinarith [hy.2, h1.1, Real.two_pi_pos]
  omega

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- **The sides of a level circle.** -/
theorem exists_angleBand [RiemannSurface S] [SigmaCompactSpace S] {A : C(S, Circle)}
    {e : Circle → S} (he : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ e)
    (hA : ∀ p, A p = 1 ↔ p ∈ range e) {γ : ℝ → S} (hγ : Continuous γ)
    (hγA : ∀ s, A (γ s) = Circle.exp s) :
    ∃ L : ℝ × ℝ → S, IsBand L ∧ (∀ s, L (s, 0) = e (Circle.exp s)) ∧
      ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ p : ℝ × ℝ, |p.2| < δ → (0 < p.2 ↔ (A (L p) : ℂ).im < 0) := by
  obtain ⟨G, hG, hG0, -, -⟩ := FloerAnalysis.Isotopy.exists_isBand (n := Unit)
    (γ := fun _ θ => e (Circle.exp θ)) (fun _ => he.contMDiff.comp contMDiff_circleExp)
    (fun _ θ => congrArg e (Circle.periodic_exp θ)) (fun _ s => by
      have hf := FloerAnalysis.Diag.isCurveFamily_of_isSmoothEmbedding (fun _ : Fin 1 => he)
        fun i j hij => absurd (Subsingleton.elim i j) hij
      rw [FloerAnalysis.RegionIndex.curveVelocity_comp_exp (hf.contMDiff 0)]
      exact hf.velocity_ne_zero 0 _)
    (fun _ s t h => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (he.isEmbedding.injective h)
      exact ⟨m, by linarith⟩)
    (fun x y h => absurd (Subsingleton.elim x y) h) isClosed_empty fun _ => disjoint_empty _
  obtain ⟨L, hL, hL0⟩ : ∃ L : ℝ × ℝ → S, IsBand L ∧ ∀ s, L (s, 0) = e (Circle.exp s) :=
    ⟨G (), hG (), hG0 ()⟩
  have hA0 : ∀ s, A (L (s, 0)) = 1 := fun s => (hA _).2 ⟨_, (hL0 s).symm⟩
  have hcont : Continuous fun p => (A (L p) : ℂ) :=
    continuous_subtype_val.comp (A.continuous.comp hL.contMDiff.continuous)
  -- the angle is near `1` near the circle
  obtain ⟨δ, hδ, hre⟩ : ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ p : ℝ × ℝ, |p.2| < δ → 0 < (A (L p) : ℂ).re := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) (2 * π), 0 < (A (L (s, t)) : ℂ).re := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
      have h2 : Continuous fun z : ℝ × ℝ => (A (L (z.2, z.1)) : ℂ).re :=
        Complex.continuous_re.comp (hcont.comp (continuous_snd.prodMk continuous_fst))
      exact h2.continuousAt.eventually (lt_mem_nhds (by simp [hA0]))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨min r 1 / 2, ⟨half_pos (lt_min hr one_pos), ?_⟩, fun p hp => ?_⟩
    · linarith [min_le_right r 1]
    · obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos p.1 0
      have h2 := hball (y := p.2) (by
        rw [dist_zero_right, Real.norm_eq_abs]
        linarith [min_le_left r 1, lt_min hr one_pos]) _ ⟨hm.1, by linarith [hm.2]⟩
      rwa [zsmul_eq_mul, hL.periodic_int] at h2
  have hlt : ∀ {p : ℝ × ℝ}, |p.2| < δ → |p.2| < 1 := fun h => h.trans hδ.2
  have hne : ∀ p : ℝ × ℝ, |p.2| < δ → p.2 ≠ 0 → (A (L p) : ℂ).im ≠ 0 := fun p hp h0 h1 => by
    obtain ⟨u, hu⟩ := (hA _).1 (eq_one_of_im_eq_zero (hre p hp) h1)
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [← hL0] at hu
    exact h0 (hL.injective p (s, 0) (hlt hp) (by simp) hu.symm).1
  have hside : ∀ p q : ℝ × ℝ, |p.2| < δ → |q.2| < δ → 0 < p.2 * q.2 → (A (L p) : ℂ).im < 0 →
      (A (L q) : ℂ).im < 0 := fun p q hp hq hpq h => by
    have h1 := neg_of_ne_zero (f := fun r => (A (L (AffineMap.lineMap p q r)) : ℂ).im)
      (Complex.continuous_im.comp (hcont.comp (AffineMap.lineMap_continuous))).continuousOn
      (fun r hr => hne _ ?_ ?_) (by simpa using h)
    · simpa using h1
    · have h2 := (convex_ball (0 : ℝ) δ) (x := p.2) (by simpa using hp) (y := q.2)
        (by simpa using hq) (sub_nonneg.2 hr.2) hr.1 (sub_add_cancel 1 r)
      simpa [AffineMap.lineMap_apply_module] using h2
    · have h2 : (AffineMap.lineMap p q r : ℝ × ℝ).2 = (1 - r) * p.2 + r * q.2 := by
        simp [AffineMap.lineMap_apply_module]
      rw [h2]
      intro h3
      have h4 : (1 - r) * (p.2 * p.2) + r * (p.2 * q.2) = 0 := by linear_combination p.2 * h3
      have h5 : 0 < p.2 * p.2 := mul_self_pos.2 (left_ne_zero_of_mul hpq.ne')
      rcases hr.1.eq_or_lt with h6 | h6
      · rw [← h6] at h4
        linarith
      · linarith [mul_nonneg (sub_nonneg.2 hr.2) h5.le, mul_pos h6 hpq]
  -- both sides occur
  obtain ⟨p₀, p₁, hp₀, hp₁, h₀, h₁⟩ : ∃ p₀ p₁ : ℝ × ℝ, |p₀.2| < δ ∧ |p₁.2| < δ ∧
      (A (L p₀) : ℂ).im < 0 ∧ 0 < (A (L p₁) : ℂ).im := by
    obtain ⟨u, hu⟩ := (hA (γ 0)).1 (by rw [hγA, Circle.exp_zero])
    obtain ⟨s₀, rfl⟩ := Circle.exp_surjective u
    rw [← hL0] at hu
    have h1 : L '' {p | |p.2| < δ} ∈ 𝓝 (γ 0) := by
      rw [← hu, ← (hL.isLocalDiffeomorphAt (s₀, 0) (by simp)).map_nhds_eq']
      exact image_mem_map ((isOpen_lt (by fun_prop) continuous_const).mem_nhds
        (by simpa using hδ.1))
    have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ L '' {p | |p.2| < δ} ∧ γ (-s) ∈ L '' {p | |p.2| < δ} :=
      (hγ.continuousAt.eventually h1).and
        ((hγ.comp continuous_neg).continuousAt.eventually (by rwa [comp_apply, neg_zero]))
    obtain ⟨s, ⟨⟨⟨p₁, hp₁, h3⟩, p₀, hp₀, h4⟩, h5⟩, h6⟩ :=
      (((h2.and (gt_mem_nhds Real.pi_pos)).filter_mono nhdsWithin_le_nhds).and
        self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
    have h7 := Real.sin_pos_of_pos_of_lt_pi h6 h5
    refine ⟨p₀, p₁, hp₀, hp₁, ?_, ?_⟩
    · rw [h4, hγA, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      linarith
    · rwa [h3, hγA, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hzero : ∀ p : ℝ × ℝ, (A (L p) : ℂ).im ≠ 0 → p.2 ≠ 0 := fun p h h0 => h (by
    rw [show p = (p.1, 0) from Prod.ext rfl h0, hA0]
    simp)
  have hkey : ∀ p : ℝ × ℝ, |p.2| < δ → (0 < p₀.2 * p.2 ↔ (A (L p) : ℂ).im < 0) := fun p hp => by
    refine ⟨fun h => hside p₀ p hp₀ hp h h₀, fun h => ?_⟩
    by_contra! h1
    have h2 := hzero p₀ h₀.ne
    have h3 := hzero p₁ h₁.ne'
    have h4 := lt_of_le_of_ne h1 (mul_ne_zero h2 (hzero p h.ne))
    rcases (mul_ne_zero h2 h3).lt_or_gt with h5 | h5
    · refine (hside p p₁ hp hp₁ ?_ h).not_gt h₁
      have h6 : 0 < (p₀.2 * p₀.2) * (p.2 * p₁.2) := by
        have := mul_pos_of_neg_of_neg h4 h5
        linarith
      exact (pos_iff_pos_of_mul_pos h6).1 (mul_self_pos.2 h2)
    · exact (hside p₀ p₁ hp₀ hp₁ h5 h₀).not_gt h₁
  rcases (hzero p₀ h₀.ne).lt_or_gt with h2 | h2
  · refine ⟨L ∘ fun p => (p.1, -p.2), ?_, fun s => by simp [hL0], δ, hδ, fun p hp => ?_⟩
    · refine FarFloer.Signs.isBand_comp_strip hL (by fun_prop) (fun p hp => by simpa using hp)
        (fun _ => rfl) (fun _ _ => rfl) (fun _ => neg_injective) fun p _ => ?_
      have h3 : HasFDerivAt (fun p : ℝ × ℝ => (p.1, -p.2)) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (-ContinuousLinearMap.snd ℝ ℝ ℝ)) p := hasFDerivAt_fst.prodMk hasFDerivAt_snd.neg
      rw [h3.fderiv]
      exact (show Bijective fun q : ℝ × ℝ => (q.1, -q.2) from bijective_id.prodMap neg_bijective)
    · rw [comp_apply, ← hkey (p.1, -p.2) (by simpa using hp)]
      simp only
      rw [mul_neg, neg_pos]
      exact ⟨mul_neg_of_neg_of_pos h2, fun h => by nlinarith⟩
  · refine ⟨L, hL, hL0, δ, hδ, fun p hp => ?_⟩
    rw [← hkey p hp]
    exact (mul_pos_iff_of_pos_left h2).symm

end FurtherProofs.ContactClass
