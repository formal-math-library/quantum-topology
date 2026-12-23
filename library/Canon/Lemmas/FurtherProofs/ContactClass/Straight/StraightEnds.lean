/-
Arcs of a page with straight ends.
-/
import Canon.Lemmas.FloerApplications.Contact.PageTurn
import Canon.Lemmas.Manifold.CurveCrossings
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Arcs of a page with straight ends

An arc of a page of an open book may reach the binding in any way.  Here it is changed near its
ends, such that there it runs along a radius of a tube about the binding.  In the coordinates of
the tube the distance from the core falls to zero; after a first passage of a small value with
negative speed it is blended with a linear function, so that it goes on falling and the new arc
meets neither itself nor the old one.

## Main definitions

* `FurtherProofs.ContactClass.IsPageArc`: embedded arcs in a closed page.

## Main results

* `FurtherProofs.ContactClass.exists_linear_end`: a smooth fall to zero made linear.
* `FurtherProofs.ContactClass.IsPageArc.exists_straight_ends`: arcs with straight ends.
-/

open Set Function Filter Metric FarFloer.Contact
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

/-- A function that falls to zero passes a small value for the first time with positive speed. -/
theorem exists_first_fall {r : ℝ → ℝ} {s₀ ρ : ℝ} (hs₀ : s₀ < 1) (hρ : 0 < ρ)
    (hr : DifferentiableOn ℝ r (Ioo s₀ 1)) (hrc : ContinuousOn r (Icc s₀ 1)) (h0 : 0 < r s₀)
    (h1 : r 1 = 0) :
    ∃ s₁ ∈ Ioo s₀ 1, (∀ s ∈ Ico s₀ s₁, r s₁ < r s) ∧ r s₁ < ρ ∧ deriv r s₁ < 0 := by
  obtain ⟨A, hA, hAρ⟩ := exists_between (lt_min h0 hρ)
  obtain ⟨κ, hκ, hκ'⟩ : ∃ κ > 0, κ * (1 - s₀) < A := by
    refine ⟨A / (2 * (1 - s₀)), div_pos hA (mul_pos zero_lt_two (sub_pos.2 hs₀)), ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (mul_pos zero_lt_two (sub_pos.2 hs₀))]
    exact mul_lt_mul_of_pos_left (lt_mul_of_one_lt_left (sub_pos.2 hs₀) one_lt_two) hA
  -- the first time below a falling line
  let S := {s ∈ Icc s₀ 1 | r s + κ * (s - s₀) ≤ A}
  have hS : IsClosed S :=
    (hrc.add (by fun_prop)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  obtain ⟨s₁, ⟨hs₁, hl⟩, hmin⟩ : ∃ s₁, IsLeast S s₁ :=
    (isCompact_Icc.of_isClosed_subset hS fun s hs => hs.1).exists_isLeast
      ⟨1, ⟨hs₀.le, le_rfl⟩, add_le_of_nonpos_of_le h1.le hκ'.le⟩
  have hlt : ∀ s ∈ Ico s₀ s₁, A < r s + κ * (s - s₀) := fun s hs => by
    by_contra! h
    exact hs.2.not_ge (hmin ⟨⟨hs.1, hs.2.le.trans hs₁.2⟩, h⟩)
  have h2 : s₀ < s₁ := hs₁.1.lt_of_ne fun h => by
    subst h
    linarith [hAρ.trans_le (min_le_left _ _)]
  have h3 : s₁ < 1 := hs₁.2.lt_of_ne fun h => by
    subst h
    have h4 : ContinuousWithinAt (fun s => r s + κ * (s - s₀)) (Iio 1) 1 :=
      ((hrc 1 ⟨hs₀.le, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT hs₀)).add (by fun_prop)
    have h5 := ge_of_tendsto h4 (mem_of_superset (Ico_mem_nhdsLT hs₀) fun s hs => (hlt s hs).le)
    exact hκ'.not_ge (h5.trans (add_le_of_nonpos_of_le h1.le le_rfl))
  have h4 : ∀ s ∈ Ico s₀ s₁, κ * (s₁ - s) < r s - r s₁ := fun s hs => by
    linarith [hlt s hs]
  refine ⟨s₁, ⟨h2, h3⟩, fun s hs => by
    nlinarith [h4 s hs, mul_pos hκ (sub_pos.2 hs.2)], ?_, ?_⟩
  · nlinarith [hAρ.trans_le (min_le_right _ _), mul_pos hκ (sub_pos.2 h2)]
  · have h5 := (hasDerivAt_iff_tendsto_slope_left_right.1
      (hr.differentiableAt (Ioo_mem_nhds h2 h3)).hasDerivAt).1
    have h6 := le_of_tendsto h5 (b := -κ) (mem_of_superset (Ico_mem_nhdsLT h2) fun s hs => ?_)
    · exact h6.trans_lt (neg_lt_zero.2 hκ)
    · show slope r s₁ s ≤ -κ
      rw [slope_def_field, div_le_iff_of_neg (sub_neg.2 hs.2)]
      linarith [h4 s hs]

/-- **A smooth fall to zero made linear.**  After a point `s₁` the functions `t` and `r` are
changed to `τ` and `R`, such that `R` goes on falling and is linear at the end, where `τ` is
constant. -/
theorem exists_linear_end {t r : ℝ → ℝ} {s₀ ρ : ℝ} (t₁ : ℝ) (hs₀ : s₀ < 1) (hρ : 0 < ρ)
    (ht : ContDiffOn ℝ ∞ t (Ioo s₀ 1)) (hr : ContDiffOn ℝ ∞ r (Ioo s₀ 1))
    (hrc : ContinuousOn r (Icc s₀ 1)) (hpos : ∀ s ∈ Ico s₀ 1, 0 < r s) (h1 : r 1 = 0) :
    ∃ (s₁ δ k : ℝ) (τ R : ℝ → ℝ), s₁ ∈ Ioo s₀ 1 ∧ 0 < δ ∧ k ∈ Ioc (0 : ℝ) 1 ∧
      ContDiffOn ℝ ∞ τ (Ioo s₀ 1) ∧ ContDiffOn ℝ ∞ R (Ioo s₀ 1) ∧
      (∀ s ≤ s₁, τ s = t s ∧ R s = r s) ∧ (∀ s ∈ Ico s₀ s₁, r s₁ < r s) ∧ r s₁ < ρ ∧
      (∀ s ∈ Ico s₁ 1, deriv R s < 0) ∧ (∀ s, 1 - δ ≤ s → τ s = t₁ ∧ R s = k * (1 - s)) ∧
      ∀ s, τ s ∈ segment ℝ t₁ (t s) := by
  obtain ⟨s₁, hs₁, hfirst, hrρ, hd⟩ :=
    exists_first_fall hs₀ hρ (hr.differentiableOn (by simp)) hrc (hpos s₀ ⟨le_rfl, hs₀⟩) h1
  -- the speed is negative for some time
  have hdc : ContinuousOn (deriv r) (Ioo s₀ 1) :=
    hr.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)
  obtain ⟨e, he, he1, hde⟩ : ∃ e > 0, s₁ + e < 1 ∧ ∀ s ∈ Icc s₁ (s₁ + e), deriv r s < 0 := by
    have h2 := ((hdc.continuousAt (Ioo_mem_nhds hs₁.1 hs₁.2)).eventually_lt_const hd).and
      (Iio_mem_nhds hs₁.2)
    obtain ⟨e, he, h3⟩ := Metric.eventually_nhds_iff.1 h2
    have h4 : ∀ s ∈ Icc s₁ (s₁ + e / 2), dist s s₁ < e := fun s hs => by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs.1)]
      linarith [hs.2]
    exact ⟨e / 2, half_pos he, (h3 (h4 _ ⟨by linarith, le_rfl⟩)).2, fun s hs => (h3 (h4 s hs)).1⟩
  have hsub : Icc s₁ (s₁ + e) ⊆ Ioo s₀ 1 := fun s hs => ⟨hs₁.1.trans_le hs.1, hs.2.trans_lt he1⟩
  obtain ⟨m, hm, hmr⟩ : ∃ m > 0, ∀ s ∈ Icc s₁ (s₁ + e), m ≤ r s := by
    obtain ⟨s, hs, hs'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2
        (le_add_of_nonneg_right he.le))
      (hrc.mono (hsub.trans Ioo_subset_Icc_self))
    exact ⟨r s, hpos s (Ioo_subset_Ico_self (hsub hs)), hs'⟩
  obtain ⟨k, hk, hk1, hkr⟩ : ∃ k > 0, k ≤ 1 ∧ ∀ s ∈ Icc s₁ (s₁ + e), k * (1 - s) ≤ r s := by
    have h2 : 0 < 1 - s₁ := sub_pos.2 hs₁.2
    refine ⟨min 1 (m / (1 - s₁)), lt_min one_pos (div_pos hm h2), min_le_left _ _,
      fun s hs => le_trans ?_ (hmr s hs)⟩
    calc min 1 (m / (1 - s₁)) * (1 - s) ≤ m / (1 - s₁) * (1 - s₁) :=
          mul_le_mul (min_le_right _ _) (sub_le_sub (by norm_num) hs.1)
              (sub_nonneg.2 (hsub hs).2.le)
            (div_pos hm h2).le
      _ = m := div_mul_cancel₀ _ h2.ne'
  -- the blending
  let χ : ℝ → ℝ := fun s => Real.smoothTransition ((s₁ + e - s) / e)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hχa : Antitone χ := fun s s' h => Real.smoothTransition.monotone (by gcongr)
  have hχ1 : ∀ s ≤ s₁, χ s = 1 := fun s hs => Real.smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ he]
    linarith)
  have hχ0 : ∀ s, s₁ + e ≤ s → χ s = 0 := fun s hs => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hs) he.le)
  have hχ₀ : ∀ s, 0 ≤ χ s := fun s => Real.smoothTransition.nonneg _
  have hχ₁ : ∀ s, χ s ≤ 1 := fun s => Real.smoothTransition.le_one _
  refine ⟨s₁, 1 - (s₁ + e), k, fun s => (1 - χ s) * t₁ + χ s * t s,
    fun s => (1 - χ s) * (k * (1 - s)) + χ s * r s, hs₁, sub_pos.2 he1, ⟨hk, hk1⟩, ?_, ?_,
    fun s hs => ?_, hfirst, hrρ, fun s hs => ?_, fun s hs => ?_, fun s => ?_⟩
  · exact ((contDiff_const.sub hχ).mul contDiff_const).contDiffOn.add (hχ.contDiffOn.mul ht)
  · exact ((contDiff_const.sub hχ).mul (by fun_prop)).contDiffOn.add (hχ.contDiffOn.mul hr)
  · simp [hχ1 s hs]
  · have hχd : HasDerivAt χ (deriv χ s) s := (hχ.differentiable (by simp) s).hasDerivAt
    have hχd0 : deriv χ s ≤ 0 := hχa.deriv_nonpos
    have hrd : HasDerivAt r (deriv r s) s := ((hr.differentiableOn (by simp)).differentiableAt
      (Ioo_mem_nhds (hs₁.1.trans_le hs.1) hs.2)).hasDerivAt
    have h2 : HasDerivAt (fun s => (1 - χ s) * (k * (1 - s)) + χ s * r s)
        (deriv χ s * (r s - k * (1 - s)) + ((1 - χ s) * -k + χ s * deriv r s)) s :=
      (((hχd.const_sub 1).mul (((hasDerivAt_id s).const_sub 1).const_mul k)).add
        (hχd.mul hrd)).congr_deriv (by simp only [id]; ring)
    rw [h2.deriv]
    rcases le_or_gt s (s₁ + e) with h3 | h3
    · have h4 := mul_nonpos_of_nonpos_of_nonneg hχd0 (sub_nonneg.2 (hkr s ⟨hs.1, h3⟩))
      have h5 := hde s ⟨hs.1, h3⟩
      rcases (hχ₀ s).eq_or_lt with h6 | h6
      · rw [← h6]
        linarith
      · nlinarith [mul_neg_of_pos_of_neg h6 h5, mul_nonneg (sub_nonneg.2 (hχ₁ s)) hk.le]
    · have h4 : deriv χ s = 0 := by
        rw [EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) (mem_of_superset (Ioi_mem_nhds h3)
          fun s hs => hχ0 s (le_of_lt hs)), deriv_const]
      rw [h4, hχ0 s h3.le]
      linarith
  · simp [hχ0 s ((le_sub_comm.1 le_rfl).trans hs)]
  · exact ⟨1 - χ s, χ s, sub_nonneg.2 (hχ₁ s), hχ₀ s, sub_add_cancel _ _, rfl⟩


variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L} {β : ℝ → M}

/-- An embedded arc in the closed page of angle `π`, smooth and in the page off its ends. -/
structure IsPageArc (L : Knot.Link (𝓡 3) M n) (π : M → ℂ) (β : ℝ → M) : Prop where
  /-- The arc is continuous. -/
  continuousOn : ContinuousOn β (Icc 0 1)
  /-- It is embedded. -/
  injOn : InjOn β (Icc 0 1)
  /-- It is smooth off its ends. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ β (Ioo 0 1)
  /-- It is immersed there. -/
  injective_mfderiv : ∀ s ∈ Ioo (0 : ℝ) 1, Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) β s)
  /-- It lies in the page there. -/
  mem_page : ∀ s ∈ Ioo (0 : ℝ) 1, π (β s) = -1 ∧ β s ∉ ⋃ j, range (L j)

/-- **An arc of a page with a straight end.** -/
theorem IsPageArc.exists_straight_end [T2Space M] [IsManifold (𝓡 3) ∞ M] (h : IsPageArc L π β)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) (h1 : β 1 ∈ ⋃ j, range (L j))
    {η : ℝ} (hη : 0 < η) {W : Set M} (hW : IsOpen W) (h1W : β 1 ∈ W) :
    ∃ (c : ℝ → M) (δ k t₁ : ℝ) (j : Fin n), IsPageArc L π c ∧ 0 < δ ∧ k ∈ Ioc (0 : ℝ) 1 ∧
      (∀ s, 1 - δ ≤ s → c s = T j (t₁, ((-(k * (1 - s)) : ℝ) : ℂ))) ∧ c 1 = β 1 ∧
      (∀ s ≤ 1 - η, c s = β s) ∧ ∀ s ∈ Icc (0 : ℝ) 1, c s = β s ∨ c s ∈ W := by
  obtain ⟨j, t₁, ht₁⟩ := mem_iUnion.1 h1
  rw [← T.core] at ht₁
  have hTc := (T.contMDiff j).continuous
  have D := isLocalDiffeomorphAt_tube T j (t₁, 0)
  have hD1 : β 1 ∈ D.localInverse.source := ht₁ ▸ D.localInverse_mem_source
  have hg1 : D.localInverse (β 1) = (t₁, 0) :=
    ht₁ ▸ D.localInverse_left_inv D.localInverse_mem_target
  -- a part of the binding about the end
  obtain ⟨ε, hε, hεW⟩ : ∃ ε > 0, ∀ t ∈ closedBall t₁ ε, T j (t, 0) ∈ W ∧ T j (t, 0) ≠ β 0 := by
    have hc : Continuous fun t : ℝ => T j (t, (0 : ℂ)) := hTc.comp (by fun_prop)
    have h2 : ∀ᶠ t in 𝓝 t₁, T j (t, 0) ∈ W ∩ {β 0}ᶜ := by
      refine hc.continuousAt.eventually_mem ((hW.inter isOpen_compl_singleton).mem_nhds ?_)
      rw [ht₁]
      exact ⟨h1W, fun h3 => one_ne_zero (h.injOn ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ h3)⟩
    exact nhds_basis_closedBall.mem_iff.1 h2
  -- the arc in the coordinates of the tube
  have hgc : ContinuousOn (fun s => D.localInverse (β s)) (Icc 0 1 ∩ β ⁻¹' D.localInverse.source) :=
    D.localInverse_contMDiffOn.continuousOn.comp (h.continuousOn.mono inter_subset_left)
      fun s hs => hs.2
  obtain ⟨s₀, hs₀, hs₀η, hs₀1, hs₀g⟩ : ∃ s₀ > 0, 1 - η ≤ s₀ ∧ s₀ < 1 ∧ ∀ s ∈ Icc s₀ 1,
      β s ∈ D.localInverse.source ∧ (D.localInverse (β s)).1 ∈ closedBall t₁ ε := by
    have h2 : ∀ᶠ s in 𝓝[Icc 0 1] (1 : ℝ),
        β s ∈ D.localInverse.source ∧ (D.localInverse (β s)).1 ∈ closedBall t₁ ε := by
      have h3 := h.continuousOn 1 ⟨zero_le_one, le_rfl⟩
      refine (h3.eventually_mem (D.localInverse_open_source.mem_nhds hD1)).and ?_
      have h4 : ContinuousWithinAt (fun s => (D.localInverse (β s)).1) (Icc 0 1) 1 :=
        ((D.localInverse_contMDiffOn.continuousOn.continuousAt
          (D.localInverse_open_source.mem_nhds hD1)).comp_continuousWithinAt h3).fst
      refine h4.eventually_mem (closedBall_mem_nhds_of_mem ?_)
      show (D.localInverse (β 1)).1 ∈ ball t₁ ε
      rw [hg1]
      exact mem_ball_self hε
    obtain ⟨e, he, h3⟩ := (nhdsWithin_basis_ball.mem_iff).1 h2
    refine ⟨max (max (1 - η) (1 / 2)) (1 - e / 2), by positivity, ?_, ?_, fun s hs => h3 ⟨?_, ?_⟩⟩
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact max_lt (max_lt (sub_lt_self _ hη) (by norm_num))
        (sub_lt_self _ (div_pos he zero_lt_two))
    · rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [(le_max_right _ _).trans hs.1, hs.2]
    · exact ⟨by linarith [((le_max_right _ _).trans (le_max_left _ _)).trans hs.1], hs.2⟩
  have hsub : Icc s₀ 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hs₀.le
  set t : ℝ → ℝ := fun s => (D.localInverse (β s)).1 with ht
  set r : ℝ → ℝ := fun s => -(D.localInverse (β s)).2.re with hr
  have hr1 : r 1 = 0 := by simp [hr, hg1]
  have hw : ∀ s ∈ Icc s₀ 1, β s = T j (t s, ((-r s : ℝ) : ℂ)) ∧ (s < 1 → 0 < r s) := fun s hs => by
    have h2 : T j (t s, (D.localInverse (β s)).2) = β s := D.localInverse_right_inv (hs₀g s hs).1
    rcases hs.2.eq_or_lt with rfl | h3
    · refine ⟨?_, fun h => absurd h (lt_irrefl _)⟩
      rw [← h2, hr1, hg1]
      simp
    · obtain ⟨h4, h5⟩ := h.mem_page s ⟨hs₀.trans_le hs.1, h3⟩
      have h6 : (D.localInverse (β s)).2 ≠ 0 := fun h6 => h5 (mem_iUnion.2 ⟨j, t s, by
        rw [← T.core, ← h2, h6]⟩)
      rw [← h2, hπ j _ _ h6, div_eq_iff (by simpa using h6), neg_one_mul] at h4
      have h7 : r s = ‖(D.localInverse (β s)).2‖ := by
        simp only [hr]
        rw [h4]
        simp
      refine ⟨?_, fun _ => h7 ▸ norm_pos_iff.2 h6⟩
      rw [h7, Complex.ofReal_neg, ← h4, h2]
  have hgs := D.localInverse_contMDiffOn.comp (h.contMDiffOn.mono (Ioo_subset_Ioo_left hs₀.le))
    fun s hs => (hs₀g s (Ioo_subset_Icc_self hs)).1
  have hts : ContDiffOn ℝ ∞ t (Ioo s₀ 1) := (contMDiff_fst.comp_contMDiffOn hgs).contDiffOn
  have hrs : ContDiffOn ℝ ∞ r (Ioo s₀ 1) :=
    (Complex.reCLM.contDiff.comp_contDiffOn (contMDiff_snd.comp_contMDiffOn hgs).contDiffOn).neg
  have hrc : ContinuousOn r (Icc s₀ 1) :=
    (Complex.continuous_re.comp_continuousOn (hgc.mono fun s hs =>
      ⟨hsub hs, (hs₀g s hs).1⟩).snd).neg
  -- a neighbourhood of the part of the binding off the rest of the arc
  obtain ⟨ρ, hρ, hKρ⟩ : ∃ ρ > 0, ∀ t ∈ closedBall t₁ ε, ∀ w : ℂ, ‖w‖ < ρ →
      T j (t, w) ∈ W ∧ T j (t, w) ∉ β '' Icc 0 s₀ := by
    have h2 : IsClosed (β '' Icc 0 s₀) := (isCompact_Icc.image_of_continuousOn
      (h.continuousOn.mono (Icc_subset_Icc_right hs₀1.le))).isClosed
    obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma (isCompact_closedBall t₁ ε)
      (isCompact_singleton (x := (0 : ℂ))) ((hW.inter h2.isOpen_compl).preimage hTc) (by
        rintro ⟨t, _⟩ ⟨ht, rfl⟩
        refine ⟨(hεW t ht).1, ?_⟩
        rintro ⟨s, hs, hs'⟩
        rcases hs.1.eq_or_lt with rfl | h3
        · exact (hεW t ht).2 hs'.symm
        · exact (h.mem_page s ⟨h3, hs.2.trans_lt hs₀1⟩).2 (mem_iUnion.2 ⟨j, t, by
            rw [← T.core]
            exact hs'.symm⟩))
    obtain ⟨ρ, hρ, h3⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
    exact ⟨ρ, hρ, fun t ht w hw => @huv (t, w) ⟨hu ht, h3 (mem_ball_zero_iff.2 hw)⟩⟩
  obtain ⟨s₁, δ, k, τ, R, hs₁, hδ, hk, hτ, hR, heq, hfirst, hrρ, hRd, hend, hseg⟩ :=
    exists_linear_end t₁ hs₀1 hρ hts hrs hrc (fun s hs => (hw s ⟨hs.1, hs.2.le⟩).2 hs.2) hr1
  have hs₁0 : 0 < s₁ := hs₀.trans hs₁.1
  -- the second coordinate falls to zero
  have hRc : ContinuousOn R (Icc s₁ 1) := fun s hs => by
    rcases hs.2.eq_or_lt with rfl | h2
    · refine (ContinuousAt.congr (f := fun s => k * (1 - s)) (by fun_prop) ?_).continuousWithinAt
      exact mem_of_superset (Ioi_mem_nhds (sub_lt_self _ hδ)) fun s hs =>
        (hend s (le_of_lt hs)).2.symm
    · exact (hR.continuousOn.continuousAt
        (Ioo_mem_nhds (hs₁.1.trans_le hs.1) h2)).continuousWithinAt
  have hRa : StrictAntiOn R (Icc s₁ 1) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hRc fun s hs => by
      rw [interior_Icc] at hs
      exact hRd s ⟨hs.1.le, hs.2⟩
  have hR1 : R 1 = 0 := by simp [(hend 1 (sub_le_self _ hδ.le)).2]
  have hR0 : ∀ s ∈ Icc s₁ 1, 0 ≤ R s := fun s hs =>
    hR1 ▸ hRa.antitoneOn hs ⟨hs₁.2.le, le_rfl⟩ hs.2
  have hRpos : ∀ s ∈ Ico s₀ 1, 0 < R s := fun s hs => by
    rcases le_total s s₁ with h2 | h2
    · exact (heq s h2).2 ▸ (hw s ⟨hs.1, hs.2.le⟩).2 hs.2
    · exact hR1 ▸ hRa ⟨h2, hs.2.le⟩ ⟨hs₁.2.le, le_rfl⟩ hs.2
  have hRr : ∀ s ∈ Icc s₁ 1, R s ≤ r s₁ := fun s hs =>
    (heq s₁ le_rfl).2 ▸ hRa.antitoneOn ⟨le_rfl, hs₁.2.le⟩ hs hs.1
  let c : ℝ → M := fun s => if s ≤ s₁ then β s else T j (τ s, ((-R s : ℝ) : ℂ))
  have hc₁ : ∀ s ≤ s₁, c s = β s := fun s hs => if_pos hs
  have hc₂ : ∀ s, s₀ ≤ s → c s = T j (τ s, ((-R s : ℝ) : ℂ)) := fun s hs => by
    by_cases h2 : s ≤ s₁
    · rw [hc₁ s h2, (heq s h2).1, (heq s h2).2]
      exact (hw s ⟨hs, h2.trans hs₁.2.le⟩).1
    · exact if_neg h2
  have hcβ : ∀ s < s₁, c =ᶠ[𝓝 s] β := fun s hs =>
    mem_of_superset (Iio_mem_nhds hs) fun s hs => hc₁ s (le_of_lt hs)
  have hcT : ∀ s, s₀ < s → c =ᶠ[𝓝 s] fun s => T j (τ s, ((-R s : ℝ) : ℂ)) := fun s hs =>
    mem_of_superset (Ioi_mem_nhds hs) fun s hs => hc₂ s (le_of_lt hs)
  have hcKρ : ∀ s ∈ Icc s₁ 1, c s ∈ W ∧ c s ∉ β '' Icc 0 s₀ := fun s hs => by
    rw [hc₂ s (hs₁.1.le.trans hs.1)]
    refine hKρ _ ((convex_closedBall t₁ ε).segment_subset (mem_closedBall_self hε.le)
      (hs₀g s ⟨hs₁.1.le.trans hs.1, hs.2⟩).2 (hseg s)) _ ?_
    rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg (hR0 s hs)]
    exact (hRr s hs).trans_lt hrρ
  have hc₃ : ∀ s, 1 - min δ (1 - s₁) ≤ s →
      c s = T j (t₁, ((-(k * (1 - s)) : ℝ) : ℂ)) := fun s hs => by
    have h2 := hend s ((sub_le_sub (by norm_num) (min_le_left δ (1 - s₁))).trans hs)
    rw [hc₂ s (hs₁.1.le.trans ((le_sub_comm.1 (min_le_right δ (1 - s₁))).trans hs)), h2.1, h2.2]
  have hδ' : 0 < min δ (1 - s₁) := lt_min hδ (sub_pos.2 hs₁.2)
  have hcs : ∀ s ∈ Ioo (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ c s := fun s hs => by
    rcases lt_or_ge s s₁ with h2 | h2
    · exact (h.contMDiffOn.contMDiffAt (Ioo_mem_nhds hs.1 hs.2)).congr_of_eventuallyEq (hcβ s h2)
    · have h3 := Ioo_mem_nhds (hs₁.1.trans_le h2) hs.2
      refine ContMDiffAt.congr_of_eventuallyEq ?_ (hcT s (hs₁.1.trans_le h2))
      exact (T.contMDiff j).contMDiffAt.comp s ((hτ.contDiffAt h3).contMDiffAt.prodMk
        (Complex.ofRealCLM.contDiff.contDiffAt.comp s (hR.contDiffAt h3).neg).contMDiffAt)
  refine ⟨c, min δ (1 - s₁), k, t₁, j, ⟨?_, ?_, ?_, ?_, ?_⟩, hδ', hk,
    hc₃, ?_, fun s hs => hc₁ s (hs.trans (hs₀η.trans hs₁.1.le)), fun s hs => ?_⟩
  · intro s hs
    rcases hs.1.eq_or_lt with rfl | h2
    · exact (h.continuousOn 0 hs).congr_of_eventuallyEq
        ((hcβ 0 hs₁0).filter_mono nhdsWithin_le_nhds) (hc₁ 0 hs₁0.le)
    rcases hs.2.eq_or_lt with rfl | h3
    · refine (ContinuousAt.congr (f := fun s => T j (t₁, ((-(k * (1 - s)) : ℝ) : ℂ)))
        (hTc.continuousAt.comp (by fun_prop)) ?_).continuousWithinAt
      exact mem_of_superset (Ioi_mem_nhds (sub_lt_self _ hδ')) fun s hs =>
        (hc₃ s (le_of_lt hs)).symm
    · exact (hcs s ⟨h2, h3⟩).continuousAt.continuousWithinAt
  · intro s hs s' hs' he
    wlog h2 : s ≤ s' generalizing s s'
    · exact (this hs' hs he.symm (le_of_not_ge h2)).symm
    rcases le_total s' s₁ with h3 | h3
    · exact h.injOn hs hs' (by rwa [hc₁ s (h2.trans h3), hc₁ s' h3] at he)
    have h4 : s₀ ≤ s := by
      by_contra! h4
      refine (hcKρ s' ⟨h3, hs'.2⟩).2 ⟨s, ⟨hs.1, h4.le⟩, ?_⟩
      rw [← he, hc₁ s (h4.le.trans hs₁.1.le)]
    have h5 : R s = R s' := by
      rw [hc₂ s h4, hc₂ s' (h4.trans h2)] at he
      simpa using T.disc_eq_of_apply_eq he
    rcases lt_or_ge s s₁ with h6 | h6
    · have h7 := hfirst s ⟨h4, h6⟩
      rw [← (heq s h6.le).2, h5] at h7
      exact absurd (hRr s' ⟨h3, hs'.2⟩) h7.not_ge
    · exact hRa.injOn ⟨h6, hs.2⟩ ⟨h3, hs'.2⟩ h5
  · exact fun s hs => (hcs s hs).contMDiffWithinAt
  · intro s hs
    rcases lt_or_ge s s₁ with h2 | h2
    · rw [(hcβ s h2).mfderiv_eq]
      exact h.injective_mfderiv s hs
    · have h3 := Ioo_mem_nhds (hs₁.1.trans_le h2) hs.2
      rw [(hcT s (hs₁.1.trans_le h2)).mfderiv_eq]
      refine Manifold.clm_real_injective_of_ne_zero (E := EuclideanSpace ℝ (Fin 3)) ?_
      exact (Knot.Tube.mfderiv_comp_ne_zero (T.contMDiff j)
        ((hτ.contDiffAt h3).differentiableAt (by simp)).hasDerivAt
        ((hR.contDiffAt h3).differentiableAt (by simp)).hasDerivAt.neg.ofReal_comp
        (.inr (Complex.ofReal_ne_zero.2 (neg_ne_zero.2 (hRd s ⟨h2, hs.2⟩).ne)))
        (T.mfderiv_injective j _))
  · intro s hs
    rcases lt_or_ge s s₁ with h2 | h2
    · rw [hc₁ s h2.le]
      exact h.mem_page s hs
    · have h3 := hRpos s ⟨hs₁.1.le.trans h2, hs.2⟩
      have h4 : ((-R s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (neg_ne_zero.2 h3.ne')
      rw [hc₂ s (hs₁.1.le.trans h2)]
      refine ⟨?_, notMem_iUnion_range_of_ne_zero T j _ h4⟩
      rw [hπ j _ _ h4, Complex.norm_real, norm_neg, Real.norm_of_nonneg h3.le, div_eq_iff
        (Complex.ofReal_ne_zero.2 h3.ne'), Complex.ofReal_neg, neg_one_mul]
  · rw [hc₂ 1 hs₀1.le, hR1, (hend 1 (sub_le_self _ hδ.le)).1, ← ht₁]
    simp
  · rcases le_total s s₁ with h2 | h2
    · exact .inl (hc₁ s h2)
    · exact .inr (hcKρ s ⟨h2, hs.2⟩).1

/-- The arc run backwards. -/
theorem IsPageArc.reverse (h : IsPageArc L π β) : IsPageArc L π fun s => β (1 - s) := by
  have hI : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩
  have hI' : ∀ s ∈ Ioo (0 : ℝ) 1, 1 - s ∈ Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨sub_pos.2 hs.2, sub_lt_self _ hs.1⟩
  have hd : ∀ s : ℝ, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => 1 - s) s
      (-ContinuousLinearMap.id ℝ ℝ) := fun s =>
    ((hasFDerivAt_id s).const_sub 1).hasMFDerivAt
  refine ⟨h.continuousOn.comp (by fun_prop) hI, fun s hs s' hs' he => ?_,
    h.contMDiffOn.comp (ContDiff.contMDiff (by fun_prop)).contMDiffOn hI', fun s hs => ?_,
    fun s hs => h.mem_page _ (hI' s hs)⟩
  · linarith [h.injOn (hI s hs) (hI s' hs') he]
  · have h2 := ((h.contMDiffOn.contMDiffAt (Ioo_mem_nhds (hI' s hs).1 (hI' s hs).2)
      ).mdifferentiableAt (by simp)).hasMFDerivAt.comp s (hd s)
    rw [show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => β (1 - s)) s = _ from h2.mfderiv]
    exact (h.injective_mfderiv _ (hI' s hs)).comp neg_injective

/-- **Straight ends.**  An arc of a page is changed near its ends to run there along radii of the
tubes. -/
theorem IsPageArc.exists_straight_ends [T2Space M] [IsManifold (𝓡 3) ∞ M] (h : IsPageArc L π β)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    (h0 : β 0 ∈ ⋃ j, range (L j)) (h1 : β 1 ∈ ⋃ j, range (L j)) {η : ℝ} (hη : 0 < η)
    {W : Set M} (hW : IsOpen W) (h0W : β 0 ∈ W) (h1W : β 1 ∈ W) :
    ∃ (c : ℝ → M) (δ k₁ k₀ t₁ t₀ : ℝ) (j₁ j₀ : Fin n), IsPageArc L π c ∧ 0 < δ ∧ δ ≤ 1 / 4 ∧
      k₁ ∈ Ioc (0 : ℝ) 1 ∧ k₀ ∈ Ioc (0 : ℝ) 1 ∧
      (∀ s ∈ Icc (1 - δ) 1, c s = T j₁ (t₁, ((-(k₁ * (1 - s)) : ℝ) : ℂ))) ∧
      (∀ s ∈ Icc 0 δ, c s = T j₀ (t₀, ((-(k₀ * s) : ℝ) : ℂ))) ∧
      c 0 = β 0 ∧ c 1 = β 1 ∧ (∀ s ∈ Icc η (1 - η), c s = β s) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, c s = β s ∨ c s ∈ W := by
  obtain ⟨b, δ₁, k₁, t₁, j₁, hb, hδ₁, hk₁, hb₁, hb1, hbβ, hbW⟩ :=
    h.exists_straight_end hπ h1 (lt_min hη one_half_pos) hW h1W
  have hb0 : b 0 = β 0 := hbβ 0 (sub_nonneg.2 ((min_le_right η (1 / 2)).trans (by norm_num)))
  obtain ⟨c, δ₀, k₀, t₀, j₀, hc, hδ₀, hk₀, hc₀, hc1, hcb, hcW⟩ :=
    hb.reverse.exists_straight_end hπ (by rwa [sub_self, hb0])
      (lt_min hη one_half_pos) hW (by rwa [sub_self, hb0])
  have hcb' : ∀ s, min η (1 / 2) ≤ s → c (1 - s) = b s := fun s hs => by
    rw [hcb _ (by linarith), sub_sub_cancel]
  refine ⟨fun s => c (1 - s), min (min δ₀ δ₁) (1 / 4), k₁, k₀, t₁, t₀, j₁, j₀, hc.reverse,
    by positivity, min_le_right _ _, hk₁, hk₀, fun s hs => ?_, fun s hs => ?_, ?_, ?_,
    fun s hs => ?_, fun s hs => ?_⟩
  · have h2 : 1 - δ₁ ≤ s := by linarith [hs.1, min_le_left (min δ₀ δ₁) (1 / 4), min_le_right δ₀ δ₁]
    have h3 : 1 - 1 / 4 ≤ s := (sub_le_sub (by norm_num) (min_le_right (min δ₀ δ₁) (1 / 4))).trans
        hs.1
    exact (hcb' s ((min_le_right η (1 / 2)).trans (le_trans (by norm_num) h3))).trans (hb₁ s h2)
  · have h2 := hc₀ (1 - s) (by
      linarith [hs.2, min_le_left (min δ₀ δ₁) (1 / 4), min_le_left δ₀ δ₁])
    rwa [sub_sub_cancel] at h2
  · show c (1 - 0) = β 0
    rw [sub_zero, hc1, sub_self, hb0]
  · exact (hcb' 1 ((min_le_right η (1 / 2)).trans (by norm_num))).trans hb1
  · exact (hcb' s ((min_le_left _ _).trans hs.1)).trans
      (hbβ s (hs.2.trans (sub_le_sub (by norm_num) (min_le_left η (1 / 2)))))
  · rcases hcW (1 - s) ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩ with h2 | h2
    · rw [sub_sub_cancel] at h2
      exact (hbW s hs).imp (fun h3 => h2.trans h3) fun h3 => by
        show c (1 - s) ∈ W
        rwa [h2]
    · exact Or.inr h2

end FurtherProofs.ContactClass
