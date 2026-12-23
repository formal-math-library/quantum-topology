/-
One-forms dual to loops on a page.
-/
import Canon.Lemmas.FloerApplications.Contact.PageTurn
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.GrayStability.Field
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.DualLoops
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.TurnedFunctions

/-!
# One-forms dual to loops

Each loop of a system dual to strips of a page has a one-form with a positive integral over the loop
that vanishes on the other loops.  On the pages it is closed except near the binding.

## Main results

* `ContactClass.contDiff_curve_apply`: the values of a one-form on the velocity of a curve.
* `ContactClass.exists_dualFunction`: the one-forms, as turning forms of functions.
-/

open Set Function Filter Topology FarFloer.Contact
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The values of a smooth one-form on the velocity of a smooth curve are smooth. -/
theorem contDiff_curve_apply {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : Manifold.IsSmoothForm (𝓡 3) α) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) :
    ContDiff ℝ ∞ fun u => α (γ u) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ u (1 : ℝ)] := by
  have ha : ContDiff ℝ ∞ (Manifold.pullback 𝓘(ℝ, ℝ) (𝓡 3) γ α : ℝ → ℝ [⋀^Fin 1]→L[ℝ] ℝ) :=
    (Manifold.isSmoothForm_self_iff _).1 (hα.pullback hγ)
  have h1 : (fun u => α (γ u) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ u (1 : ℝ)]) = fun u =>
      GrayTrick.toLinear (E := ℝ) (Manifold.pullback 𝓘(ℝ, ℝ) (𝓡 3) γ α u) 1 := funext fun u =>
    ((GrayTrick.toLinear_apply (E := ℝ) _ 1).trans ((Manifold.pullback_apply γ α u ![(1 : ℝ)]).trans
      (congrArg (α (γ u)) (funext fun i => by fin_cases i; rfl)))).symm
  rw [h1]
  exact ((GrayTrick.toLinear (E := ℝ)).contDiff.comp ha).clm_apply contDiff_const

variable [T2Space M] [CompactSpace M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}
  {T : Knot.Tube L} {κ : Type*} {F : κ → ℝ × ℝ → M} {δ : ℝ} {w : M} {g : κ → ℝ → M}

/-- **Functions dual to loops.**  A loop that crosses a strip of a page has a function whose turning
form has a positive integral over the loop and vanishes near the base point, near the binding and
on the other loops.  On the pages the form is closed outside a compact part of thin tubes. -/
theorem exists_dualFunction
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) (hF : IsStripSystem π T δ F)
    (hg : IsDualLoops π L F w g) (i : κ) {r : ℝ} (hr : 0 < r) :
    ∃ (V : M → ℂ) (S : Set M), ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ V ∧
      (∀ x ∈ insert w (⋃ j, range (L j)), V =ᶠ[𝓝 x] 0) ∧
      (∀ k ≠ i, ∀ u ∈ Icc (0 : ℝ) 1, V (g k u) = 0) ∧
      0 < ∫ u in (0 : ℝ)..1, turningForm V (g i u) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (g i) u (1 : ℝ)] ∧
      IsCompact S ∧ (∀ x ∈ S, ∃ j, ∃ p : ℝ × ℂ, T j p = x ∧ p.2 ≠ 0 ∧ ‖p.2‖ < r) ∧
      ∀ x ∉ S, ∀ a b, dC π x a = 0 → dC π x b = 0 →
        Manifold.extDeriv (𝓡 3) (turningForm V) x ![a, b] = 0 := by
  obtain ⟨H, hH, -, hturn, hHT⟩ := exists_pageTurn hsm hπ
  obtain ⟨c, hc, hcr⟩ := hg.exists_crossing i
  obtain ⟨ε, hε, hcross⟩ := Metric.eventually_nhds_iff.1 hcr
  -- a thin part of the strip
  obtain ⟨q, hq, hq₀, hqε, hqc⟩ : ∃ q > 0, q < 1 / 2 ∧ q < c * ε ∧ q < c * (1 / 2) := by
    have h1 : 0 < min (1 / 2) (min (c * ε) (c * (1 / 2))) := by positivity
    refine ⟨_, half_pos h1, ?_, ?_, ?_⟩
    · exact (half_lt_self h1).trans_le (min_le_left _ _)
    · exact (half_lt_self h1).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    · exact (half_lt_self h1).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨d, hd, hdδ, hdr⟩ : ∃ d > 0, d ≤ δ ∧ d < r :=
    ⟨min δ (r / 2), lt_min hF.pos (half_pos hr), min_le_left _ _,
      (min_le_right _ _).trans_lt (half_lt_self hr)⟩
  have hd4 := hdδ.trans hF.le_quarter
  let b : ContDiffBump (0 : ℝ) := ⟨q / 2, q, half_pos hq, half_lt_self hq⟩
  let ρ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2 - d, 1 / 2 - d / 2, by linarith, by linarith⟩
  let h : ℝ × ℝ → ℂ := fun p => ρ p.1 • (b p.2 • Complex.exp (p.2 * Complex.I))
  have hh : ContDiff ℝ ∞ h := (ρ.contDiff.comp contDiff_fst).smul ((b.contDiff.comp
    contDiff_snd).smul ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp)
  let K : Set (ℝ × ℝ) := Metric.closedBall (1 / 2) (1 / 2 - d / 2) ×ˢ Metric.closedBall 0 q
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hK1 : ∀ p ∈ K, d / 2 ≤ p.1 ∧ p.1 ≤ 1 - d / 2 := fun p hp => by
    have h1 := abs_le.1 (Metric.mem_closedBall.1 hp.1)
    constructor <;> linarith [h1.1, h1.2]
  have hK2 : ∀ p ∈ K, p.2 ∈ Icc (-q) q := fun p hp => by
    have h1 := Metric.mem_closedBall.1 hp.2
    rwa [dist_zero_right, Real.norm_eq_abs, abs_le] at h1
  have hKU : K ⊆ Ioo 0 1 ×ˢ Ioo (-1) 1 := fun p hp =>
    ⟨⟨by linarith [(hK1 p hp).1], by linarith [(hK1 p hp).2]⟩,
      ⟨by linarith [(hK2 p hp).1], by linarith [(hK2 p hp).2]⟩⟩
  have h0 : ∀ p ∉ K, h p = 0 := fun p hp => by
    by_cases h1 : p.1 ∈ Metric.closedBall (1 / 2) (1 / 2 - d / 2)
    · have h2 : b p.2 = 0 := b.zero_of_le_dist (not_le.1 fun h2 => hp ⟨h1, h2⟩).le
      simp only [h, h2, zero_smul, smul_zero]
    · have h2 : ρ p.1 = 0 := ρ.zero_of_le_dist (not_le.1 h1).le
      simp only [h, h2, zero_smul]
  obtain ⟨V, hV, hVF, hV0, hVd⟩ := exists_turnedFunction (fun x hx => (hsm x hx).1) hH hturn
    (isOpen_Ioo.prod isOpen_Ioo) (hF.contMDiffOn i) (hF.mfderiv_injective i)
    ((hF.injOn i).mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
    (fun p hp => hF.mem_page i p ⟨hp.1, Ioo_subset_Icc_self hp.2⟩) hh hK hKU h0
  -- the loops off the thin part
  have hoff : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, (∀ y ∈ Icc (-q) q, F i (1 / 2, y) = g k u → k ≠ i) →
      V =ᶠ[𝓝 (g k u)] 0 := by
    intro k u hu h
    refine hV0 _ fun t ht p hp he => ?_
    have hpU := hKU hp
    obtain ⟨h1, h2⟩ := hF.mem_page i p ⟨hpU.1, Ioo_subset_Icc_self hpU.2⟩
    have h3 : π (g k u) = Circle.exp t * π (F i p) := he ▸ hturn.2.2.2 t _ h2
    rw [h1, (hg.mem_page k u).1, mul_neg_one, neg_inj, ← Circle.coe_one, ← Circle.exp_zero] at h3
    have h4 : (0 : ℝ) = t := Circle.exp_injOn_Ioc (a := -Real.pi) (by linarith)
      ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
      ⟨by linarith [Real.two_le_pi, ht.1], by linarith [Real.two_le_pi, ht.2]⟩ (Subtype.ext h3)
    subst h4
    have h5 : F i p = g k u := (hturn.2.1 (F i p)).symm.trans he
    obtain ⟨h6, h7⟩ := hg.eq_of_mem_strip k i u hu p ⟨Ioo_subset_Icc_self hpU.1,
      Icc_subset_Icc (by linarith) hq₀.le (hK2 p hp)⟩ h5.symm
    exact h p.2 (hK2 p hp) (by rw [← h7]; exact h5) h6.symm
  -- its points on the loops
  have hthin : ∀ y ∈ Icc (-q) q, F i (1 / 2, y) = g i (1 / 2 + y / c) ∧ 1 / 2 + y / c ∈ Ioo 0 1 ∧
      |y / c| < ε := fun y hy => by
    have h1 : |y / c| < ε := by
      rw [abs_div, abs_of_pos hc, div_lt_iff₀ hc, mul_comm]
      exact (abs_le.2 hy).trans_lt hqε
    have h2 : |y / c| < 1 / 2 := by
      rw [abs_div, abs_of_pos hc, div_lt_iff₀ hc, mul_comm]
      exact (abs_le.2 hy).trans_lt hqc
    refine ⟨?_, ⟨by linarith [(abs_lt.1 h2).1], by linarith [(abs_lt.1 h2).2]⟩, h1⟩
    rw [hcross (by rwa [dist_zero_right, Real.norm_eq_abs]), mul_div_cancel₀ _ hc.ne']
  -- the part near the binding
  let K' : Set (ℝ × ℝ) := K ∩ {p | 1 / 2 - d ≤ |p.1 - 1 / 2|}
  have hK' : IsCompact K' := hK.inter_right (isClosed_le continuous_const
    (continuous_fst.sub continuous_const).abs)
  refine ⟨V, (fun z : ℝ × ℝ × ℝ => H z.1 (F i z.2)) '' (Icc (-1) 1 ×ˢ K'), hV, ?_, fun k hk u hu =>
    (hoff k u hu fun _ _ _ => hk).self_of_nhds, ?_, ?_, ?_, fun x hx a a' ha ha' => ?_⟩
  · rintro x (rfl | hx)
    · rw [← hg.apply_zero i]
      refine hoff i 0 ⟨le_rfl, zero_le_one⟩ fun y hy he => ?_
      obtain ⟨h1, h2, -⟩ := hthin y hy
      exact absurd (hg.eq_of_eq i i _ h2 0 ⟨le_rfl, zero_le_one⟩ (h1.symm.trans he)).2 h2.1.ne'
    · refine hV0 x fun t _ p hp he => (hF.mem_page i p ⟨(hKU hp).1, Ioo_subset_Icc_self
        (hKU hp).2⟩).2 ?_
      rwa [(H t).injective (he.trans (hturn.2.2.1 t x hx).symm)]
  · have hρ : ρ (1 / 2) = 1 := ρ.one_of_mem_closedBall (Metric.mem_closedBall_self ρ.rIn_pos.le)
    have hval : ∀ y ∈ Icc (-q) q, turningForm V (g i (1 / 2 + y / c))
        ![mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (g i) (1 / 2 + y / c) (1 : ℝ)] = c * b y ^ 2 := fun y hy => by
      obtain ⟨h1, h2, h3⟩ := hthin y hy
      have h4 : V ∘ g i =ᶠ[𝓝 (1 / 2 + y / c)] fun u =>
          b (c * (u - 1 / 2)) • Complex.exp ((c * (u - 1 / 2) : ℝ) * Complex.I) := by
        have h5 : Tendsto (fun u => u - 1 / 2) (𝓝 (1 / 2 + y / c)) (𝓝 (y / c)) :=
          Continuous.tendsto' (by fun_prop) _ _ (by ring)
        have h6 : Tendsto (fun u => c * (u - 1 / 2)) (𝓝 (1 / 2 + y / c)) (𝓝 y) :=
          Continuous.tendsto' (by fun_prop) _ _ (by field_simp; ring)
        filter_upwards [h5.eventually ((continuous_abs.tendsto _).eventually_lt_const h3),
          h6.eventually (Ioo_mem_nhds (show -1 < y by linarith [hy.1])
            (show y < 1 by linarith [hy.2]))] with u hu hu'
        have h7 := hcross (y := u - 1 / 2) (by rwa [dist_zero_right, Real.norm_eq_abs])
        rw [add_sub_cancel] at h7
        rw [comp_apply, h7, hVF (1 / 2, c * (u - 1 / 2)) ⟨⟨by norm_num, by norm_num⟩, hu'⟩]
        simp only [h, hρ, one_smul]
      have h5 : HasDerivAt (fun u : ℝ => c * (u - 1 / 2)) c (1 / 2 + y / c) :=
        (((hasDerivAt_id' _).sub_const (1 / 2)).const_mul c).congr_deriv (mul_one c)
      have h6 : c * (1 / 2 + y / c - 1 / 2) = y := by field_simp; ring
      have h7 : HasDerivAt b (deriv b y) (c * (1 / 2 + y / c - 1 / 2)) := by
        rw [h6]
        exact ((b.contDiff (n := 1)).differentiable one_ne_zero y).hasDerivAt
      have h8 := (h7.comp (1 / 2 + y / c) h5).smul ((h5.ofReal_comp.mul_const Complex.I).cexp)
      have h9 := mfderiv_comp_apply (1 / 2 + y / c) (hV.mdifferentiableAt (by simp))
        ((hg.contMDiff i).mdifferentiableAt (by simp)) (1 : ℝ)
      rw [(h8.congr_of_eventuallyEq h4).hasFDerivAt.hasMFDerivAt.mfderiv] at h9
      have h10 : V (g i (1 / 2 + y / c)) = b y • Complex.exp (y * Complex.I) :=
        h4.self_of_nhds.trans (by simp only [h6])
      have h11 : dC V (g i (1 / 2 + y / c))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (g i) (1 / 2 + y / c) (1 : ℝ)) =
            b y • (Complex.exp (y * Complex.I) * (c * Complex.I)) +
              (deriv b y * c) • Complex.exp (y * Complex.I) :=
        h9.symm.trans ((one_smul ℝ _).trans (by simp only [comp_apply, h6]; rfl))
      have h12 : conj (Complex.exp (y * Complex.I)) * Complex.exp (y * Complex.I) = 1 := by
        rw [Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]
        simp
      rw [turningForm_apply hV, h10, h11]
      have h13 : conj (b y • Complex.exp (y * Complex.I)) *
          (b y • (Complex.exp (y * Complex.I) * (c * Complex.I)) +
            (deriv b y * c) • Complex.exp (y * Complex.I)) =
          ((b y * (deriv b y * c) : ℝ) : ℂ) + ((c * b y ^ 2 : ℝ) : ℂ) * Complex.I := by
        simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.ofReal_mul,
          Complex.ofReal_pow]
        linear_combination (((b y : ℝ) : ℂ) ^ 2 * (c * Complex.I) +
          ((b y : ℝ) : ℂ) * (((deriv b y : ℝ) : ℂ) * c)) * h12
      rw [h13, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
    refine intervalIntegral.integral_pos one_pos (contDiff_curve_apply (isSmoothForm_turningForm hV)
      (hg.contMDiff i)).continuous.continuousOn (fun u hu => ?_) ⟨1 / 2, by norm_num, ?_⟩
    · by_cases h1 : ∃ y ∈ Icc (-q) q, F i (1 / 2, y) = g i u
      · obtain ⟨y, hy, h1⟩ := h1
        obtain ⟨h2, h3, -⟩ := hthin y hy
        rw [← (hg.eq_of_eq i i _ h3 u (Ioc_subset_Icc_self hu) (h2.symm.trans h1)).2, hval y hy]
        positivity
      · rw [turningForm_apply hV, (hoff i u (Ioc_subset_Icc_self hu) fun y hy h2 =>
          (h1 ⟨y, hy, h2⟩).elim).self_of_nhds]
        simp
    · have h1 := hval 0 ⟨by linarith, hq.le⟩
      rw [zero_div, add_zero,
        b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)] at h1
      rw [h1]
      simpa using hc
  · refine (isCompact_Icc.prod hK').image_of_continuousOn (hH.continuous.comp_continuousOn
      (continuousOn_fst.prodMk ((hF.continuousOn i).comp continuousOn_snd fun z hz => ?_)))
    exact ⟨Ioo_subset_Icc_self (hKU hz.2.1).1, Ioo_subset_Icc_self (hKU hz.2.1).2⟩
  · rintro _ ⟨⟨t, s, u⟩, ⟨ht, hp, hs⟩, rfl⟩
    have hu := Ioo_subset_Icc_self (hKU hp).2
    obtain ⟨hs1, hs2⟩ := hK1 _ hp
    have key : ∀ (j : Fin n) (t' k s' : ℝ), 0 < k → k ≤ 1 → 0 < s' → s' ≤ d →
        F i (s, u) = T j (t', ((-(k * s') : ℝ) : ℂ)) → ∃ j, ∃ p : ℝ × ℂ,
          T j p = H t (F i (s, u)) ∧ p.2 ≠ 0 ∧ ‖p.2‖ < r := fun j t' k s' hk hk1 hs' hsd he => by
      have h1 : ‖((-(k * s') : ℝ) : ℂ)‖ = k * s' := by
        rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]
      have h2 : k * s' ≤ d := (mul_le_of_le_one_left hs'.le hk1).trans hsd
      refine ⟨j, (t', (Circle.exp t : ℂ) * ((-(k * s') : ℝ) : ℂ)), ?_, ?_, ?_⟩
      · rw [he, hHT j _ (by rw [h1]; linarith)]
      · rw [← norm_ne_zero_iff, norm_mul, Circle.norm_coe, h1, one_mul]
        positivity
      · rw [norm_mul, Circle.norm_coe, h1, one_mul]
        linarith
    rcases le_abs.1 (show 1 / 2 - d ≤ |s - 1 / 2| from hs) with h1 | h1
    · obtain ⟨j, t', c', k, -, hk, hk1, he⟩ := hF.exists_end_one i
      exact key j _ k (1 - s) hk hk1 (by linarith) (by linarith)
        (he s ⟨by linarith, by linarith⟩ u hu)
    · obtain ⟨j, t', c', k, -, hk, hk1, he⟩ := hF.exists_end_zero i
      exact key j _ k s hk hk1 (by linarith) (by linarith) (he s ⟨by linarith, by linarith⟩ u hu)
  · by_cases hx' : ∃ t ∈ Icc (-1 : ℝ) 1, ∃ p ∈ K, H t (F i p) = x
    · obtain ⟨t, ht, p, hp, rfl⟩ := hx'
      refine hVd t ht p (hKU hp) ?_ a a' ha ha'
      have h1 : |p.1 - 1 / 2| < 1 / 2 - d := not_le.1 fun h1 => hx ⟨(t, p), ⟨ht, hp, h1⟩, rfl⟩
      have h2 : ρ =ᶠ[𝓝 p.1] 1 := ρ.eventuallyEq_one_of_mem_ball h1
      have h3 : (fun s : ℝ => h (s, p.2)) =ᶠ[𝓝 p.1] fun _ => h p := by
        filter_upwards [h2] with s hs
        simp only [h, hs, h2.self_of_nhds, Pi.one_apply]
      have h4 : HasDerivAt (fun s : ℝ => h (s, p.2)) (fderiv ℝ h p (1, 0)) p.1 :=
        HasFDerivAt.comp_hasDerivAt (f := fun s => (s, p.2)) p.1
          (hh.differentiable (by simp) p).hasFDerivAt
          ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
      exact h4.unique ((hasDerivAt_const p.1 (h p)).congr_of_eventuallyEq h3)
    · have h1 : V =ᶠ[𝓝 x] 0 := hV0 x fun t ht p hp he => hx' ⟨t, ht, p, hp, he⟩
      have h2 : ∀ v, dC V x v = 0 := fun v =>
        congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ => A v)
          (h1.mfderiv_eq.trans mfderiv_const)
      rw [extDeriv_turningForm_apply hV, h2, h2]
      simp

end ContactClass
