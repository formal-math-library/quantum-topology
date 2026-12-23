/-
The variation of parallel transport over a system of frames with the potential.
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Asymptotics.Lemmas
import Canon.Lemmas.GaugeAnalysis.WebFrameTransport

/-!
# The variation of parallel transport

If the potentials `α + s β` all have transports `u s` from one frame, then `star (u 0) β u 0`, read
on the velocity in any frame, is one continuous function `D` of the time, and the derivative of
`u s` at `s = 0` is `-u 0 ∫ D`.

## Main results

* `GaugeAnalysis.FrameSystem.perturbation_change`: the difference of two potentials changes like a
  one-form.
* `GaugeAnalysis.FrameSystem.exists_variation`: the derivative of transport.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb MeasureTheory Asymptotics

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis.FrameSystem

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {ι : Type*} {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [StarRing 𝔸]
  {F : FrameSystem n I M ι 𝔸} {α β : ι → Coord n → Coord n →L[ℝ] 𝔸} {c : ℝ → M}

/-- The difference of two potentials is carried by the changes of frames like a one-form. -/
theorem perturbation_change (hα : F.IsPotential α)
    (hβ : F.IsPotential fun i y => α i y + β i y) {i j : ι} {δ δ' : ℝ → Coord n} {t : ℝ}
    (hδ : DifferentiableAt ℝ δ t) (hδ' : ContinuousAt δ' t)
    (h : ∀ᶠ r in 𝓝 t, δ r ∈ F.dom i ∧ δ' r ∈ F.dom j ∧ F.chart i (δ r) = F.chart j (δ' r)) :
    β j (δ' t) (deriv δ' t) * F.trans i j (δ t) (δ' t) =
      F.trans i j (δ t) (δ' t) * β i (δ t) (deriv δ t) := by
  have h1 := (hasDerivAt_trans hα hδ hδ' h).unique (hasDerivAt_trans hβ hδ hδ' h)
  simp only [_root_.add_apply, mul_add, add_mul] at h1
  rw [← sub_eq_zero] at h1 ⊢
  rw [← h1]
  abel

variable [ContinuousStar 𝔸] [StarModule ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [NormOneClass 𝔸]
  {a b : ℝ} {u : ℝ → ℝ → ι → Coord n → 𝔸}

/-- **The derivative of transport in the potential.** -/
theorem exists_variation [IsManifold I ∞ M]
    (hβ : ∀ s : ℝ, F.IsPotential fun i y => α i y + s • β i y) (hc : ContMDiff 𝓘(ℝ) I ∞ c)
    (hcov : ∀ t ∈ Icc a b, ∃ i, ∃ y ∈ F.dom i, F.chart i y = c t) (hab : a ≤ b)
    (hu : ∀ s : ℝ, F.IsTransport (fun i y => α i y + s • β i y) c a b (u s)) {i₀ : ι}
    {x₀ : Coord n} (hx₀ : x₀ ∈ F.dom i₀) (hc₀ : F.chart i₀ x₀ = c a)
    (hu1 : ∀ s, u s a i₀ x₀ = 1) :
    ∃ D : ℝ → 𝔸, ContinuousOn D (Icc a b) ∧
      (∀ t ∈ Icc a b, ∀ (i : ι) (δ : ℝ → Coord n), ContDiffAt ℝ 1 δ t →
        (∀ᶠ r in 𝓝 t, δ r ∈ F.dom i ∧ F.chart i (δ r) = c r) →
          D t = star (u 0 t i (δ t)) * β i (δ t) (deriv δ t) * u 0 t i (δ t)) ∧
      ∀ t ∈ Icc a b, ∀ i, ∀ x ∈ F.dom i, F.chart i x = c t →
        HasDerivAt (fun s => u s t i x) (-(u 0 t i x * ∫ r in a..t, D r)) 0 := by
  classical
  have hα : F.IsPotential α := by simpa using hβ 0
  have hu0 : F.IsTransport α c a b (u 0) := by simpa using hu 0
  have h1 : F.IsPotential fun i y => α i y + β i y := by simpa using hβ 1
  have : IsArtinianRing 𝔸 := IsArtinianRing.of_finite ℝ 𝔸
  have hunit : ∀ t ∈ Icc a b, ∀ i, ∀ x ∈ F.dom i, F.chart i x = c t →
      star (u 0 t i x) * u 0 t i x = 1 := fun t ht i x hx hix => by
    rw [hu0.star_mul_eq hu0 hα hc hcov ht ⟨le_rfl, hab⟩ hx hx₀ hix hc₀, hu1, star_one, one_mul]
  -- lifts of the curve
  have hlift : ∀ t ∈ Icc a b, ∃ (i : ι) (δ : ℝ → Coord n) (J : Set ℝ), J ∈ 𝓝 t ∧
      ∀ r ∈ J, ContDiffAt ℝ ∞ δ r ∧ ∀ᶠ r' in 𝓝 r, δ r' ∈ F.dom i ∧ F.chart i (δ r') = c r' := by
    intro t ht
    obtain ⟨i, y, hy, hiy⟩ := hcov t ht
    obtain ⟨V, τ, -, hyV, hVd, himo, hτ, hτs⟩ := F.exists_inverse i y hy
    refine ⟨i, fun r => τ (c r), c ⁻¹' (F.chart i '' V),
      (himo.preimage hc.continuous).mem_nhds ⟨y, hyV, hiy⟩, fun r hr =>
      ⟨contMDiffAt_iff_contDiffAt.1 ((hτs.contMDiffAt (himo.mem_nhds hr)).comp r (hc r)), ?_⟩⟩
    filter_upwards [(himo.preimage hc.continuous).mem_nhds hr] with r' ⟨z, hz, hzr⟩
    rw [← hzr, hτ z hz]
    exact ⟨hVd hz, rfl⟩
  set D : ℝ → 𝔸 := fun t =>
    if h : ∃ (i : ι) (δ : ℝ → Coord n), ContDiffAt ℝ 1 δ t ∧
        ∀ᶠ r in 𝓝 t, δ r ∈ F.dom i ∧ F.chart i (δ r) = c r then
      star (u 0 t h.choose (h.choose_spec.choose t)) *
        β h.choose (h.choose_spec.choose t) (deriv h.choose_spec.choose t) *
          u 0 t h.choose (h.choose_spec.choose t) else 0
  have hD : ∀ t ∈ Icc a b, ∀ (i : ι) (δ : ℝ → Coord n), ContDiffAt ℝ 1 δ t →
      (∀ᶠ r in 𝓝 t, δ r ∈ F.dom i ∧ F.chart i (δ r) = c r) →
        D t = star (u 0 t i (δ t)) * β i (δ t) (deriv δ t) * u 0 t i (δ t) := by
    intro t ht i δ hδ hev
    have h : ∃ (i : ι) (δ : ℝ → Coord n), ContDiffAt ℝ 1 δ t ∧
        ∀ᶠ r in 𝓝 t, δ r ∈ F.dom i ∧ F.chart i (δ r) = c r := ⟨i, δ, hδ, hev⟩
    obtain ⟨hδ', hev'⟩ := h.choose_spec.choose_spec
    simp only [D, dif_pos h]
    generalize h.choose_spec.choose = δ' at hδ' hev'
    generalize h.choose = j at hev'
    obtain ⟨hi, hci⟩ := hev.self_of_nhds
    obtain ⟨hj, hcj⟩ := hev'.self_of_nhds
    have hch := perturbation_change hα h1 (hδ.differentiableAt (by simp)) hδ'.continuousAt
      (hev.and hev' |>.mono fun r hr => ⟨hr.1.1, hr.2.1, hr.1.2.trans hr.2.2.symm⟩)
    have hT := F.star_mul_trans i j _ hi _ hj (hci.trans hcj.symm)
    rw [hu0.1 t ht i j _ hi _ hj hci hcj, star_mul]
    calc _ = star (u 0 t i (δ t)) * star (F.trans i j (δ t) (δ' t)) *
          (β j (δ' t) (deriv δ' t) * F.trans i j (δ t) (δ' t)) * u 0 t i (δ t) := by
          simp only [mul_assoc]
      _ = star (u 0 t i (δ t)) * (star (F.trans i j (δ t) (δ' t)) * F.trans i j (δ t) (δ' t)) *
          β i (δ t) (deriv δ t) * u 0 t i (δ t) := by rw [hch]; simp only [mul_assoc]
      _ = _ := by rw [hT, mul_one]
  -- continuity along a lift
  have hcont : ∀ (w : ℝ → ι → Coord n → 𝔸) (α' : ι → Coord n → Coord n →L[ℝ] 𝔸),
      F.IsTransport α' c a b w → ∀ t ∈ Icc a b, ∀ (i : ι) (δ : ℝ → Coord n) (J : Set ℝ),
        J ∈ 𝓝 t → (∀ r ∈ J, ContDiffAt ℝ ∞ δ r ∧
          ∀ᶠ r' in 𝓝 r, δ r' ∈ F.dom i ∧ F.chart i (δ r') = c r') →
        ContinuousWithinAt (fun r => w r i (δ r)) (Icc a b) t ∧ (t ∈ Ioo a b →
          HasDerivAt (fun r => w r i (δ r)) (-α' i (δ t) (deriv δ t) * w t i (δ t)) t) := by
    intro w α' hw t ht i δ J hJ hδ
    obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hJ
    set a' := max a (t - ε)
    set b' := min b (t + ε)
    have hs : ∀ r ∈ Icc a' b', r ∈ J := fun r hr => hball (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith [le_max_right a (t - ε), min_le_right b (t + ε), hr.1, hr.2])
    obtain ⟨hc', hd'⟩ := hw.2 a' b' i δ (le_max_left _ _) (min_le_left _ _)
      (fun r hr => ((hδ r (hs r hr)).1.of_le (by simp)).contDiffWithinAt)
      fun r hr => (hδ r (hs r hr)).2.self_of_nhds
    refine ⟨(hc' t ⟨max_le ht.1 (by linarith), le_min ht.2 (by linarith)⟩).mono_of_mem_nhdsWithin
      ?_, fun ht' => hd' t ⟨max_lt ht'.1 (by linarith), lt_min ht'.2 (by linarith)⟩⟩
    refine mem_of_superset (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds t hε)) ?_
    rintro r ⟨hr, hr'⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr'
    exact ⟨max_le hr.1 (by linarith), le_min hr.2 (by linarith)⟩
  have hDc : ContinuousOn D (Icc a b) := fun t ht => by
    obtain ⟨i, δ, J, hJ, hδ⟩ := hlift t ht
    have hev : D =ᶠ[𝓝[Icc a b] t] fun r =>
        star (u 0 r i (δ r)) * β i (δ r) (deriv δ r) * u 0 r i (δ r) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hJ] with r hr hr'
      exact hD r hr i δ ((hδ r hr').1.of_le (by simp)) (hδ r hr').2
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hev (hev.eq_of_nhdsWithin ht)
    have hw := (hcont (u 0) α hu0 t ht i δ J hJ hδ).1
    obtain ⟨hδt, hevt⟩ := hδ t (mem_of_mem_nhds hJ)
    have hd : ContinuousAt (deriv δ) t := by
      rw [show deriv δ = fun r => fderiv ℝ δ r 1 from
        funext fun r => (fderiv_apply_one_eq_deriv).symm]
      exact ((hδt.fderiv_right (m := 0) (by simp)).continuousAt).clm_apply continuousAt_const
    have hβi : ContinuousWithinAt (fun r => β i (δ r)) (Icc a b) t := by
      have hb : ContinuousOn (fun y => β i y) (F.dom i) := by
        have := ((h1.1 i).sub (hα.1 i)).continuousOn
        simpa using this
      exact (hb _ hevt.self_of_nhds.1).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hδt.continuousAt.continuousWithinAt, nhdsWithin_le_nhds (hevt.mono fun r hr => hr.1)⟩)
    exact (hw.star.mul (hβi.clm_apply hd.continuousWithinAt)).mul hw
  refine ⟨D, hDc, hD, fun t₁ ht₁ i₁ x₁ hx₁ hc₁ => ?_⟩
  -- the quotient by the transport of `α`
  set z : ℝ → ℝ → 𝔸 := fun s t =>
    if h : ∃ i, ∃ x ∈ F.dom i, F.chart i x = c t then
      star (u 0 t h.choose h.choose_spec.choose) * u s t h.choose h.choose_spec.choose else 0
  have hz : ∀ s, ∀ t ∈ Icc a b, ∀ i, ∀ x ∈ F.dom i, F.chart i x = c t →
      z s t = star (u 0 t i x) * u s t i x := fun s t ht i x hx hix => by
    have h : ∃ i, ∃ x ∈ F.dom i, F.chart i x = c t := ⟨i, x, hx, hix⟩
    obtain ⟨hy, hjy⟩ := h.choose_spec.choose_spec
    simp only [z, dif_pos h]
    rw [hu0.1 t ht i h.choose x hx _ hy hix hjy, (hu s).1 t ht i h.choose x hx _ hy hix hjy,
      star_mul, mul_assoc, ← mul_assoc (star (F.trans i h.choose x _)),
      F.star_mul_trans i h.choose x hx _ hy (hix.trans hjy.symm), one_mul]
  have hzc : ∀ s, ContinuousOn (z s) (Icc a b) := fun s t ht => by
    obtain ⟨i, δ, J, hJ, hδ⟩ := hlift t ht
    have hev : z s =ᶠ[𝓝[Icc a b] t] fun r => star (u 0 r i (δ r)) * u s r i (δ r) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hJ] with r hr hr'
      exact hz s r hr i _ (hδ r hr').2.self_of_nhds.1 (hδ r hr').2.self_of_nhds.2
    exact ((hcont _ _ hu0 t ht i δ J hJ hδ).1.star.mul
      (hcont _ _ (hu s) t ht i δ J hJ hδ).1).congr_of_eventuallyEq hev (hev.eq_of_nhdsWithin ht)
  have hzd : ∀ s, ∀ t ∈ Ioo a b, HasDerivAt (z s) (-s • (D t * z s t)) t := fun s t ht => by
    have ht' := Ioo_subset_Icc_self ht
    obtain ⟨i, δ, J, hJ, hδ⟩ := hlift t ht'
    obtain ⟨hδt, hevt⟩ := hδ t (mem_of_mem_nhds hJ)
    have hev : z s =ᶠ[𝓝 t] fun r => star (u 0 r i (δ r)) * u s r i (δ r) := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2, hJ] with r hr hr'
      exact hz s r hr i _ (hδ r hr').2.self_of_nhds.1 (hδ r hr').2.self_of_nhds.2
    refine (((hcont _ _ hu0 t ht' i δ J hJ hδ).2 ht).star.mul
      ((hcont _ _ (hu s) t ht' i δ J hJ hδ).2 ht)).congr_deriv ?_ |>.congr_of_eventuallyEq hev
    have hr : u 0 t i (δ t) * star (u 0 t i (δ t)) = 1 :=
      mul_eq_one_comm.1 (hunit t ht' i _ hevt.self_of_nhds.1 hevt.self_of_nhds.2)
    rw [hz s t ht' i _ hevt.self_of_nhds.1 hevt.self_of_nhds.2,
      hD t ht' i δ (hδt.of_le (by simp)) hevt, star_mul, star_neg,
      hα.2.1 i _ hevt.self_of_nhds.1, neg_neg]
    simp only [_root_.add_apply, _root_.smul_apply, neg_add, add_mul, mul_add, neg_mul, mul_neg,
      smul_mul_assoc, mul_smul_comm, mul_assoc, neg_smul]
    rw [← mul_assoc (u 0 t i (δ t)) (star (u 0 t i (δ t))), hr, one_mul]
    abel
  have hza : ∀ s, z s a = 1 := fun s => by
    rw [hz s a ⟨le_rfl, hab⟩ i₀ x₀ hx₀ hc₀, hu1, hu1, star_one, one_mul]
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hDc
  set C := max C₀ 0
  have hC : ∀ t ∈ Icc a b, ‖D t‖ ≤ C := fun t ht => (hC₀ t ht).trans (le_max_left _ _)
  have hC0 : 0 ≤ C := le_max_right _ _
  set L := b - a
  have hL : 0 ≤ L := sub_nonneg.2 hab
  have hint : ∀ s, ∀ t ∈ Icc a b, z s t - 1 = -s • ∫ r in a..t, D r * z s r := fun s t ht => by
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
    have hm : ContinuousOn (fun r => D r * z s r) (Icc a t) := (hDc.mul (hzc s)).mono hsub
    rw [← hza s, ← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 ((hzc s).mono hsub)
      (fun r hr => hzd s r ⟨hr.1, hr.2.trans_le ht.2⟩)
      ((hm.intervalIntegrable_of_Icc ht.1).smul (-s)), intervalIntegral.integral_smul]
  have hnear : ∀ s : ℝ, ∀ t ∈ Icc a b, |s| * (C * L) ≤ 1 / 2 →
      ‖z s t - 1‖ ≤ |s| * (C * L) * 2 := by
    intro s
    obtain ⟨r₀, hr₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab) (hzc s).norm
    have hb : ∀ t ∈ Icc a b, ‖z s t - 1‖ ≤ |s| * (C * L) * ‖z s r₀‖ := fun t ht => by
      rw [hint s t ht, norm_smul, norm_neg, Real.norm_eq_abs, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg s)
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C * ‖z s r₀‖)
        fun r hr => ?_).trans ?_
      · rw [uIoc_of_le ht.1] at hr
        have hr' : r ∈ Icc a b := ⟨hr.1.le, hr.2.trans ht.2⟩
        exact (norm_mul_le _ _).trans (mul_le_mul (hC r hr') (hmax hr') (norm_nonneg _) hC0)
      · rw [abs_of_nonneg (sub_nonneg.2 ht.1), mul_right_comm C L]
        exact mul_le_mul_of_nonneg_left (by simp only [L]; linarith [ht.2])
          (mul_nonneg hC0 (norm_nonneg _))
    intro t ht hs
    refine (hb t ht).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h3 := hb r₀ hr₀
    have h4 : ‖z s r₀‖ ≤ ‖z s r₀ - 1‖ + 1 := by
      simpa using norm_add_le (z s r₀ - 1) (1 : 𝔸)
    nlinarith [norm_nonneg (z s r₀)]
  have hU : ∀ s, u s t₁ i₁ x₁ = u 0 t₁ i₁ x₁ * z s t₁ := fun s => by
    rw [hz s t₁ ht₁ i₁ x₁ hx₁ hc₁, ← mul_assoc, mul_eq_one_comm.1 (hunit t₁ ht₁ i₁ x₁ hx₁ hc₁),
      one_mul]
  have hzd0 : HasDerivAt (fun s => z s t₁) (-∫ r in a..t₁, D r) 0 := by
    have hz0 : z 0 t₁ = 1 := by rw [hz 0 t₁ ht₁ i₁ x₁ hx₁ hc₁, hunit t₁ ht₁ i₁ x₁ hx₁ hc₁]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine IsBigO.trans_isLittleO (g := fun s : ℝ => s ^ 2) ?_
      (by simpa using isLittleO_pow_id (𝕜 := ℝ) one_lt_two)
    refine IsBigO.of_bound ((C * L) ^ 2 * 2) ?_
    have hsmall : ∀ᶠ s in 𝓝 (0 : ℝ), |s| * (C * L) ≤ 1 / 2 := by
      have ht : Tendsto (fun s : ℝ => |s| * (C * L)) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_abs.mul continuous_const).tendsto (0 : ℝ)
          (f := fun s : ℝ => |s| * (C * L))
      exact ht.eventually_le_const (by norm_num)
    filter_upwards [hsmall] with s hs
    rw [zero_add, hz0, hint s t₁ ht₁, smul_neg, sub_neg_eq_add, neg_smul, neg_add_eq_sub,
      ← smul_sub, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow,
      ← intervalIntegral.integral_sub]
    · calc |s| * ‖∫ r in a..t₁, (D r - D r * z s r)‖
          ≤ |s| * ((C * (|s| * (C * L) * 2)) * |t₁ - a|) := by
            refine mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const
              fun r hr => ?_) (abs_nonneg s)
            rw [uIoc_of_le ht₁.1] at hr
            have hr' : r ∈ Icc a b := ⟨hr.1.le, hr.2.trans ht₁.2⟩
            rw [show D r - D r * z s r = D r * (1 - z s r) by rw [mul_sub, mul_one]]
            refine (norm_mul_le _ _).trans ?_
            rw [norm_sub_rev]
            exact mul_le_mul (hC r hr') (hnear s r hr' hs) (norm_nonneg _) hC0
        _ ≤ |s| * ((C * (|s| * (C * L) * 2)) * L) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
              (abs_nonneg s)
            rw [abs_of_nonneg (sub_nonneg.2 ht₁.1)]
            simp only [L]
            linarith [ht₁.2]
        _ = _ := by ring
    · exact (hDc.mono (Icc_subset_Icc le_rfl ht₁.2)).intervalIntegrable_of_Icc ht₁.1
    · exact ((hDc.mul (hzc s)).mono (Icc_subset_Icc le_rfl ht₁.2)).intervalIntegrable_of_Icc ht₁.1
  have := hzd0.const_mul (u 0 t₁ i₁ x₁)
  rw [mul_neg] at this
  exact this.congr_of_eventuallyEq (Eventually.of_forall hU)

end GaugeAnalysis.FrameSystem

end
