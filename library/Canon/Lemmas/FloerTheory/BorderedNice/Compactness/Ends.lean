/-
The imaginary part of disc models at the corners.
-/
import Canon.Lemmas.FloerTheory.BorderedNice.Compactness.Subsequence

/-!
# Corners

At a corner of a disc model, only the behaviour away from the edge values is known: where the real
part stays away from `0` and `1` the imaginary part tends to minus infinity, up to the sign of the
corner.  By the maximum principle the imaginary part is then bounded by its values on a small arc.
For a holomorphic model with both edge values at the corner the exponential then has a limit there,
which has to be zero, so the whole imaginary part tends to infinity; and so it does uniformly along
a sequence of models converging locally uniformly to it.

## Main definitions

* `FloerTheory.BorderedNice.IsEndAt`: the behaviour in the middle of the strip.

## Main results

* `FloerTheory.BorderedNice.im_le_of_arc`: the bound by an arc.
* `FloerTheory.BorderedNice.eventually_im_lt`: a holomorphic model at a corner.
* `FloerTheory.BorderedNice.eventually_im_lt_of_tendsto`: a sequence of models.
-/

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section

namespace FloerTheory.BorderedNice

/-- In the middle of the strip the map `f` of the disc goes to the end of sign `-t` at `p`. -/
def IsEndAt (f : ℂ → ℂ) (t : ℝ) (p : ℂ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ M : ℝ,
    ∀ᶠ z in 𝓝[ball 0 1] p, (f z).re ∈ Icc ε (1 - ε) → t * (f z).im < M

/-- **Bound by an arc.**  Near a corner the signed imaginary part is at most its bound on a small
arc about it. -/
theorem im_le_of_arc {f : ℂ → ℂ} (hf : ContDiffOn ℝ 2 f (ball 0 1))
    (hA : ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ f z I - I * fderiv ℝ f z 1‖ ≤
      1 / 4 * ‖fderiv ℝ f z 1‖)
    (hre : ∀ z ∈ ball (0 : ℂ) 1, (f z).re ∈ Icc (0 : ℝ) 1) {p : ℂ} (hp : ‖p‖ = 1) {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1)
    (hc : ContinuousOn f ((closedBall 0 1 ∩ closedBall p r) \ {p}))
    (hedge : ∀ z ∈ (sphere (0 : ℂ) 1 ∩ closedBall p r) \ {p}, (f z).re = 0 ∨ (f z).re = 1)
    {t : ℝ} (ht : t = 1 ∨ t = -1) (hend : IsEndAt f t p) {M : ℝ}
    (harc : ∀ z ∈ closedBall (0 : ℂ) 1, dist z p = r → t * (f z).im ≤ M)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 ∩ ball p r) : t * (f z).im ≤ M := by
  obtain ⟨u, hu, hpu⟩ := exists_unit_eq_norm_mul p
  set Ω : Set ℂ := ball 0 1 ∩ ball p r
  set S : Set ℂ := (closedBall 0 1 ∩ closedBall p r) \ {p}
  have hcl : closure Ω = closedBall 0 1 ∩ closedBall p r := closure_ball_inter_ball hp.le hr hr1
  have hΩS : Ω ⊆ S := fun y hy => ⟨⟨ball_subset_closedBall hy.1, ball_subset_closedBall hy.2⟩,
    fun h => (mem_ball_zero_iff.1 hy.1).ne ((congrArg norm (mem_singleton_iff.1 h)).trans hp)⟩
  have hcre : ContinuousOn (fun y => (f y).re) S := continuous_re.comp_continuousOn hc
  have hcim : ContinuousOn (fun y => t * (f y).im) S :=
    continuousOn_const.mul (continuous_im.comp_continuousOn hc)
  refine im_le_of_compact (isOpen_ball.inter isOpen_ball)
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected (hf.mono inter_subset_left)
    (fun y hy => hA y hy.1) ht (fun y hy => hre y hy.1) (fun M' hM => ?_) (fun ε hε M' hM => ?_) hz
  · set y₀ := arcPoint p u r 0
    have hy₀ : y₀ ∈ ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.2 (norm_arcPoint_zero_lt hu hpu hp.le hr hr1)
    have : (𝓝[Ω] y₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1
      (hcl ▸ ⟨ball_subset_closedBall hy₀, mem_closedBall.2 (dist_arcPoint hu hr.le 0).le⟩)
    have hlim : ContinuousAt (fun y => t * (f y).im) y₀ :=
      continuousAt_const.mul
        (continuous_im.continuousAt.comp (hf.continuousOn.continuousAt (isOpen_ball.mem_nhds hy₀)))
    obtain ⟨y, hy, hlt⟩ := ((eventually_mem_nhdsWithin (s := Ω)).and ((hlim.eventually
      (eventually_lt_nhds ((harc y₀ (ball_subset_closedBall hy₀)
        (dist_arcPoint hu hr.le 0)).trans_lt hM))).filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨y, hy, hlt⟩
  · set A := {y ∈ Ω | (f y).re ∈ Icc ε (1 - ε) ∧ M' < t * (f y).im}
    have hA' : closure A ⊆ closedBall 0 1 ∩ closedBall p r :=
      hcl ▸ closure_mono fun y hy => hy.1
    refine ⟨closure A, fun y hy => ?_,
      ((isCompact_closedBall _ _).inter_right isClosed_closedBall).of_isClosed_subset
        isClosed_closure hA',
      fun y hy h1 h2 => subset_closure ⟨hy, h1, h2⟩⟩
    have hne : (𝓝[A] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hy
    have hev : ∀ᶠ v in 𝓝[A] y, v ∈ A := eventually_mem_nhdsWithin
    by_cases hyp : y = p
    · subst hyp
      obtain ⟨v, hv, hv'⟩ := (hev.and ((hend ε hε M').filter_mono
        (nhdsWithin_mono y fun w hw => hw.1.1))).exists
      exact absurd (hv' hv.2.1) (not_lt.2 hv.2.2.le)
    have hyS : y ∈ S := ⟨hA' hy, hyp⟩
    have hAS : A ⊆ S := fun v hv => hΩS hv.1
    have h1 : (f y).re ∈ Icc ε (1 - ε) := isClosed_Icc.mem_of_tendsto
      ((hcre y hyS).mono hAS) (hev.mono fun v hv => hv.2.1)
    have h2 : M' ≤ t * (f y).im := isClosed_Ici.mem_of_tendsto
      ((hcim y hyS).mono hAS) (hev.mono fun v hv => hv.2.2.le)
    rcases (mem_closedBall_zero_iff.1 (hA' hy).1).lt_or_eq with hn | hn
    · rcases (mem_closedBall.1 (hA' hy).2).lt_or_eq with hd | hd
      · exact ⟨mem_ball_zero_iff.2 hn, mem_ball.2 hd⟩
      · linarith [harc y (hA' hy).1 hd]
    · rcases hedge y ⟨⟨mem_sphere_zero_iff_norm.2 hn, (hA' hy).2⟩, hyp⟩ with h | h <;>
        rw [h] at h1 <;> linarith [h1.1, h1.2]

/-- A holomorphic map is almost holomorphic for every bound. -/
theorem almost_of_differentiableAt {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) {k : ℝ}
    (hk : 0 ≤ k) : ‖fderiv ℝ f z I - I * fderiv ℝ f z 1‖ ≤ k * ‖fderiv ℝ f z 1‖ := by
  rw [(hf.hasFDerivAt.restrictScalars ℝ).fderiv]
  have h : (fderiv ℂ f z) I = I * (fderiv ℂ f z) 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  simp only [ContinuousLinearMap.coe_restrictScalars', h, sub_self, norm_zero]
  positivity

variable {F : Set ℂ} {g : ℂ → ℝ}

/-- A bottom corner of a holomorphic model. -/
theorem eventually_im_lt_bot {f : ℂ → ℂ} (hF : F.Finite) (hF1 : F ⊆ sphere 0 1)
    (hd : DifferentiableOn ℂ f (ball 0 1)) (hc : ContinuousOn f (closedBall 0 1 \ F))
    (hre : ∀ z ∈ ball (0 : ℂ) 1, (f z).re ∈ Icc (0 : ℝ) 1)
    (hg01 : ∀ z ∈ sphere (0 : ℂ) 1 \ F, g z = 0 ∨ g z = 1)
    (he : ∀ z ∈ sphere (0 : ℂ) 1 \ F, (f z).re = g z) {p : ℂ} (hp : p ∈ F)
    (h0 : ∃ᶠ z in 𝓝[sphere 0 1 \ F] p, g z = 0) (h1 : ∃ᶠ z in 𝓝[sphere 0 1 \ F] p, g z = 1)
    (hend : IsEndAt f 1 p) (M : ℝ) :
    ∀ᶠ z in 𝓝[closedBall 0 1 \ F] p, (f z).im < M := by
  have hp1 : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 (hF1 hp)
  have hFball : ball (0 : ℂ) 1 ⊆ closedBall 0 1 \ F := fun w hw => ⟨ball_subset_closedBall hw,
    fun h => (mem_ball_zero_iff.1 hw).ne (mem_sphere_zero_iff_norm.1 (hF1 h))⟩
  have hcont : ContDiffOn ℝ 2 f (ball 0 1) :=
    ((hd.analyticOnNhd isOpen_ball).contDiffOn isOpen_ball.uniqueDiffOn).restrict_scalars ℝ
  -- a radius without other corners and the bound from its arc
  obtain ⟨r, hr, hr1, hrF⟩ : ∃ r, 0 < r ∧ r < 1 ∧ F ∩ closedBall p r ⊆ {p} := by
    obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((hF.subset (sdiff_subset (s := F) (t := {p}))).isClosed.isOpen_compl.mem_nhds
        (show p ∉ F \ {p} by simp))
    exact ⟨min (1 / 2) R, lt_min one_half_pos hR, (min_le_left _ _).trans_lt one_half_lt_one,
      fun y hy => by_contra fun h => hsub (closedBall_subset_closedBall (min_le_right _ _) hy.2)
        ⟨hy.1, h⟩⟩
  have hS : (closedBall (0 : ℂ) 1 ∩ closedBall p r) \ {p} ⊆ closedBall 0 1 \ F :=
    fun y hy => ⟨hy.1.1, fun h => hy.2 (hrF ⟨h, hy.1.2⟩)⟩
  have harcS : closedBall (0 : ℂ) 1 ∩ sphere p r ⊆ closedBall 0 1 \ F := fun y hy =>
    hS ⟨⟨hy.1, sphere_subset_closedBall hy.2⟩, fun h => hr.ne (by
      simpa [mem_singleton_iff.1 h] using hy.2)⟩
  obtain ⟨M₀, hM₀⟩ := (((isCompact_closedBall (0 : ℂ) 1).inter_right
    isClosed_sphere).image_of_continuousOn
      ((continuous_im.comp_continuousOn hc).mono harcS)).bddAbove
  have hbound : ∀ y ∈ ball (0 : ℂ) 1 ∩ ball p r, (f y).im ≤ M₀ := fun y hy => by
    simpa using im_le_of_arc hcont
      (fun w hw => almost_of_differentiableAt (hd.differentiableAt (isOpen_ball.mem_nhds hw))
        (by norm_num)) hre hp1 hr hr1 (hc.mono hS)
      (fun w hw => by
        have hw' := hS ⟨⟨sphere_subset_closedBall hw.1.1, hw.1.2⟩, hw.2⟩
        rw [he w ⟨hw.1.1, hw'.2⟩]
        exact hg01 w ⟨hw.1.1, hw'.2⟩) (.inl rfl) hend (M := M₀)
      (fun w hw hwr => by
        simpa using hM₀ (mem_image_of_mem (fun w => (f w).im) ⟨hw, mem_sphere.2 hwr⟩)) hy
  -- the exponential in the strip
  set ξ : ℂ → ℂ := fun w => I * exp (-(I * π) * (f w - M₀ * I))
  have hξn : ∀ w, ‖ξ w‖ = Real.exp (π * ((f w).im - M₀)) := fun w => by
    simp [ξ, Complex.norm_exp]
  have hξre : ∀ w, (ξ w).re = Real.exp (π * ((f w).im - M₀)) * Real.sin (π * (f w).re) :=
    fun w => by simp [ξ, Complex.exp_im]
  have hξim : ∀ w, (ξ w).im = Real.exp (π * ((f w).im - M₀)) * Real.cos (π * (f w).re) :=
    fun w => by simp [ξ, Complex.exp_re]
  have hξd : DifferentiableOn ℂ ξ (ball 0 1) :=
    ((hd.sub_const _).const_mul (-(I * π))).cexp.const_mul I
  have hξle : ∀ y ∈ ball (0 : ℂ) 1 ∩ ball p r,
      (ξ y).re ∈ Icc (0 : ℝ) (Real.sin (π * (f y).re)) ∧ ‖ξ y‖ ≤ 1 := fun y hy => by
    have hs : 0 ≤ Real.sin (π * (f y).re) := Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le (hre y hy.1).1)
      (mul_le_of_le_one_right Real.pi_pos.le (hre y hy.1).2)
    have hle : Real.exp (π * ((f y).im - M₀)) ≤ 1 := Real.exp_le_one_iff.2
      (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (sub_nonpos.2 (hbound y hy)))
    rw [hξre, hξn]
    exact ⟨⟨mul_nonneg (Real.exp_pos _).le hs, mul_le_of_le_one_left hs hle⟩, hle⟩
  have hξ0 : ∀ y ∈ sphere (0 : ℂ) 1 ∩ ball p r,
      Tendsto (fun w => (ξ w).re) (𝓝[ball 0 1] y) (𝓝 0) := by
    intro y hy
    have hnb : ball p r ∈ 𝓝[ball (0 : ℂ) 1] y :=
      mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hy.2)
    have hev : ∀ᶠ w in 𝓝[ball (0 : ℂ) 1] y, w ∈ ball (0 : ℂ) 1 ∩ ball p r :=
      inter_mem self_mem_nhdsWithin hnb
    by_cases hyp : y = p
    · subst hyp
      refine Metric.tendsto_nhds.2 fun η hη => ?_
      -- either the real part is close to an edge or the height is very low
      obtain ⟨δ, hδ, hsin⟩ : ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, s ∉ Icc δ (1 - δ) →
          |Real.sin (π * s)| < η := by
        refine ⟨η / (2 * π), by positivity, fun s hs hns => ?_⟩
        have hkey : π * (η / (2 * π)) = η / 2 := by field_simp
        rcases not_and_or.1 hns with h | h <;> rw [not_le] at h
        · refine lt_of_le_of_lt Real.abs_sin_le_abs ?_
          rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le hs.1)]
          nlinarith [mul_lt_mul_of_pos_left h Real.pi_pos]
        · rw [← Real.sin_pi_sub]
          refine lt_of_le_of_lt Real.abs_sin_le_abs ?_
          rw [show π - π * s = π * (1 - s) by ring,
            abs_of_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 hs.2))]
          nlinarith [mul_lt_mul_of_pos_left (show 1 - s < η / (2 * π) by linarith) Real.pi_pos]
      filter_upwards [hev, hend δ hδ (M₀ + Real.log η / π)] with w hw hlow
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hξle w hw).1.1]
      by_cases hmid : (f w).re ∈ Icc δ (1 - δ)
      · refine ((Complex.re_le_norm _).trans (hξn w).le).trans_lt ?_
        rw [← Real.exp_log hη]
        refine Real.exp_lt_exp.2 ?_
        have hm := hlow hmid
        rw [one_mul, ← sub_lt_iff_lt_add', lt_div_iff₀ Real.pi_pos] at hm
        linarith
      · exact ((hξle w hw).1.2.trans (le_abs_self _)).trans_lt (hsin _ (hre w hw.1) hmid)
    · have hyF : y ∈ closedBall (0 : ℂ) 1 \ F :=
        hS ⟨⟨sphere_subset_closedBall hy.1, ball_subset_closedBall hy.2⟩, hyp⟩
      have hsin : Real.sin (π * (f y).re) = 0 := by
        rcases hg01 y ⟨hy.1, hyF.2⟩ with h | h <;> rw [he y ⟨hy.1, hyF.2⟩, h] <;> simp
      have hlim := ((Real.continuous_sin.comp (continuous_const_mul π)).comp_continuousOn
        (continuous_re.comp_continuousOn hc) y hyF).mono hFball
      simp only [ContinuousWithinAt, Function.comp_apply, hsin] at hlim
      exact squeeze_zero' (hev.mono fun w hw => (hξle w hw).1.1)
        (hev.mono fun w hw => (hξle w hw).1.2) hlim
  obtain ⟨L, hL⟩ := exists_tendsto_of_re_tendsto
    (((hξd.analyticOnNhd isOpen_ball).contDiffOn isOpen_ball.uniqueDiffOn).restrict_scalars ℝ)
    (fun w hw => almost_of_differentiableAt (hξd.differentiableAt (isOpen_ball.mem_nhds hw))
      (by norm_num)) hp1
    (by filter_upwards [ball_mem_nhds p hr] with w hw hw1 using ⟨(hξle w ⟨hw1, hw⟩).1.1,
      ((hξle w ⟨hw1, hw⟩).1.2).trans (Real.sin_le_one _)⟩) (.inl rfl)
    (by filter_upwards [ball_mem_nhds p hr] with w hw hw1 using hξ0 w ⟨hw1, hw⟩)
  have : (𝓝[ball (0 : ℂ) 1] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact mem_closedBall_zero_iff.2 hp1.le)
  have hL0 : L = 0 := by
    by_contra hne
    -- else the real part would tend to one value
    have hdir : Tendsto (fun w => (f w).re) (𝓝[ball 0 1] p)
        (𝓝 (Real.arccos (L.im / ‖L‖) / π)) := by
      refine (((Real.continuous_arccos.tendsto _).comp
        (((continuous_im.tendsto L).comp hL).div hL.norm (norm_ne_zero_iff.2 hne))).div_const
          π).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      simp only [Function.comp_apply, Pi.div_apply, hξim, hξn,
        mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
      rw [Real.arccos_cos (mul_nonneg Real.pi_pos.le (hre w hw).1)
        (mul_le_of_le_one_right Real.pi_pos.le (hre w hw).2),
        mul_div_cancel_left₀ _ Real.pi_ne_zero]
    set κ := Real.arccos (L.im / ‖L‖) / π
    have hon : ∀ᶠ y in 𝓝[sphere 0 1 \ F] p, |g y - κ| ≤ 1 / 4 := by
      obtain ⟨R, hR, hsub⟩ := Metric.mem_nhdsWithin_iff.1
        (hdir.eventually (closedBall_mem_nhds κ (by norm_num : (0 : ℝ) < 1 / 4)))
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hR)]
        with y hy hyR
      have hyS : y ∈ closedBall (0 : ℂ) 1 \ F := ⟨sphere_subset_closedBall hy.1, hy.2⟩
      have : (𝓝[ball 0 1 ∩ ball p R] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1
        (isOpen_ball.closure_inter ⟨(closure_ball (0 : ℂ) one_ne_zero).symm ▸ hyS.1, hyR⟩)
      have hlim := ((continuous_re.comp_continuousOn hc) y hyS).mono
        (inter_subset_left.trans hFball : ball 0 1 ∩ ball p R ⊆ _)
      rw [← he y hy]
      exact le_of_tendsto ((hlim.tendsto.sub_const κ).abs)
        (eventually_mem_nhdsWithin.mono fun w hw =>
          Real.dist_eq (f w).re κ ▸ (hsub ⟨hw.2, hw.1⟩ : _))
    obtain ⟨y, hy, hy'⟩ := (h0.and_eventually hon).exists
    obtain ⟨y', hz, hz'⟩ := (h1.and_eventually hon).exists
    rw [hy] at hy'
    rw [hz] at hz'
    linarith [abs_le.1 hy', abs_le.1 hz']
  subst hL0
  have hlt := hL.norm.eventually (eventually_lt_nhds (show ‖(0 : ℂ)‖ < Real.exp (π * (M - 1 - M₀))
    by rw [norm_zero]; exact Real.exp_pos _))
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hlt
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hR)]
    with y hy hyR
  have : (𝓝[ball 0 1 ∩ ball p R] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (isOpen_ball.closure_inter ⟨(closure_ball (0 : ℂ) one_ne_zero).symm ▸ hy.1, hyR⟩)
  refine (le_of_tendsto (((continuous_im.comp_continuousOn hc) y hy).mono
    (inter_subset_left.trans hFball : ball 0 1 ∩ ball p R ⊆ _))
    (eventually_mem_nhdsWithin.mono fun w hw => ?_)).trans_lt (sub_one_lt M)
  have := hsub ⟨hw.2, hw.1⟩
  simp only [mem_ofPred_eq, hξn, Real.exp_lt_exp] at this
  have := lt_of_mul_lt_mul_left this Real.pi_pos.le
  show (f w).im ≤ M - 1
  linarith

/-- **A corner of a holomorphic model.**  Where both edge values occur arbitrarily close, the
signed imaginary part tends to minus infinity. -/
theorem eventually_im_lt {f : ℂ → ℂ} (hF : F.Finite) (hF1 : F ⊆ sphere 0 1)
    (hd : DifferentiableOn ℂ f (ball 0 1)) (hc : ContinuousOn f (closedBall 0 1 \ F))
    (hre : ∀ z ∈ ball (0 : ℂ) 1, (f z).re ∈ Icc (0 : ℝ) 1)
    (hg01 : ∀ z ∈ sphere (0 : ℂ) 1 \ F, g z = 0 ∨ g z = 1)
    (he : ∀ z ∈ sphere (0 : ℂ) 1 \ F, (f z).re = g z) {p : ℂ} (hp : p ∈ F)
    (h0 : ∃ᶠ z in 𝓝[sphere 0 1 \ F] p, g z = 0) (h1 : ∃ᶠ z in 𝓝[sphere 0 1 \ F] p, g z = 1)
    {t : ℝ} (ht : t = 1 ∨ t = -1) (hend : IsEndAt f t p) (M : ℝ) :
    ∀ᶠ z in 𝓝[closedBall 0 1 \ F] p, t * (f z).im < M := by
  rcases ht with rfl | rfl
  · simpa only [one_mul] using eventually_im_lt_bot hF hF1 hd hc hre hg01 he hp h0 h1 hend M
  · have := eventually_im_lt_bot (g := fun z => 1 - g z) (f := fun z => 1 - f z) hF hF1
      (hd.const_sub 1) (continuousOn_const.sub hc)
      (fun z hz => by
        obtain ⟨h2, h3⟩ := hre z hz
        simp only [sub_re, one_re, mem_Icc]
        constructor <;> linarith)
      (fun z hz => (hg01 z hz).symm.imp (fun h => by simp [h]) fun h => by simp [h])
      (fun z hz => by simp [he z hz]) hp (h1.mono fun z hz => by simp [hz])
      (h0.mono fun z hz => by simp [hz])
      (fun ε hε M => (hend ε hε M).mono fun z hz hmid => by
        simp only [sub_re, one_re, mem_Icc] at hmid
        simpa using hz ⟨by linarith [hmid.2], by linarith [hmid.1]⟩) M
    filter_upwards [this] with z hz
    simpa using hz

/-- **Uniformly along a sequence.** -/
theorem eventually_im_lt_of_tendsto {ι : Type*} {l : Filter ι} {k : ι → ℝ} {f : ι → ℂ → ℂ}
    {f₀ : ℂ → ℂ} (hF : F.Finite) (hg01 : ∀ z ∈ sphere (0 : ℂ) 1 \ F, g z = 0 ∨ g z = 1)
    (hk : ∀ i, k i ≤ 1 / 4) (hf : ∀ i, IsDiscModel F g (k i) (f i))
    (hlim : TendstoLocallyUniformlyOn f f₀ l (closedBall 0 1 \ F)) {p : ℂ} (hp : ‖p‖ = 1)
    {t : ℝ} (ht : t = 1 ∨ t = -1) (hend : ∀ i, IsEndAt (f i) t p) {M : ℝ}
    (h₀ : ∀ᶠ z in 𝓝[closedBall 0 1 \ F] p, t * (f₀ z).im < M - 1) :
    ∀ᶠ a in l ×ˢ 𝓝[ball 0 1] p, t * (f a.1 a.2).im < M := by
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h₀
  obtain ⟨R', hR', hsub'⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hF.subset (sdiff_subset (s := F) (t := {p}))).isClosed.isOpen_compl.mem_nhds
      (show p ∉ F \ {p} by simp))
  set r := min (min (1 / 2) (R / 2)) R'
  have hr : 0 < r := lt_min (lt_min one_half_pos (half_pos hR)) hR'
  have hr1 : r < 1 :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt one_half_lt_one
  have hrR : r < R := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hR)
  have hS : (closedBall (0 : ℂ) 1 ∩ closedBall p r) \ {p} ⊆ closedBall 0 1 \ F := fun y hy =>
    ⟨hy.1.1, fun h => hsub' (closedBall_subset_closedBall (min_le_right _ _) hy.1.2) ⟨h, hy.2⟩⟩
  have harcS : closedBall (0 : ℂ) 1 ∩ sphere p r ⊆ closedBall 0 1 \ F := fun y hy =>
    hS ⟨⟨hy.1, sphere_subset_closedBall hy.2⟩, fun h => hr.ne (by
      simpa [mem_singleton_iff.1 h] using hy.2)⟩
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    ((isCompact_closedBall (0 : ℂ) 1).inter_right isClosed_sphere)).1 (hlim.mono harcS)
  refine eventually_prod_iff.2 ⟨_, Metric.tendstoUniformlyOn_iff.1 hu (1 / 2) one_half_pos,
    _, inter_mem_nhdsWithin (ball (0 : ℂ) 1) (ball_mem_nhds p hr), fun {i} hi {z} hz => ?_⟩
  refine lt_of_le_of_lt (im_le_of_arc (hf i).contDiffOn ((hf i).mono (hk i)).almost (hf i).re_mem
    hp hr hr1 ((hf i).continuousOn.mono hS) (fun w hw => ?_) ht (hend i) (M := M - 1 / 2)
    (fun w hw hwr => ?_) hz) (by linarith)
  · have hw' := hS ⟨⟨sphere_subset_closedBall hw.1.1, hw.1.2⟩, hw.2⟩
    rw [(hf i).re_edge w ⟨hw.1.1, hw'.2⟩]
    exact hg01 w ⟨hw.1.1, hw'.2⟩
  · have hw2 := hsub ⟨mem_ball.2 (hwr.trans_lt hrR), harcS ⟨hw, mem_sphere.2 hwr⟩⟩
    simp only [mem_ofPred_eq] at hw2
    have h3 := (abs_im_le_norm _).trans ((dist_eq_norm _ _).symm.trans_lt
      (hi w ⟨hw, mem_sphere.2 hwr⟩)).le
    rw [sub_im, abs_le] at h3
    rcases ht with rfl | rfl <;> linarith [h3.1, h3.2]

end FloerTheory.BorderedNice
