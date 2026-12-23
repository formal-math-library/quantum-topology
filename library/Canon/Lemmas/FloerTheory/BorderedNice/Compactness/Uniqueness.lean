/-
Holomorphic models are determined by the real part on the circle and the height at the centre.
-/
import Canon.Lemmas.FloerTheory.BorderedNice.Compactness.Subsequence
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Uniqueness of the limit

A holomorphic function on the disc, continuous up to the circle off finitely many points, whose
real part is bounded and vanishes on the circle off those points is an imaginary constant: against
a small power of the distances to the points the maximum principle bounds its exponential by one.
So two holomorphic disc models with the same edge values differ by an imaginary constant.

## Main results

* `FloerTheory.BorderedNice.eq_I_mul_of_re_eq_zero`: the imaginary constant.
* `FloerTheory.BorderedNice.IsDiscModel.eq_of_im_eq`: two holomorphic models.
-/

open Set Filter Topology Metric Complex
open scoped ComplexConjugate

noncomputable section

namespace FloerTheory.BorderedNice

/-- At a point `z ≠ c` of the closed disc, `c` on the circle, the factor `1 - conj c z` has
positive real part. -/
theorem re_one_sub_conj_mul_pos {c z : ℂ} (hc : ‖c‖ = 1) (hz : ‖z‖ ≤ 1) (hne : z ≠ c) :
    0 < (1 - conj c * z).re := by
  have hn : ‖conj c * z‖ ≤ 1 := by rwa [norm_mul, Complex.norm_conj, hc, one_mul]
  have h1 : (conj c * z).re ≤ 1 := (Complex.re_le_norm _).trans hn
  rw [Complex.sub_re, Complex.one_re, sub_pos]
  refine lt_of_le_of_ne h1 fun he => hne ?_
  have h2 : (conj c * z).im = 0 := by
    have h := Complex.normSq_eq_norm_sq (conj c * z)
    rw [Complex.normSq_apply, he] at h
    nlinarith [norm_nonneg (conj c * z)]
  have h3 : conj c * z = 1 := Complex.ext (by simp [he]) (by simp [h2])
  have hcc : c * conj c = 1 := by rw [mul_conj', hc]; simp
  calc z = c * (conj c * z) := by rw [← mul_assoc, hcc, one_mul]
    _ = c := by rw [h3, mul_one]

/-- **The maximum principle off finitely many points of the circle.** -/
theorem re_nonpos_of_re_eq_zero {h : ℂ → ℂ} {F : Set ℂ} (hF : F.Finite) (hF1 : F ⊆ sphere 0 1)
    (hd : DifferentiableOn ℂ h (ball 0 1)) (hc : ContinuousOn h (closedBall 0 1 \ F)) {B : ℝ}
    (hb : ∀ z ∈ ball (0 : ℂ) 1, (h z).re ≤ B)
    (he : ∀ z ∈ sphere (0 : ℂ) 1 \ F, (h z).re = 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (h z).re ≤ 0 := by
  classical
  have hFball : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 → w ∉ F := fun {w} hw hwF =>
    (mem_ball_zero_iff.1 hw).ne (mem_sphere_zero_iff_norm.1 (hF1 hwF))
  have hb' : ∀ w ∈ closedBall (0 : ℂ) 1 \ F, (h w).re ≤ max B 0 := fun w hw => by
    rcases (mem_closedBall_zero_iff.1 hw.1).lt_or_eq with h1 | h1
    · exact (hb w (mem_ball_zero_iff.2 h1)).trans (le_max_left _ _)
    · exact (he w ⟨mem_sphere_zero_iff_norm.2 h1, hw.2⟩).trans_le (le_max_right _ _)
  set T := hF.toFinset
  set base : ℂ → ℂ → ℂ := fun c w => (1 - conj c * w) / 2
  have hT1 : ∀ c ∈ T, ‖c‖ = 1 := fun c hc =>
    mem_sphere_zero_iff_norm.1 (hF1 (hF.mem_toFinset.1 hc))
  have hbase : ∀ c ∈ T, ∀ w ∈ closedBall (0 : ℂ) 1, ‖base c w‖ ≤ 1 := fun c hc w hw => by
    simp only [base, norm_div, Complex.norm_ofNat]
    rw [div_le_one two_pos]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_conj, hT1 c hc, one_mul]
    linarith [mem_closedBall_zero_iff.1 hw]
  have key : ∀ δ > (0 : ℝ), Real.exp (h z).re * ∏ c ∈ T, ‖base c z‖ ^ δ ≤ 1 := by
    intro δ hδ
    set P : ℂ → ℂ := fun w => ∏ c ∈ T, base c w ^ (δ : ℂ)
    have hPn : ∀ w, ‖P w‖ = ∏ c ∈ T, ‖base c w‖ ^ δ := fun w => by
      simp only [P, norm_prod, Complex.norm_cpow_real]
    have hPle : ∀ w ∈ closedBall (0 : ℂ) 1, ‖P w‖ ≤ 1 := fun w hw => by
      rw [hPn]
      exact Finset.prod_le_one (fun c _ => Real.rpow_nonneg (norm_nonneg _) _)
        fun c hc => Real.rpow_le_one (norm_nonneg _) (hbase c hc w hw) hδ.le
    have hPc : ContinuousOn P (closedBall 0 1) := by
      refine continuousOn_finsetProd _ fun c hc w hw => ?_
      have hb0 : Continuous (base c) := by fun_prop
      rcases eq_or_ne w c with rfl | hne
      · have h0 : base w w = 0 := by simp [base, mul_comm (conj w), mul_conj', hT1 w hc]
        exact ((Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp [h0]))
          (by simpa using hδ)).comp hb0.continuousAt).continuousWithinAt
      · refine ((continuousAt_cpow_const (Or.inl ?_)).comp hb0.continuousAt).continuousWithinAt
        simp only [base, Complex.div_ofNat_re]
        linarith [re_one_sub_conj_mul_pos (hT1 c hc) (mem_closedBall_zero_iff.1 hw) hne]
    set G : ℂ → ℂ := fun w => if w ∈ F then 0 else Complex.exp (h w) * P w
    have hGd : DifferentiableOn ℂ G (ball 0 1) := by
      refine DifferentiableOn.congr (f := fun w => Complex.exp (h w) * P w) (hd.cexp.mul ?_)
        fun w hw => if_neg (hFball hw)
      refine DifferentiableOn.fun_finsetProd fun c hc w hw => ?_
      refine (DifferentiableAt.cpow_const (by fun_prop) (Or.inl ?_)).differentiableWithinAt
      simp only [base, Complex.div_ofNat_re]
      linarith [re_one_sub_conj_mul_pos (hT1 c hc) (mem_ball_zero_iff.1 hw).le
        fun e => (mem_ball_zero_iff.1 hw).ne (e ▸ hT1 c hc)]
    have hGc : ContinuousOn G (closedBall 0 1) := by
      intro w hw
      by_cases hwF : w ∈ F
      · have hP0 : P w = 0 := Finset.prod_eq_zero (hF.mem_toFinset.2 hwF) (by
          have h0 : base w w = 0 := by
            simp [base, mul_comm (conj w), mul_conj', mem_sphere_zero_iff_norm.1 (hF1 hwF)]
          rw [h0, Complex.zero_cpow]
          simpa using hδ.ne')
        show Tendsto G (𝓝[closedBall 0 1] w) (𝓝 (G w))
        rw [show G w = 0 from if_pos hwF, tendsto_zero_iff_norm_tendsto_zero]
        have hlim := ((hPc w hw).norm.const_mul (Real.exp (max B 0))).tendsto
        simp only [hP0, norm_zero, mul_zero] at hlim
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
        filter_upwards [self_mem_nhdsWithin] with v hv
        simp only [G]
        split_ifs with hvF
        · rw [norm_zero]; positivity
        · rw [norm_mul, Complex.norm_exp]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hb' v ⟨hv, hvF⟩)) (norm_nonneg _)
      · have hS : closedBall (0 : ℂ) 1 \ F ∈ 𝓝[closedBall 0 1] w :=
          inter_mem_nhdsWithin _ (hF.isClosed.isOpen_compl.mem_nhds hwF)
        refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hS
        exact ((hc.cexp w ⟨hw, hwF⟩).mul ((hPc w hw).mono sdiff_subset)).congr
          (fun v hv => if_neg hv.2) (if_neg hwF)
    have hG : ‖G z‖ ≤ 1 := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball 0 1) isBounded_ball
        ⟨hGd, by rwa [closure_ball (0 : ℂ) one_ne_zero]⟩ (fun w hw => ?_) (subset_closure hz)
      rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
      simp only [G]
      split_ifs with hwF
      · simp
      · rw [norm_mul, Complex.norm_exp, he w ⟨hw, hwF⟩, Real.exp_zero, one_mul]
        exact hPle w (sphere_subset_closedBall hw)
    simp only [G, if_neg (hFball hz), norm_mul, Complex.norm_exp, hPn] at hG
    exact hG
  have hpos : ∀ c ∈ T, 0 < ‖base c z‖ := fun c hc => by
    refine norm_pos_iff.2 fun h0 => ?_
    have := re_one_sub_conj_mul_pos (hT1 c hc) (mem_ball_zero_iff.1 hz).le
      fun e => (mem_ball_zero_iff.1 hz).ne (e ▸ hT1 c hc)
    simp only [base, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false] at h0
    rw [h0] at this
    simp at this
  have hlim : Tendsto (fun δ : ℝ => Real.exp (h z).re * ∏ c ∈ T, ‖base c z‖ ^ δ) (𝓝[>] 0)
      (𝓝 (Real.exp (h z).re * ∏ c ∈ T, ‖base c z‖ ^ (0 : ℝ))) :=
    ((tendsto_finsetProd _ fun c hc =>
      ((Real.continuousAt_const_rpow (hpos c hc).ne').tendsto)).const_mul _).mono_left
        nhdsWithin_le_nhds
  have h1 := le_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun δ hδ => key δ hδ)
  simp only [Real.rpow_zero, Finset.prod_const_one, mul_one, Real.exp_le_one_iff] at h1
  exact h1

/-- **The imaginary constant.** -/
theorem eq_I_mul_of_re_eq_zero {h : ℂ → ℂ} {F : Set ℂ} (hF : F.Finite) (hF1 : F ⊆ sphere 0 1)
    (hd : DifferentiableOn ℂ h (ball 0 1)) (hc : ContinuousOn h (closedBall 0 1 \ F)) {B : ℝ}
    (hb : ∀ z ∈ ball (0 : ℂ) 1, |(h z).re| ≤ B)
    (he : ∀ z ∈ sphere (0 : ℂ) 1 \ F, (h z).re = 0) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1 \ F) : h z = (h 0).im * I := by
  have hre : ∀ w ∈ ball (0 : ℂ) 1, (h w).re = 0 := fun w hw => by
    have h1 := re_nonpos_of_re_eq_zero hF hF1 hd hc (fun v hv => (abs_le.1 (hb v hv)).2) he hw
    have h2 := re_nonpos_of_re_eq_zero hF hF1 hd.neg hc.neg (B := B)
      (fun v hv => by simp only [Pi.neg_apply, neg_re]; linarith [(abs_le.1 (hb v hv)).1])
      (fun v hv => by simp [he v hv]) hw
    simp only [Pi.neg_apply, neg_re] at h2
    linarith
  have hball : ∀ w ∈ ball (0 : ℂ) 1, h w = h 0 := fun w hw => by
    obtain ⟨a, ha⟩ | ho := (hd.analyticOnNhd isOpen_ball).is_constant_or_isOpen
      (convex_ball (0 : ℂ) 1).isPreconnected
    · exact (ha w hw).trans (ha 0 (mem_ball_self one_pos)).symm
    · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (ho _ Subset.rfl isOpen_ball) (h 0)
        (mem_image_of_mem _ (mem_ball_self one_pos))
      obtain ⟨v, hv, hv'⟩ := hsub (show h 0 + ((r / 2 : ℝ) : ℂ) ∈ ball (h 0) r by
        simp [abs_of_pos hr, hr])
      have := congrArg Complex.re hv'
      simp [hre v hv, hre 0 (mem_ball_self one_pos)] at this
      linarith
  have h0 : h 0 = (h 0).im * I :=
    Complex.ext (by simp [hre 0 (mem_ball_self one_pos)]) (by simp)
  have hsub : closedBall (0 : ℂ) 1 \ F ⊆ closure (ball 0 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact sdiff_subset
  rw [← h0]
  refine (Set.EqOn.of_subset_closure hball hc continuousOn_const
    (fun w hw => ⟨ball_subset_closedBall hw, fun hwF =>
      (mem_ball_zero_iff.1 hw).ne (mem_sphere_zero_iff_norm.1 (hF1 hwF))⟩) hsub) hz

/-- **Two holomorphic models** with the same height at the centre are equal. -/
theorem IsDiscModel.eq_of_im_eq {F : Set ℂ} (hF : F.Finite) (hF1 : F ⊆ sphere 0 1) {g : ℂ → ℝ}
    {f f' : ℂ → ℂ} (hc : ContinuousOn f (closedBall 0 1 \ F))
    (hd : DifferentiableOn ℂ f (ball 0 1)) (hre : ∀ z ∈ ball (0 : ℂ) 1, (f z).re ∈ Icc (0 : ℝ) 1)
    (he : ∀ z ∈ sphere (0 : ℂ) 1 \ F, (f z).re = g z) (hf' : IsDiscModel F g 0 f')
    (hd' : DifferentiableOn ℂ f' (ball 0 1)) (h0 : (f 0).im = (f' 0).im) :
    EqOn f f' (closedBall 0 1 \ F) := fun z hz => by
  have := eq_I_mul_of_re_eq_zero hF hF1 (hd.sub hd') (hc.sub hf'.continuousOn) (B := 1)
    (fun w hw => abs_le.2 ⟨by simp; linarith [(hre w hw).1, (hf'.re_mem w hw).2],
      by simp; linarith [(hre w hw).2, (hf'.re_mem w hw).1]⟩)
    (fun w hw => by simp [he w hw, hf'.re_edge w hw]) hz
  simpa [h0, sub_eq_zero] using this

end FloerTheory.BorderedNice
