/-
The mean over a circle of a function with a lower bound on the Laplacian.
-/
import Canon.Lemmas.FloerAnalysis.NICE.DiskDirichlet
import Canon.Lemmas.Manifold.LeviFormMaximum

/-!
# Mean values and the Laplacian

The mean of a function over a circle exceeds the value at the centre by at least `c R² / 4` if the
Laplacian on the disc is at least `c`.  The function may fail to be differentiable at finitely many
points as long as it is continuous there.  Conversely such an inequality for all small circles
bounds the Laplacian at the centre from below.

## Main results

* `FloerAnalysis.le_circleAverage_of_le_laplacian`
* `FloerAnalysis.le_laplacian_of_le_circleAverage`
-/

open Complex InnerProductSpace Laplacian Metric Real Topology Filter Set

namespace FloerAnalysis

/-- At a local maximum the second derivatives are not positive. -/
theorem _root_.IsLocalMax.fderiv_fderiv_apply_nonpos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {x : E} (h : IsLocalMax f x) (hf : ContDiffAt ℝ 2 f x) (v : E) :
    fderiv ℝ (fderiv ℝ f) x v v ≤ 0 := by
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hc : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using (hl 0).continuousAt.tendsto
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun t : ℝ => f (x + t • v))
      (fderiv ℝ f (x + t • v) v) t := by
    filter_upwards [hc.eventually (hf.eventually (by simp))] with t ht
    exact (ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hl t)
  have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • v) v) (fderiv ℝ (fderiv ℝ f) x v v) 0 := by
    have h3 : HasFDerivAt (fun y => fderiv ℝ f y v) ((fderiv ℝ (fderiv ℝ f) x).flip v)
        (x + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      have := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
      simpa using this.clm_apply (hasFDerivAt_const v x)
    exact h3.comp_hasDerivAt (0 : ℝ) (hl 0)
  have h4 : IsLocalMax (fun t : ℝ => f (x + t • v)) 0 := by
    filter_upwards [hc.eventually h] with t ht
    simpa using ht
  exact (h4.eq_zero_and_nonpos_of_hasDerivAt h1 h2).2

/-- At a local maximum the Laplacian is not positive. -/
theorem _root_.IsLocalMax.laplacian_nonpos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {x : E} (h : IsLocalMax f x)
    (hf : ContDiffAt ℝ 2 f x) : Δ f x ≤ 0 := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_apply]
  exact Finset.sum_nonpos fun i _ => h.fderiv_fderiv_apply_nonpos hf _

/-- The Laplacian of the square of the absolute value. -/
theorem laplacian_normSq (z : ℂ) : Δ (fun z : ℂ => ‖z‖ ^ 2) z = 4 := by
  have h : fderiv ℝ (fun z : ℂ => ‖z‖ ^ 2) = ⇑((2 : ℝ) • innerSL ℝ (E := ℂ)) := funext fun z => by
    ext v
    simp [(hasStrictFDerivAt_norm_sq z).hasFDerivAt.fderiv, mul_add]
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply]
  rw [h, ContinuousLinearMap.fderiv]
  change (2 : ℝ) * inner ℝ (1 : ℂ) 1 + 2 * inner ℝ I I = 4
  simp
  norm_num

/-- A continuous function on a closed disc, twice differentiable in its interior off a finite set
with Laplacian at least `c`, has a mean over the boundary circle that exceeds its value at the
centre by at least `c R² / 4`. -/
theorem le_circleAverage_of_le_laplacian {k : ℂ → ℝ} {F : Set ℂ} {R c : ℝ} (hF : F.Finite)
    (hR : 0 < R) (hk : ContinuousOn k (closedBall 0 R))
    (hd : ∀ z ∈ ball 0 R, z ∉ F → ContDiffAt ℝ 2 k z ∧ c ≤ Δ k z) :
    k 0 + c * R ^ 2 / 4 ≤ circleAverage k 0 R := by
  obtain ⟨u, huc, huh, hus⟩ :=
    exists_harmonicOnNhd_eqOn_sphere hR (hk.mono sphere_subset_closedBall)
  have hu0 : circleAverage k 0 R = u 0 := by
    have h := (HarmonicContOnCl.mk_ball huh huc)
    rw [← abs_of_pos hR] at h hus
    rw [← h.circleAverage_eq]
    exact circleAverage_congr_sphere hus.symm
  rw [hu0]
  set q : ℂ → ℝ := fun z => k z + c / 4 * (R ^ 2 - ‖z‖ ^ 2) - u z with hq
  have hqc : ContinuousOn q (closedBall 0 R) := by fun_prop
  suffices h : q 0 ≤ 0 by
    simp only [hq, norm_zero] at h
    linarith
  by_contra! h0
  -- a point where the difference is positive, off the exceptional set
  obtain ⟨z₀, ⟨hz₀, hqz₀⟩, hz₀F⟩ : ({z | z ∈ ball 0 R ∧ 0 < q z} \ F).Nonempty :=
    ((infinite_of_mem_nhds (0 : ℂ) (inter_mem (ball_mem_nhds 0 hR) ((hqc.continuousAt
      (closedBall_mem_nhds 0 hR)).eventually (lt_mem_nhds h0)))).sdiff hF).nonempty
  -- a holomorphic function with zeros at the exceptional points
  set G : Finset ℂ := (hF.inter_of_left (ball 0 R)).toFinset with hG
  have hGm : ∀ a, a ∈ G ↔ a ∈ F ∧ a ∈ ball 0 R := fun a => by simp [hG]
  set p : ℂ → ℂ := fun z => ∏ a ∈ G, (z - a) / (2 * R : ℝ) with hp
  have hp0 : ∀ z, p z = 0 ↔ z ∈ G := fun z => by
    simp [hp, Finset.prod_eq_zero_iff, sub_eq_zero, hR.ne']
  have hp1 : ∀ z ∈ closedBall (0 : ℂ) R, ‖p z‖ ≤ 1 := fun z hz => by
    rw [hp, norm_prod]
    refine Finset.prod_le_one (fun a _ => norm_nonneg _) fun a ha => ?_
    have h1 := mem_closedBall_zero_iff.1 hz
    have h2 := mem_ball_zero_iff.1 ((hGm a).1 ha).2
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_le_one (by positivity)]
    exact (norm_sub_le z a).trans (by linarith)
  set A := R ^ 2 - ‖z₀‖ ^ 2 - Real.log ‖p z₀‖ with hA
  set ε := q z₀ / (2 * (|A| + 1)) with hε
  have hε0 : 0 < ε := by positivity
  set L : ℂ → ℝ := fun z => q z + ε * (‖z‖ ^ 2 - R ^ 2) + ε * Real.log ‖p z‖ with hL
  set E : ℂ → ℝ := fun z => Real.exp (q z + ε * (‖z‖ ^ 2 - R ^ 2)) * ‖p z‖ ^ ε with hE
  have hEL : ∀ z, z ∉ G → E z = Real.exp (L z) := fun z hz => by
    rw [hE, hL]
    simp only
    rw [Real.rpow_def_of_pos (norm_pos_iff.2 (mt (hp0 z).1 hz)), ← Real.exp_add,
      mul_comm ε (Real.log _)]
  have hz₀G : z₀ ∉ G := fun h => hz₀F ((hGm z₀).1 h).1
  have hLz₀ : 0 < L z₀ := by
    have h1 : ε * A ≤ q z₀ / 2 := by
      rw [hε, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [le_abs_self A]
    have h2 : L z₀ = q z₀ - ε * A := by rw [hL, hA]; ring
    linarith
  have hEc : ContinuousOn E (closedBall 0 R) := by
    refine (hqc.add (by fun_prop)).rexp.mul ?_
    have hpc : Continuous p := by fun_prop
    exact (hpc.norm.rpow_const fun z => Or.inr hε0.le).continuousOn
  obtain ⟨z₁, hz₁, hmax⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMaxOn
    (nonempty_closedBall.2 hR.le) hEc
  have hE1 : 1 < E z₁ := by
    refine lt_of_lt_of_le ?_ (hmax (ball_subset_closedBall hz₀))
    rw [hEL z₀ hz₀G]
    exact Real.one_lt_exp_iff.2 hLz₀
  have hz₁G : z₁ ∉ G := fun h => by
    have : E z₁ = 0 := by simp [hE, (hp0 z₁).2 h, Real.zero_rpow hε0.ne']
    linarith
  have hz₁b : z₁ ∈ ball 0 R := by
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hz₁) with h | h
    · exact mem_ball_zero_iff.2 h
    exfalso
    have hq0 : q z₁ = 0 := by
      simp only [hq, h, sub_self, mul_zero, add_zero]
      rw [hus (mem_sphere_zero_iff_norm.2 h), sub_self]
    have : E z₁ ≤ 1 := by
      simp only [hE, hq0, h, sub_self, mul_zero, add_zero, Real.exp_zero, one_mul]
      exact Real.rpow_le_one (norm_nonneg _) (hp1 z₁ hz₁) hε0.le
    linarith
  have hz₁F : z₁ ∉ F := fun h => hz₁G ((hGm z₁).2 ⟨h, hz₁b⟩)
  -- the logarithm has a local maximum there, but its Laplacian is positive
  have hLmax : IsLocalMax L z₁ := by
    have h1 : ∀ᶠ z in 𝓝 z₁, z ∉ G := G.finite_toSet.isClosed.isOpen_compl.mem_nhds hz₁G
    filter_upwards [h1, closedBall_mem_nhds_of_mem hz₁b] with z hzG hz
    have h2 := hmax hz
    simp only [mem_ofPred_eq, hEL z hzG, hEL z₁ hz₁G] at h2
    exact Real.exp_le_exp.1 h2
  have hlog : HarmonicAt (fun z => Real.log ‖p z‖) z₁ :=
    AnalyticAt.harmonicAt_log_norm (by fun_prop) (mt (hp0 z₁).1 hz₁G)
  have hH : HarmonicAt (ε • (fun z => Real.log ‖p z‖) - u) z₁ := (hlog.const_smul).sub (huh z₁ hz₁b)
  obtain ⟨hk2, hkΔ⟩ := hd z₁ hz₁b hz₁F
  set N : ℂ → ℝ := fun z => ‖z‖ ^ 2 with hN
  set H : ℂ → ℝ := ε • (fun z => Real.log ‖p z‖) - u
  have hn : ContDiffAt ℝ 2 N z₁ := (contDiff_norm_sq ℝ).contDiffAt
  have hLeq : L = k + (ε - c / 4) • N + H + fun _ => (c / 4 - ε) * R ^ 2 := by
    funext z
    simp only [hL, hq, hN, H, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hs : ContDiffAt ℝ 2 ((ε - c / 4) • N) z₁ := hn.const_smul (ε - c / 4)
  have hks : ContDiffAt ℝ 2 (k + (ε - c / 4) • N) z₁ := hk2.add hs
  have hksH : ContDiffAt ℝ 2 (k + (ε - c / 4) • N + H) z₁ := hks.add hH.1
  have h1 := hLmax.laplacian_nonpos (hLeq ▸ hksH.add contDiffAt_const)
  rw [hLeq, hksH.laplacian_add contDiffAt_const, hks.laplacian_add hH.1, hk2.laplacian_add hs,
    laplacian_smul _ hn, laplacian_normSq, hH.2.self_of_nhds, laplacian_const] at h1
  simp only [smul_eq_mul, Pi.zero_apply] at h1
  linarith

/-- The Laplacian of a twice continuously differentiable function is continuous. -/
theorem continuousAt_laplacian {k : ℂ → ℝ} {z : ℂ} (hk : ContDiffAt ℝ 2 k z) :
    ContinuousAt (Δ k) z := by
  have h : ContinuousAt (fderiv ℝ (fderiv ℝ k)) z :=
    ((hk.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply]
  exact ((h.clm_apply continuousAt_const).clm_apply continuousAt_const).add
    ((h.clm_apply continuousAt_const).clm_apply continuousAt_const)

/-- If the means over all small circles exceed the value at the centre by at least `c R² / 4`, the
Laplacian at the centre is at least `c`. -/
theorem le_laplacian_of_le_circleAverage {k : ℂ → ℝ} {c : ℝ} (hk : ContDiffAt ℝ 2 k 0)
    (h : ∀ᶠ R in 𝓝[>] (0 : ℝ), k 0 + c * R ^ 2 / 4 ≤ circleAverage k 0 R) : c ≤ Δ k 0 := by
  by_contra! hc
  obtain ⟨c', h1, h2⟩ := exists_between hc
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hk.eventually (by simp)).and
    ((continuousAt_laplacian hk).eventually (gt_mem_nhds h1)))
  obtain ⟨R, hR, hR0, hRr⟩ := (h.and (Ioo_mem_nhdsGT hr)).exists
  have hsub : closedBall (0 : ℂ) R ⊆ ball 0 r := closedBall_subset_ball hRr
  have hkc : ContinuousOn k (closedBall 0 R) := fun z hz =>
    (hball z (hsub hz)).1.continuousAt.continuousWithinAt
  have h3 := le_circleAverage_of_le_laplacian (k := -k) (c := -c') finite_empty hR0 hkc.neg
    fun z hz _ => by
      obtain ⟨h4, h5⟩ := hball z (hsub (ball_subset_closedBall hz))
      exact ⟨h4.neg, by rw [laplacian_neg]; exact (neg_le_neg h5.le)⟩
  have h6 : circleAverage (-k) 0 R = -circleAverage k 0 R := by
    simpa using circleAverage_smul (f := k) (c := (0 : ℂ)) (R := R) (a := (-1 : ℝ))
  rw [h6, Pi.neg_apply] at h3
  nlinarith [sq_pos_of_pos hR0]

end FloerAnalysis
