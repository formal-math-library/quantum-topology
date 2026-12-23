/-
Maps with a small tail in the range of a first order operator on the punctured strip.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Setting
import Canon.Lemmas.FloerAnalysis.CR.ModelCokernel
import Canon.Lemmas.FloerAnalysis.LP.PlaneDensity
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedDecay

/-!
# Cutting off a map with a small tail

A map of class `C¹` on the strip without the punctures, real on the edges, whose first order
equation has an `L^p` value and which is dominated in `L^p` near the ends, gives a value in the
range of the operator on sections as soon as that range is closed: the map times cut-offs with
differentials bounded by the square root of the weight are sections, and their values converge to
the given one by dominated convergence.

## Main results

* `FloerTheory.RectangleSigns.mem_range_of_tail`.
-/

open Set MeasureTheory Filter Topology HeegaardFloer FloerAnalysis
open FloerAnalysis.Punctured (puncturedStrip unscale scale scale_spec HasPuncturedDecay)
open scoped Real ENNReal ContDiff

noncomputable section

namespace FloerTheory.RectangleSigns

variable {C : Finset ℝ} {d : ℕ}

/-- The square root of the weight dominates the derivative of each coordinate at a puncture. -/
theorem norm_cornerDeriv_le_unscale {c : ℝ} (hc : c ∈ C) (x : ℝ × ℝ) :
    ‖cornerDeriv c (Complex.equivRealProdCLM.symm x)‖ ≤ unscale C x :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_of_le zero_le_one
    (Finset.single_le_sum (f := fun e =>
      ‖cornerDeriv e (Complex.equivRealProdCLM.symm x)‖ ^ 2) (fun _ _ => sq_nonneg _) hc))

/-- The differential of a cutoff at a puncture, between a modulus and its double, is a multiple of
the derivative of the coordinate there, with one multiple for all moduli. -/
theorem exists_norm_fderiv_punctureCut_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (c a : ℝ), 0 < a → ∀ x : ℝ × ℝ,
      ‖fderiv ℝ (punctureCut (profile a (2 * a)) c) x‖ ≤
          K * ‖cornerDeriv c (Complex.equivRealProdCLM.symm x)‖ ∧
        (fderiv ℝ (punctureCut (profile a (2 * a)) c) x ≠ 0 →
          cornerSize c (Complex.equivRealProdCLM.symm x) ≤ 2 * a) := by
  obtain ⟨S, hS⟩ : ∃ S, ∀ t, |deriv Real.smoothTransition t| ≤ S := by
    refine (Real.smoothTransition.contDiff.continuous_deriv (n := 1) le_rfl)
      |>.bounded_above_of_compact_support
        (HasCompactSupport.intro (isCompact_Icc (a := 0) (b := 1)) fun x hx => ?_)
    rcases not_and_or.1 hx with h | h
    · have e : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        (eventually_lt_nhds (not_le.1 h)).mono fun y hy =>
          Real.smoothTransition.zero_of_nonpos hy.le
      rw [e.deriv_eq, deriv_const]
    · have e : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
        (eventually_gt_nhds (not_le.1 h)).mono fun y hy =>
          Real.smoothTransition.one_of_one_le hy.le
      rw [e.deriv_eq, deriv_const]
  set S₀ := ‖(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS 0)
  refine ⟨4 * S * (π * S₀), by positivity, fun c a ha x => ?_⟩
  set z := Complex.equivRealProdCLM.symm x with hz
  have hab : a < 2 * a := by linarith
  have hK : 0 ≤ 4 * S * (π * S₀) * ‖cornerDeriv c z‖ := by positivity
  rcases lt_or_ge (2 * a) (cornerSize c z) with hb | hb
  · rw [(Punctured.punctureCut_eventually_eq_zero hab hb).fderiv_eq, fderiv_fun_const]
    exact ⟨by simpa using hK, fun h => absurd rfl h⟩
  refine ⟨?_, fun _ => hb⟩
  rcases lt_or_ge (cornerSize c z) a with hlt | hge
  · have h1 : punctureCut (profile a (2 * a)) c =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [(isOpen_lt (contDiff_cornerSize c).continuous
        (continuous_const (y := a))).mem_nhds hlt] with y hy
      exact profile_of_le hab hy.le
    rw [h1.fderiv_eq, fderiv_fun_const]
    simpa using hK
  set e := cornerExp c z with he
  have hG : HasFDerivAt (fun y => cornerExp c (Complex.equivRealProdCLM.symm y) - 1)
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (e * (π * Complex.I))).restrictScalars ℝ).comp
        (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)) x := by
    have h : HasDerivAt (fun w => cornerExp c w - 1) (e * (π * Complex.I)) z := by
      simpa [cornerExp, he] using!
        ((((hasDerivAt_id z).sub_const (c * Complex.I : ℂ)).const_mul
          (π * Complex.I : ℂ)).cexp).sub_const 1
    exact (h.hasFDerivAt.restrictScalars ℝ).comp x Complex.equivRealProdCLM.symm.hasFDerivAt
  set G' := ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
    (e * (π * Complex.I))).restrictScalars ℝ).comp
      (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)
  have hsz : ∀ w, cornerSize c w = ‖cornerExp c w - 1‖ ^ 2 := fun w =>
    Complex.normSq_eq_norm_sq _
  have hP : HasDerivAt (profile a (2 * a))
      (-(deriv Real.smoothTransition ((‖e - 1‖ ^ 2 - a) / (2 * a - a)) * (1 / (2 * a - a))))
      (‖e - 1‖ ^ 2) := by
    have h0 : HasDerivAt (fun t : ℝ => (t - a) / (2 * a - a)) (1 / (2 * a - a)) (‖e - 1‖ ^ 2) :=
      ((hasDerivAt_id _).sub_const a).div_const _
    exact ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp
      _ h0 |>.const_sub 1
  have hd := hP.comp_hasFDerivAt x hG.norm_sq
  rw [show punctureCut (profile a (2 * a)) c = fun y =>
    profile a (2 * a) (‖cornerExp c (Complex.equivRealProdCLM.symm y) - 1‖ ^ 2) from
      funext fun y => congrArg (profile a (2 * a)) (hsz _)]
  refine hd.fderiv ▸ ?_
  have hne : 0 < ‖e - 1‖ := by
    have := ha.trans_le hge
    rw [hsz] at this
    exact lt_of_le_of_ne (norm_nonneg _) fun h => by simp [e, ← h] at this
  have hG' : ‖G'‖ ≤ π * ‖e‖ * S₀ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_smulRight_apply,
      norm_one, one_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_comm]
  have hin : ‖(2 • (innerSL ℝ (e - 1)).comp G' : ℝ × ℝ →L[ℝ] ℝ)‖ ≤
      2 * (‖e - 1‖ * (π * ‖e‖ * S₀)) := by
    rw [two_smul]
    refine (norm_add_le _ _).trans ?_
    have := (ContinuousLinearMap.opNorm_comp_le (innerSL ℝ (e - 1)) G').trans
      (mul_le_mul (innerSL_apply_norm (𝕜 := ℝ) (e - 1)).le hG' (norm_nonneg _) (norm_nonneg _))
    linarith
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, show 2 * a - a = a by ring,
    abs_of_nonneg (one_div_nonneg.2 ha.le), show cornerDeriv c z = e / (1 - e) from rfl, norm_div,
    norm_sub_rev 1 e]
  calc |deriv Real.smoothTransition ((‖e - 1‖ ^ 2 - a) / a)| * (1 / a) * _
      ≤ S * (1 / a) * (2 * (‖e - 1‖ * (π * ‖e‖ * S₀))) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right (hS _) (by positivity)) hin (norm_nonneg _)
          (by positivity)
    _ = 2 * S * (π * S₀) * (‖e‖ / ‖e - 1‖) * (‖e - 1‖ ^ 2 / a) := by field_simp
    _ ≤ 2 * S * (π * S₀) * (‖e‖ / ‖e - 1‖) * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_iff₀ ha]
        exact hsz z ▸ hb
    _ = _ := by ring

/-- The modulus of the cut-off number `n`. -/
def tailSize (n : ℕ) : ℝ :=
  (1 / 2) ^ n / 64

/-- The cut-off number `n`: zero near the punctures and high up or low down, one further away from
them as `n` grows. -/
def tailCut (C : Finset ℝ) (n : ℕ) (x : ℝ × ℝ) : ℝ :=
  mainCut (profile (tailSize n) (2 * tailSize n)) C x * timeCutoff n x.2

/-- The modulus is positive and its double small. -/
theorem tailSize_spec (n : ℕ) : 0 < tailSize n ∧ 2 * tailSize n ≤ 1 / 32 := by
  have h1 : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact ⟨by unfold tailSize; positivity, by unfold tailSize; linarith⟩

/-- The moduli tend to zero. -/
theorem tendsto_tailSize : Tendsto tailSize atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num)).div_const 64
  rw [zero_div] at h
  exact h

/-- The cut-off is smooth. -/
theorem contDiff_tailCut (C : Finset ℝ) (n : ℕ) : ContDiff ℝ ∞ (tailCut C n) :=
  (contDiff_mainCut (contDiff_profile _ _) C).mul ((timeCutoff_props.1 n).comp contDiff_snd)

/-- A cutoff away from the punctures is bounded by their number plus one. -/
theorem abs_mainCut_profile_le (C : Finset ℝ) (a b : ℝ) (x : ℝ × ℝ) :
    |mainCut (profile a b) C x| ≤ C.card + 1 := by
  have h0 : ∀ c ∈ C, punctureCut (profile a b) c x ∈ Icc (0 : ℝ) 1 := fun c _ =>
    profile_mem_Icc _ _ _
  have h1 : ∑ c ∈ C, punctureCut (profile a b) c x ≤ C.card := by
    simpa using Finset.sum_le_card_nsmul C _ 1 fun c hc => (h0 c hc).2
  have h2 := Finset.sum_nonneg fun c hc => (h0 c hc).1
  rw [mainCut, abs_le]
  constructor <;> linarith

/-- The cut-off is bounded by the number of punctures plus one. -/
theorem abs_tailCut_le (C : Finset ℝ) (n : ℕ) (x : ℝ × ℝ) : |tailCut C n x| ≤ C.card + 1 := by
  rw [tailCut, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (timeCutoff_props.2.2.1 n x.2)).trans
    (abs_mainCut_profile_le C _ _ x)

/-- The cut-off vanishes near each puncture and far up or down. -/
theorem tailCut_eventually_eq_zero (hC : IsSpaced C) (n : ℕ) {x : ℝ × ℝ}
    (h : (∃ c ∈ C, cornerSize c (Complex.equivRealProdCLM.symm x) < tailSize n) ∨
      (n : ℝ) < |x.2|) :
    tailCut C n =ᶠ[𝓝 x] fun _ => 0 := by
  obtain ⟨ha, hb⟩ := tailSize_spec n
  rcases h with ⟨c, hc, hlt⟩ | h
  · filter_upwards [Punctured.mainCut_eventually_eq_zero hC (by linarith)
      (by linarith : 2 * tailSize n ≤ 1 / 12) hc hlt] with y hy
    simp only [tailCut, hy, zero_mul]
  · filter_upwards [(isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).mem_nhds h]
      with y hy
    have h0 : timeCutoff n y.2 = 0 := by
      rcases lt_abs.1 (show (n : ℝ) < |y.2| from hy) with h | h
      · simp [timeCutoff, Real.smoothTransition.zero_of_nonpos (by linarith : (n : ℝ) - y.2 ≤ 0)]
      · simp [timeCutoff, Real.smoothTransition.zero_of_nonpos (by linarith : (n : ℝ) + y.2 ≤ 0)]
    simp only [tailCut, h0, mul_zero]

/-- At a point that is no puncture the cut-off is eventually one nearby. -/
theorem eventually_tailCut_eq_one {x : ℝ × ℝ} (hx : x ∈ puncturedStrip C) :
    ∀ᶠ n in atTop, tailCut C n =ᶠ[𝓝 x] fun _ => 1 := by
  have hpos : ∀ c ∈ C, 0 < cornerSize c (Complex.equivRealProdCLM.symm x) := fun c hc =>
    (Complex.normSq_nonneg _).lt_of_ne' (hx.2 c hc)
  have h1 : ∀ᶠ n in atTop, ∀ c ∈ C,
      2 * tailSize n < cornerSize c (Complex.equivRealProdCLM.symm x) :=
    C.eventually_all.2 fun c hc => by
      have := tendsto_tailSize.const_mul 2
      rw [mul_zero] at this
      exact this.eventually_lt_const (hpos c hc)
  filter_upwards [h1, eventually_gt_atTop ⌈|x.2| + 1⌉₊] with n hn hn'
  have hlt : |x.2| + 1 < n := (Nat.le_ceil _).trans_lt (Nat.cast_lt.2 hn')
  filter_upwards [C.eventually_all.2 fun c hc => Punctured.punctureCut_eventually_eq_zero
      (a := tailSize n) (by linarith [(tailSize_spec n).1]) (hn c hc),
    ((continuous_abs.comp continuous_snd).add continuous_const).continuousAt.eventually_lt
      continuousAt_const hlt] with y hy hy'
  rw [tailCut, mainCut, Finset.sum_eq_zero hy, sub_zero, one_mul,
    (timeCutoff_props.2.2.2.1 n y.2 hy').1]

/-- The differential of the cut-off is bounded by the square root of the weight, and lives near
the ends. -/
theorem exists_norm_fderiv_tailCut_le (C : Finset ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (x : ℝ × ℝ),
      ‖fderiv ℝ (tailCut C n) x‖ ≤ K * unscale C x ∧
        (fderiv ℝ (tailCut C n) x ≠ 0 → (n : ℝ) ≤ |x.2| + 1 ∨
          ∃ c ∈ C, cornerSize c (Complex.equivRealProdCLM.symm x) ≤ 2 * tailSize n) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_fderiv_punctureCut_le
  obtain ⟨T, hT⟩ := timeCutoff_props.2.2.2.2
  refine ⟨C.card * K + (C.card + 1) * |T|, by positivity, fun n x => ?_⟩
  obtain ⟨ha, -⟩ := tailSize_spec n
  set P := profile (tailSize n) (2 * tailSize n)
  have hd : ∀ c, HasFDerivAt (punctureCut P c) (fderiv ℝ (punctureCut P c) x) x := fun c =>
    (((contDiff_punctureCut (contDiff_profile _ _) c).differentiable (by simp)) x).hasFDerivAt
  have hm : HasFDerivAt (mainCut P C) (-∑ c ∈ C, fderiv ℝ (punctureCut P c) x) x := by
    have := (HasFDerivAt.fun_sum fun c (_ : c ∈ C) => hd c).const_sub 1
    exact this
  have ht : HasFDerivAt (fun y : ℝ × ℝ => timeCutoff n y.2)
      (deriv (timeCutoff n) x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
    (((timeCutoff_props.1 n).differentiable (by simp)) x.2).hasDerivAt.comp_hasFDerivAt x
      hasFDerivAt_snd
  have hχ := hm.fun_mul ht
  refine hχ.fderiv ▸ ⟨?_, fun hne => ?_⟩
  · have hm1 : |mainCut P C x| ≤ C.card + 1 := abs_mainCut_profile_le C _ _ x
    have hu : 1 ≤ unscale C x := Real.one_le_sqrt.2 (one_le_puncturedDensity C x)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, add_comm, add_mul]
    refine add_le_add ((mul_le_of_le_one_left (norm_nonneg _)
      (timeCutoff_props.2.2.1 n x.2)).trans ?_) ?_
    · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c hc => ((hK c _ ha x).1).trans
        (mul_le_mul_of_nonneg_left (norm_cornerDeriv_le_unscale hc x) hK0)).trans_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    · calc |mainCut P C x| * (|deriv (timeCutoff n) x.2| * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖)
          ≤ (C.card + 1) * (|T| * 1) := mul_le_mul hm1 (mul_le_mul ((hT n x.2).trans (le_abs_self _))
            (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) (norm_nonneg _) (abs_nonneg _))
            (by positivity) (by positivity)
        _ ≤ _ := by
            rw [mul_one]
            exact le_mul_of_one_le_right (by positivity) hu
  · by_contra h
    push Not at h
    refine hne ?_
    rw [(timeCutoff_props.2.2.2.1 n x.2 h.1).2, zero_smul, smul_zero, zero_add,
      Finset.sum_eq_zero fun c hc => by_contra fun h' =>
        absurd ((hK c _ ha x).2 h') (not_le.2 (h.2 c hc)), neg_zero, smul_zero]

/-- A cut-off map of class `C¹` decays. -/
theorem exists_hasPuncturedDecay_tailCut (hC : IsSpaced C) {Δ : ℝ × ℝ → Fin d → ℂ}
    (hΔ : ContDiffOn ℝ 1 Δ (puncturedStrip C))
    (hedge : ∀ x ∈ puncturedStrip C, x.1 = 0 ∨ x.1 = 1 → Δ x ∈ CR.realSubspace d) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ HasPuncturedDecay C K 1 fun x => tailCut C n x • Δ x := by
  obtain ⟨ha, hb⟩ := tailSize_spec n
  set f := fun x => tailCut C n x • Δ x
  set a := tailSize n
  have hχ : ContDiff ℝ 1 (tailCut C n) := (contDiff_tailCut C n).of_le (by simp)
  have hzero : ∀ x : ℝ × ℝ, ((∃ c ∈ C, cornerSize c (Complex.equivRealProdCLM.symm x) < a) ∨
      (n : ℝ) < |x.2|) → f =ᶠ[𝓝 x] fun _ => 0 := fun x h =>
    (tailCut_eventually_eq_zero hC n h).mono fun y hy => by simp only [f, hy, zero_smul]
  have hopen : IsOpen {y : ℝ × ℝ | ∀ c ∈ C,
      cornerSize c (Complex.equivRealProdCLM.symm y) ≠ 0} := by
    simp only [ofPred_forall]
    exact isOpen_biInter_finset fun c _ =>
      isOpen_ne_fun (contDiff_cornerSize c).continuous continuous_const
  -- class `C¹` on the whole strip
  have hf : ContDiffOn ℝ 1 f strip := fun x hx => by
    by_cases h : x ∈ puncturedStrip C
    · exact hχ.contDiffAt.contDiffWithinAt.smul ((hΔ x h).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.2 ⟨_, hopen, h.2, fun y hy => ⟨hy.2, hy.1⟩⟩))
    · obtain ⟨c, hc, h0⟩ : ∃ c ∈ C, cornerSize c (Complex.equivRealProdCLM.symm x) = 0 := by
        by_contra h'
        push Not at h'
        exact h ⟨hx, h'⟩
      exact contDiffWithinAt_const.congr_of_eventuallyEq
        ((hzero x (.inl ⟨c, hc, h0.trans_lt ha⟩)).filter_mono nhdsWithin_le_nhds)
        (hzero x (.inl ⟨c, hc, h0.trans_lt ha⟩)).eq_of_nhds
  -- the bound on the strip
  have hcont := hf.continuousOn_fderivWithin TR.uniqueDiffOn_strip le_rfl
  have hbox : Icc (0 : ℝ) 1 ×ˢ Icc (-(n : ℝ)) n ⊆ strip := fun x hx => ⟨hx.1, trivial⟩
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hf.continuousOn.mono hbox)
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hcont.mono hbox)
  -- the bound in the coordinate at a puncture
  set u := Real.log (1 / 16) / (2 * π)
  set l := Real.log a / (2 * π)
  have hu : Real.exp (2 * π * u) = 1 / 16 := by
    rw [mul_div_cancel₀ _ (by positivity), Real.exp_log (by norm_num)]
  have hl : Real.exp (2 * π * l) = a := by
    rw [mul_div_cancel₀ _ (by positivity), Real.exp_log ha]
  set s := strip ∩ {y : ℝ × ℝ | Real.exp (2 * π * y.2) < 1 / 12}
  have hneg : ∀ y ∈ s, y.2 < 0 := fun y hy => by
    have h1 : Real.exp (2 * π * y.2) < 1 := hy.2.trans (by norm_num)
    nlinarith [Real.exp_lt_one_iff.1 h1, Real.pi_pos]
  have hs : ∀ c ∈ C, ContDiffOn ℝ 1 (fun y => f (holoMap (cornerInv c) y)) s := fun c hc =>
    hf.comp (fun y hy => (Punctured.contDiffAt_cornerInv (hneg y hy)).contDiffWithinAt)
      fun y hy => (Punctured.cornerInv_mem hC hc hy.1 hy.2).1.1
  have hbox' : Icc (0 : ℝ) 1 ×ˢ Icc l u ⊆ s := fun y hy => ⟨⟨hy.1, trivial⟩,
    ((Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hy.2.2 (by positivity))).trans
      hu.le).trans_lt (by norm_num)⟩
  have hfw : ∀ (c : ℝ), ∀ y ∈ s, fderivWithin ℝ (fun w => f (holoMap (cornerInv c) w)) strip y =
      fderivWithin ℝ (fun w => f (holoMap (cornerInv c) w)) s y := fun c y hy =>
    (fderivWithin_inter (Punctured.isOpen_deep.mem_nhds hy.2)).symm
  have hsu : UniqueDiffOn ℝ s := TR.uniqueDiffOn_strip.inter Punctured.isOpen_deep
  choose! D₀ hD₀ using fun c (hc : c ∈ C) => (isCompact_Icc.prod isCompact_Icc)
    |>.exists_bound_of_continuousOn ((hs c hc).continuousOn.mono hbox')
  choose! D₁ hD₁ using fun c (hc : c ∈ C) => (isCompact_Icc.prod isCompact_Icc)
    |>.exists_bound_of_continuousOn
      (((hs c hc).continuousOn_fderivWithin hsu le_rfl).mono hbox')
  set B := |B₀| + |B₁| + ∑ c ∈ C, (|D₀ c| + |D₁ c|)
  have hsum : 0 ≤ ∑ c ∈ C, (|D₀ c| + |D₁ c|) := Finset.sum_nonneg fun c _ => by positivity
  have hB : 0 ≤ B := by positivity
  refine ⟨B * Real.exp (n + |l|), by positivity, ⟨hf.mono fun x hx => hx.1,
    fun x hx he => Submodule.smul_mem _ _ (hedge x hx he), fun x hx _ => ?_, fun c hc y hy hle => ?_⟩⟩
  · by_cases h : (n : ℝ) < |x.2|
    · have he := (hzero x (.inr h)).filter_mono (nhdsWithin_le_nhds (s := strip))
      refine ⟨?_, ?_⟩
      · rw [show f x = 0 from (hzero x (.inr h)).eq_of_nhds, norm_zero]; positivity
      · rw [he.fderivWithin_eq (hzero x (.inr h)).eq_of_nhds, fderivWithin_fun_const]
        simp only [Pi.zero_apply, norm_zero]; positivity
    · have hx' : x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-(n : ℝ)) n := ⟨hx.1.1, abs_le.1 (not_lt.1 h)⟩
      have h1 : 1 ≤ Real.exp (n + |l|) * Real.exp (-1 * |x.2|) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith [abs_nonneg l, not_lt.1 h])
      have h2 : B ≤ B * Real.exp (n + |l|) * Real.exp (-1 * |x.2|) := by
        rw [mul_assoc]; exact le_mul_of_one_le_right hB h1
      exact ⟨((hB₀ x hx').trans (by linarith [le_abs_self B₀, abs_nonneg B₁])).trans h2,
        ((hB₁ x hx').trans (by linarith [le_abs_self B₁, abs_nonneg B₀])).trans h2⟩
  · have hys : y ∈ s := ⟨hy, hle.trans_lt (by norm_num)⟩
    by_cases h : Real.exp (2 * π * y.2) < a
    · have hz : (fun w => f (holoMap (cornerInv c) w)) =ᶠ[𝓝[strip] y] fun _ => 0 := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((isOpen_lt
          (show Continuous fun y : ℝ × ℝ => Real.exp (2 * π * y.2) by fun_prop)
            (continuous_const (y := a))).mem_nhds h)] with w hw hwa
        refine (hzero _ (.inl ⟨c, hc, ?_⟩)).eq_of_nhds
        have hre : (Complex.equivRealProdCLM.symm w).re ∈ Icc (0 : ℝ) 1 := by
          simpa [Complex.equivRealProdCLM_symm_apply] using hw.1
        have hne : Complex.exp (-(π * Complex.I * Complex.equivRealProdCLM.symm w)) ≠ 1 :=
          fun h' => by
            have h'' := congrArg (‖·‖) h'
            have hlt : w.2 < 0 := hneg w ⟨hw, lt_trans hwa (by linarith)⟩
            simp [Complex.norm_exp, Complex.equivRealProdCLM_symm_apply, Real.exp_eq_one_iff]
              at h''
            linarith
        have hsz := (Punctured.cornerMap_cornerInv_closed (c := c) hre hne).2
        simp only [Complex.equivRealProdCLM_symm_apply] at hsz
        simpa [holoMap, Complex.equivRealProdCLM_symm_apply] using hsz.trans_lt (by simpa using hwa)
      refine ⟨?_, ?_⟩
      · rw [show f (holoMap (cornerInv c) y) = 0 from hz.eq_of_nhdsWithin hy, norm_zero]
        positivity
      · rw [hz.fderivWithin_eq (hz.eq_of_nhdsWithin hy), fderivWithin_fun_const]
        simp only [Pi.zero_apply, norm_zero]; positivity
    · have hy' : y ∈ Icc (0 : ℝ) 1 ×ˢ Icc l u := by
        refine ⟨hy.1, ?_, ?_⟩ <;> nlinarith [Real.exp_le_exp.1 (hl.trans_le (not_lt.1 h)),
          Real.exp_le_exp.1 (hle.trans_eq hu.symm), Real.pi_pos]
      have hc' : |D₀ c| + |D₁ c| ≤ B := by
        have := Finset.single_le_sum (f := fun c => |D₀ c| + |D₁ c|)
          (fun e _ => by positivity) hc
        linarith [abs_nonneg B₀, abs_nonneg B₁]
      have h1 : 1 ≤ Real.exp (n + |l|) * Real.exp (1 * y.2) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith [neg_abs_le l, hy'.2.1, Nat.cast_nonneg (α := ℝ) n])
      have h2 : B ≤ B * Real.exp (n + |l|) * Real.exp (1 * y.2) := by
        rw [mul_assoc]; exact le_mul_of_one_le_right hB h1
      refine ⟨((hD₀ c hc y hy').trans (by linarith [le_abs_self (D₀ c), abs_nonneg (D₁ c)])).trans h2,
        ?_⟩
      rw [hfw c y hys]
      exact ((hD₁ c hc y hy').trans (by linarith [le_abs_self (D₁ c), abs_nonneg (D₀ c)])).trans h2

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

set_option maxSynthPendingDepth 3 in
/-- **A value with a small tail lies in the range.**  An operator on sections of the punctured
strip is given pointwise by linear maps of jets, bounded on derivatives, and has closed range.
Let `Δ` be of class `C¹` and real on the edges, let its value be in `L^p`, and let `Δ` be dominated
in `L^p` high up, low down and close to the punctures.  Then the value lies in the range. -/
theorem mem_range_of_tail {hC : IsSpaced C} (hp' : p ≠ ⊤)
    (L : Punctured.PuncturedSections d hC p →L[ℝ] Lp Y p (puncturedMeasure C))
    (hL : IsClosed (range L)) {F : ℝ × ℝ → TR.Jet d →ₗ[ℝ] Y}
    (hLF : ∀ w : Punctured.PuncturedSections d hC p, ⇑(L w) =ᵐ[puncturedMeasure C]
      fun x => F x ((w : Lp (TR.Jet d) p (puncturedMeasure C)) x))
    {M : ℝ} (hF : ∀ᵐ x ∂puncturedMeasure C, ∀ q q' : Fin d → ℂ,
      ‖F x (0, q, q')‖ ≤ M * (‖q‖ + ‖q'‖))
    {Δ : ℝ × ℝ → Fin d → ℂ} (hΔ : ContDiffOn ℝ 1 Δ (puncturedStrip C))
    (hedge : ∀ x ∈ puncturedStrip C, x.1 = 0 ∨ x.1 = 1 → Δ x ∈ CR.realSubspace d)
    {r : Lp Y p (puncturedMeasure C)}
    (hr : ⇑r =ᵐ[puncturedMeasure C] fun x => F x
      (Δ x, scale C x • fderiv ℝ Δ x (1, 0), scale C x • fderiv ℝ Δ x (0, 1)))
    {g : ℝ × ℝ → ℝ} (hg : MemLp g p (puncturedMeasure C)) {N₀ : ℝ}
    (hg' : ∀ᵐ x ∂puncturedMeasure C, (N₀ ≤ |x.2| ∨ ∃ c ∈ C,
      cornerSize c (Complex.equivRealProdCLM.symm x) ≤ Real.exp (-(2 * π * N₀))) → ‖Δ x‖ ≤ g x) :
    r ∈ range L := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_fderiv_tailCut_le C
  have hsmall : ∀ᶠ n in atTop, (N₀ + 1 ≤ (n : ℕ)) ∧ 2 * tailSize n ≤ Real.exp (-(2 * π * N₀)) := by
    have h2 := tendsto_tailSize.const_mul 2
    rw [mul_zero] at h2
    refine ((eventually_ge_atTop ⌈N₀ + 1⌉₊).mono fun n hn =>
      (Nat.le_ceil _).trans (Nat.cast_le.2 hn)).and (h2.eventually_le_const (Real.exp_pos _))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hsmall
  choose B hB0 hB using exists_hasPuncturedDecay_tailCut hC hΔ hedge
  choose ξ hξ using fun n => Punctured.exists_section_of_decay (p := p) (hC := hC) hp' (hB0 n)
    one_pos (hB n)
  refine hL.mem_of_tendsto (f := fun n => L (ξ (n + n₀))) (b := atTop) ?_
    (.of_forall fun n => mem_range_self _)
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have hsub : openStrip ⊆ puncturedStrip C :=
    Punctured.interior_strip_eq_openStrip ▸ Punctured.interior_strip_subset
  -- the value of a cut-off map
  have hval : ∀ n, ∀ᵐ x ∂puncturedMeasure C, (⇑(L (ξ n)) - ⇑r) x = (tailCut C n x - 1) • r x + F x (0,
      (scale C x * fderiv ℝ (tailCut C n) x (1, 0)) • Δ x,
      (scale C x * fderiv ℝ (tailCut C n) x (0, 1)) • Δ x) := by
    intro n
    have hc1 : ContDiffOn ℝ 1 (Punctured.rep (ξ n)) openStrip :=
      ((hB n).contDiffOn.mono hsub).congr fun x hx => hξ n (hsub hx)
    filter_upwards [hLF (ξ n), Punctured.jet_ae_eq_fderiv (ξ n) hc1, hr,
      Punctured.ae_mem_interior C] with x h₁ h₂ h₃ hx
    have hxo : x ∈ openStrip := Punctured.interior_strip_eq_openStrip ▸ hx
    have hnx := isOpen_openStrip.mem_nhds hxo
    have hdΔ := (((hΔ.mono hsub).contDiffAt hnx).differentiableAt one_ne_zero).hasFDerivAt
    have heq : Punctured.rep (ξ n) =ᶠ[𝓝 x] fun y => tailCut C n y • Δ y :=
      eventually_of_mem hnx fun y hy => hξ n (hsub hy)
    have hd : fderiv ℝ (Punctured.rep (ξ n)) x = tailCut C n x • fderiv ℝ Δ x +
        (fderiv ℝ (tailCut C n) x).smulRight (Δ x) := by
      rw [heq.fderiv_eq]
      exact (((contDiff_tailCut C n).differentiable (by simp)) x).hasFDerivAt.fun_smul hdΔ |>.fderiv
    have he : ((tailCut C n x • Δ x,
        scale C x • (tailCut C n x • fderiv ℝ Δ x (1, 0) + fderiv ℝ (tailCut C n) x (1, 0) • Δ x),
        scale C x • (tailCut C n x • fderiv ℝ Δ x (0, 1) + fderiv ℝ (tailCut C n) x (0, 1) • Δ x)) :
          TR.Jet d) = tailCut C n x •
          (Δ x, scale C x • fderiv ℝ Δ x (1, 0), scale C x • fderiv ℝ Δ x (0, 1)) +
        (0, (scale C x * fderiv ℝ (tailCut C n) x (1, 0)) • Δ x,
          (scale C x * fderiv ℝ (tailCut C n) x (0, 1)) • Δ x) := by
      refine Prod.ext (by simp) (Prod.ext ?_ ?_) <;> simp [smul_smul, smul_add, mul_comm]
    rw [Pi.sub_apply, h₁, h₂, hξ n (hsub hxo), hd]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    rw [he, map_add, map_smul, ← h₃, sub_smul, one_smul]
    abel
  refine LP.tendsto_eLpNorm_zero_of_dominated
    (g := fun x => (C.card + 2) * ‖r x‖ + 2 * (|M| * K) * ‖g x‖)
    (zero_lt_one.trans_le Fact.out).ne' hp'
    (fun n => (Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))
    (((Lp.memLp r).norm.const_mul _).add (hg.norm.const_mul _)) (fun n => ?_) ?_
  · filter_upwards [hval (n + n₀), hF, hg'] with x h₁ h₂ h₃
    refine le_trans ?_ (Real.le_norm_self _)
    rw [h₁]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (norm_nonneg _)
      rw [abs_one]
      linarith [abs_tailCut_le C (n + n₀) x]
    · by_cases h0 : fderiv ℝ (tailCut C (n + n₀)) x = 0
      · simp only [h0, zero_apply, mul_zero, zero_smul]
        rw [show ((0 : Fin d → ℂ), (0 : Fin d → ℂ), (0 : Fin d → ℂ)) = (0 : TR.Jet d) from rfl,
          map_zero, norm_zero]
        positivity
      obtain ⟨hn1, hn2⟩ := hn₀ (n + n₀) (Nat.le_add_left _ _)
      have hΔg : ‖Δ x‖ ≤ ‖g x‖ := (h₃ (((hK (n + n₀) x).2 h0).imp (fun h => by linarith)
        fun ⟨c, hc, h⟩ => ⟨c, hc, h.trans hn2⟩)).trans (Real.le_norm_self _)
      obtain ⟨hσ, -, hσu⟩ := scale_spec C x
      have hcoef : ∀ e : ℝ × ℝ, ‖e‖ ≤ 1 →
          ‖(scale C x * fderiv ℝ (tailCut C (n + n₀)) x e) • Δ x‖ ≤ K * ‖g x‖ := fun e he => by
        rw [norm_smul, norm_mul, Real.norm_of_nonneg hσ.le]
        refine mul_le_mul ?_ hΔg (norm_nonneg _) hK0
        calc scale C x * ‖fderiv ℝ (tailCut C (n + n₀)) x e‖
            ≤ scale C x * (K * unscale C x * 1) := mul_le_mul_of_nonneg_left
              ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hK (n + n₀) x).1 he
                (norm_nonneg _) ((norm_nonneg _).trans (hK (n + n₀) x).1))) hσ.le
          _ = K := by rw [mul_one, mul_left_comm, hσu, mul_one]
      refine (h₂ _ _).trans ((mul_le_mul_of_nonneg_right (le_abs_self M) (by positivity)).trans
        ((mul_le_mul_of_nonneg_left (add_le_add (hcoef (1, 0) (by simp [Prod.norm_def]))
          (hcoef (0, 1) (by simp [Prod.norm_def]))) (abs_nonneg M)).trans_eq ?_))
      ring
  · filter_upwards [ae_all_iff.2 hval, Punctured.ae_mem_puncturedStrip C] with x h₁ hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_add_atTop_nat n₀).eventually (eventually_tailCut_eq_one hx)] with n hn
    rw [h₁ (n + n₀), hn.eq_of_nhds, hn.fderiv_eq, fderiv_fun_const]
    simp only [Pi.zero_apply, zero_apply, mul_zero, zero_smul, sub_self, zero_add]
    rw [show ((0 : Fin d → ℂ), (0 : Fin d → ℂ), (0 : Fin d → ℂ)) = (0 : TR.Jet d) from rfl,
      map_zero]

end FloerTheory.RectangleSigns

end
