/-
Lemmas only: a function replaced by a linear map near one of its zeros.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Linear replacement near a zero

A smooth function can be replaced near a zero by any linear map that vanishes there.  A cutoff
that is linear in the logarithm of the distance has a slope of a small multiple of the inverse
distance, while the difference of the two functions is bounded by a multiple of the distance.  So
the derivative of the new function stays as close as wanted to the segment between the derivative
at the zero and the linear map, and every sign that these two share is kept.

## Main results

* `FloerLinks.Detection.exists_linearReplacement`: the replaced function.
-/

open Set Metric Filter Topology
open scoped ContDiff InnerProductSpace

namespace FloerLinks.Detection

/-- The slope of the smooth transition is bounded. -/
theorem exists_bound_deriv_smoothTransition :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |deriv Real.smoothTransition t| ≤ M := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (Real.norm_eq_abs _ ▸ hM t ht).trans (le_max_left _ _)
  rw [mem_Icc, not_and_or, not_le, not_le] at ht
  have e : ∃ a : ℝ, Real.smoothTransition =ᶠ[𝓝 t] fun _ => a := by
    rcases ht with h | h
    · exact ⟨0, (eventually_lt_nhds h).mono fun s hs =>
        Real.smoothTransition.zero_of_nonpos hs.le⟩
    · exact ⟨1, (eventually_gt_nhds h).mono fun s hs => Real.smoothTransition.one_of_one_le hs.le⟩
  obtain ⟨a, ha⟩ := e
  rw [ha.deriv_eq, deriv_const, abs_zero]
  exact le_max_right _ _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Linear replacement.** A smooth function that vanishes at `p` can be changed in any
neighbourhood of `p` to a linear map of `x - p` near `p`, so that where it is changed it is small
and its derivative is within `ε` of a mixture of its derivative at `p` and the linear map. -/
theorem exists_linearReplacement {g : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) {p : E} (hp : p ∈ U) (hgp : g p = 0) (A : E →L[ℝ] ℝ) {W : Set E}
    (hW : W ∈ 𝓝 p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g' : E → ℝ) (R : ℝ), 0 < R ∧ closedBall p R ⊆ W ∩ U ∧ ContDiffOn ℝ ∞ g' U ∧
      (∀ x, x ∉ closedBall p R → g' x = g x) ∧
      (∀ᶠ x in 𝓝 p, g' x = A (x - p)) ∧
      ∀ x ∈ closedBall p R, |g' x| ≤ ε ∧ ∃ s ∈ Icc (0 : ℝ) 1,
        ‖fderiv ℝ g' x - ((1 - s) • fderiv ℝ g p + s • A)‖ ≤ ε := by
  obtain ⟨M, hM, hMd⟩ := exists_bound_deriv_smoothTransition
  set L := fderiv ℝ g p
  have hdiff : ∀ x ∈ U, HasFDerivAt g (fderiv ℝ g x) x := fun x hx =>
    ((hg.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  set C := ‖A‖ + ‖L‖ + 1 with hC
  have hC1 : 1 ≤ C := by linarith [norm_nonneg A, norm_nonneg L]
  set k := ε / (4 * (M * C + 1)) with hk
  have hk0 : 0 < k := by positivity
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ x, dist x p ≤ δ → x ∈ W ∩ U ∧
      ‖fderiv ℝ g x - L‖ ≤ ε / 2 ∧ |g x - L (x - p)| ≤ ‖x - p‖ := by
    have h1 : ∀ᶠ x in 𝓝 p, ‖fderiv ℝ g x - L‖ ≤ ε / 2 := by
      have hcont : ContinuousAt (fun x => fderiv ℝ g x) p :=
        (hg.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds hp)
      filter_upwards [hcont.eventually (closedBall_mem_nhds L (half_pos hε))] with x hx
      simpa [dist_eq_norm] using hx
    have h2 : ∀ᶠ x in 𝓝 p, |g x - L (x - p)| ≤ ‖x - p‖ := by
      filter_upwards [(hasFDerivAt_iff_isLittleO.1 (hdiff p hp)).def one_pos] with x hx
      simpa [hgp] using hx
    obtain ⟨δ, hδ, h⟩ := nhds_basis_closedBall.eventually_iff.1
      ((eventually_mem_set.2 (inter_mem hW (hU.mem_nhds hp))).and (h1.and h2))
    exact ⟨δ, hδ, fun x hx => h hx⟩
  set R := min δ (ε / (2 * C)) with hR
  have hR0 : 0 < R := lt_min hδ (by positivity)
  set e₀ := R ^ 2 * Real.exp (-2 / k) with he₀
  have he0 : 0 < e₀ := by positivity
  set a : E → ℝ := fun x => k * (Real.log (R ^ 2) - Real.log (‖x - p‖ ^ 2 + e₀)) with ha
  set χ : E → ℝ := fun x => Real.smoothTransition (a x) with hχ
  have hpos : ∀ x : E, 0 < ‖x - p‖ ^ 2 + e₀ := fun x => by positivity
  have hac : ContDiff ℝ ∞ a :=
    contDiff_const.mul (contDiff_const.sub
      ((((contDiff_id.sub contDiff_const).norm_sq ℝ).add contDiff_const).log
        fun x => (hpos x).ne'))
  have hχc : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp hac
  have hχ0 : ∀ x, x ∉ closedBall p R → χ x = 0 := fun x hx => by
    refine Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hk0.le
      (sub_nonpos.2 (Real.log_le_log (by positivity) ?_)))
    rw [mem_closedBall, dist_eq_norm, not_le] at hx
    nlinarith
  have hχ1 : ∀ᶠ x in 𝓝 p, χ x = 1 := by
    have hap : a p = 2 := by
      simp only [ha, sub_self, norm_zero, he₀]
      rw [zero_pow two_ne_zero, zero_add, Real.log_mul (by positivity) (Real.exp_ne_zero _),
        Real.log_exp]
      field_simp
      ring
    filter_upwards [(hac.continuous.tendsto p).eventually
      (lt_mem_nhds (show (1 : ℝ) < a p by rw [hap]; norm_num))] with x hx
    exact Real.smoothTransition.one_of_one_le hx.le
  refine ⟨fun x => g x + χ x * (A (x - p) - g x), R, hR0,
    fun x hx => (hball x (hx.trans (min_le_left _ _))).1,
    hg.add (hχc.contDiffOn.mul ((A.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn.sub
      hg)), fun x hx => by simp [hχ0 x hx], ?_, fun x hx => ?_⟩
  · filter_upwards [hχ1] with x hx
    rw [hx]
    ring
  obtain ⟨⟨-, hxU⟩, hd, herr⟩ := hball x (hx.trans (min_le_left _ _))
  have hz : ‖x - p‖ ≤ R := by rwa [← dist_eq_norm]
  have hχI : χ x ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hlin : |A (x - p) - g x| ≤ C * ‖x - p‖ := by
    have h1 := A.le_opNorm (x - p)
    have h2 := L.le_opNorm (x - p)
    rw [Real.norm_eq_abs] at h1 h2
    calc |A (x - p) - g x| = |A (x - p) - L (x - p) - (g x - L (x - p))| := by ring_nf
      _ ≤ |A (x - p) - L (x - p)| + |g x - L (x - p)| := abs_sub _ _
      _ ≤ (|A (x - p)| + |L (x - p)|) + |g x - L (x - p)| := by gcongr; exact abs_sub _ _
      _ ≤ C * ‖x - p‖ := by rw [hC]; linarith
  refine ⟨?_, χ x, hχI, ?_⟩
  · have h3 : C * ‖x - p‖ ≤ ε / 2 := by
      refine (mul_le_mul_of_nonneg_left (hz.trans (min_le_right _ _)) (by linarith)).trans_eq ?_
      field_simp
    have h4 : |g x| ≤ ε / 2 := by
      have h2 := L.le_opNorm (x - p)
      rw [Real.norm_eq_abs] at h2
      have := abs_sub_abs_le_abs_sub (g x) (L (x - p))
      rw [hC] at h3
      nlinarith [norm_nonneg A, norm_nonneg (x - p)]
    have h5 : |χ x * (A (x - p) - g x)| ≤ ε / 2 := by
      rw [abs_mul, abs_of_nonneg hχI.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hχI.2).trans (hlin.trans h3)
    exact (abs_add_le _ _).trans (by linarith)
  -- the derivative of the cutoff times the difference is small
  have hsub : HasFDerivAt (fun y : E => y - p) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const p
  have hda := ((hsub.norm_sq.add_const e₀).log (hpos x).ne').const_sub (Real.log (R ^ 2))
    |>.const_mul k
  have hdχ : HasFDerivAt χ _ x :=
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt
      |>.comp_hasFDerivAt x hda
  have hg' := (hdiff x hxU).fun_add
    (hdχ.fun_mul ((A.hasFDerivAt.comp x hsub).fun_sub (hdiff x hxU)))
  have hfd : fderiv ℝ (fun x => g x + χ x * (A (x - p) - g x)) x = _ := hg'.fderiv
  rw [hfd]
  refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun v => ?_
  set d := deriv Real.smoothTransition (a x)
  have hkey : |(A (x - p) - g x) * (d * (k * ((‖x - p‖ ^ 2 + e₀)⁻¹ * (2 * ⟪x - p, v⟫_ℝ))))| ≤
      ε / 2 * ‖v‖ := by
    have hi : |⟪x - p, v⟫_ℝ| ≤ ‖x - p‖ * ‖v‖ := abs_real_inner_le_norm _ _
    have hq : ‖x - p‖ ^ 2 * (‖x - p‖ ^ 2 + e₀)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (hpos x)]
      linarith
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hk0,
      abs_of_pos (inv_pos.2 (hpos x)), abs_two]
    calc |A (x - p) - g x| * (|d| * (k * ((‖x - p‖ ^ 2 + e₀)⁻¹ * (2 * |⟪x - p, v⟫_ℝ|))))
        ≤ C * ‖x - p‖ * (M * (k * ((‖x - p‖ ^ 2 + e₀)⁻¹ * (2 * (‖x - p‖ * ‖v‖))))) := by
          have := inv_nonneg.2 (hpos x).le
          gcongr
          exact hMd _
      _ = 2 * (M * C) * k * (‖x - p‖ ^ 2 * (‖x - p‖ ^ 2 + e₀)⁻¹) * ‖v‖ := by ring
      _ ≤ 2 * (M * C) * k * 1 * ‖v‖ := by gcongr
      _ ≤ ε / 2 * ‖v‖ := by
          gcongr
          rw [hk]
          field_simp
          nlinarith
  have hfirst : |(1 - χ x) * ((fderiv ℝ g x - L) v)| ≤ ε / 2 * ‖v‖ := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hχI.2)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hχI.1])).trans ?_
    exact (ContinuousLinearMap.le_opNorm (fderiv ℝ g x - L) v).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg v))
  rw [Real.norm_eq_abs]
  refine le_trans (le_of_eq ?_) ((abs_sub _ _).trans (add_le_add hfirst hkey |>.trans_eq ?_))
  · simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, sub_apply, add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul,
      neg_apply]
    congr 1
    ring
  · ring

end FloerLinks.Detection
