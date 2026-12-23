/-
Maps of the half plane to a symplectic vector space with Lagrangian edges and no action at the ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.HalfForms
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.PlaneDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.ExpDecay
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Velocities

/-!
# Maps without action

A map of the half plane to a symplectic vector space with each edge in a Lagrangian subspace, which
decays at all ends, has no energy, by Stokes' theorem.  So it is zero, if its energy density is
positive where its derivative is not zero.

## Main definitions

* `KnotContact.actionForm B X`: the one-form `B (X, dX)`.

## Main results

* `KnotContact.tendsto_halfIntegral`: the action of half circles near an end.
* `KnotContact.eq_zero_of_density_pos`: the map is zero.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff
open KnotContact.Compactness (halfCurl halfIntegral integrableOn_halfCurl setIntegral_halfCurl
  isOpen_halfRegion continuousOn_halfCurl)

noncomputable section

namespace KnotContact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {x : Fin k → ℝ} {X : ℂ → E}

/-- The one-form `B (X, dX)`. -/
def actionForm (B : E →L[ℝ] E →L[ℝ] ℝ) (X : ℂ → E) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (B (X z)).comp (fderivWithin ℝ X upperHalf z)

/-- The action of small half circles, and of large ones, tends to zero at an end where the map
decays. -/
theorem tendsto_halfIntegral (B : E →L[ℝ] E →L[ℝ] ℝ) (hX : ContDiffOn ℝ ∞ X (puncturedHalf x))
    {a σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : IsExpDecaying σ fun w => X (a + Complex.exp w)) :
    Tendsto (fun τ => halfIntegral (actionForm B X) a (Real.exp (σ * τ))) atTop (𝓝 0) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨R, hR⟩ := exists_mem_puncturedHalf x a (σ := σ) (by rintro rfl; simp at hσ2)
  have hs : ContDiffOn ℝ ∞ (fun w => X (a + Complex.exp w)) {w ∈ endStrip | R ≤ σ * w.re} :=
    hX.comp (contDiff_const.add (Complex.contDiff_exp (𝕜 := ℝ))).contDiffOn fun w hw =>
      hR w hw.1 hw.2
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨r, hr', hr⟩ : ∃ r : ℝ, ‖B‖ * r * r * |Real.pi - 0| < ε ∧ 0 < r := by
    have : ContinuousAt (fun r : ℝ => ‖B‖ * r * r * |Real.pi - 0|) 0 := by fun_prop
    exact (((this.eventually_lt_const (by simpa using hε)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi 0))).exists
  obtain ⟨N, hN⟩ := (h.prodMk_fderivWithin hs).exists_norm_lt hr
  refine ⟨max N (R + 1), fun τ hτ => ?_⟩
  rw [dist_zero_right, halfIntegral]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_).trans_lt hr'
  rw [uIoc_of_le Real.pi_pos.le] at ht
  have hw : (σ * τ + t * Complex.I : ℂ) ∈ endStrip := by simpa [endStrip] using ⟨ht.1.le, ht.2⟩
  have hw' : σ * (σ * τ + t * Complex.I : ℂ).re = τ := by simp [← mul_assoc, hσ2]
  have he : (Real.exp (σ * τ) : ℂ) * Complex.exp (t * Complex.I) =
      Complex.exp (σ * τ + t * Complex.I) := by
    rw [Complex.exp_add]
    push_cast
    rfl
  have h1 := hN _ hw (hw'.symm ▸ (le_max_left _ _).trans hτ)
  have h2 := fderivWithin_comp_exp hw ((contDiffWithinAt_of_end hs hw (hw'.symm ▸
    (lt_add_one R).trans_le ((le_max_right _ _).trans hτ))).differentiableWithinAt (by simp))
    Complex.I
  have h3 := ContinuousLinearMap.le_opNorm (fderivWithin ℝ (fun w => X (a + Complex.exp w)) endStrip
    (σ * τ + t * Complex.I)) Complex.I
  rw [Complex.norm_I, mul_one] at h3
  rw [he, actionForm, ContinuousLinearMap.comp_apply, ← h2]
  exact ((B _).le_opNorm _).trans (mul_le_mul ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((norm_fst_le _).trans h1.le) (norm_nonneg B))) (h3.trans ((norm_snd_le _).trans h1.le))
      (norm_nonneg _) (by positivity))

/-- The exterior derivative of the action form is twice the energy density. -/
theorem halfCurl_actionForm {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : ∀ v w, B v w = -B w v)
    (hX : ContDiffOn ℝ ∞ X (puncturedHalf x)) {z : ℂ} (hz : 0 < z.im) :
    halfCurl (actionForm B X) z = 2 * B (fderiv ℝ X z 1) (fderiv ℝ X z Complex.I) := by
  have hn : {z : ℂ | 0 < z.im} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz
  have hXz : ContDiffAt ℝ ∞ X z := hX.contDiffAt (mem_of_superset hn fun w hw =>
    LinkDisc.mem_puncturedHalf_of_pos x hw)
  have h1 : actionForm B X =ᶠ[𝓝 z] fun w => (B (X w)).comp (fderiv ℝ X w) := by
    filter_upwards [hn] with w hw
    rw [actionForm, Compactness.fderivWithin_upperHalf hw]
  have h2 : fderiv ℝ (fun w => (B (X w)).comp (fderiv ℝ X w)) z = _ :=
    ((B.hasFDerivAt.comp z (hXz.differentiableAt (by simp)).hasFDerivAt).clm_comp
      ((hXz.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt
        one_ne_zero).hasFDerivAt).fderiv
  have h3 : fderiv ℝ (fderiv ℝ X) z 1 Complex.I = fderiv ℝ (fderiv ℝ X) z Complex.I 1 :=
    hXz.isSymmSndFDerivAt (minSmoothness_of_isRCLikeNormedField.trans_le
      (WithTop.coe_le_coe.2 le_top)) 1 Complex.I
  rw [Compactness.halfCurl_congr h1, halfCurl, Compactness.fderivWithin_upperHalf hz, h2]
  have h4 := hB (fderiv ℝ X z Complex.I) (fderiv ℝ X z 1)
  simp [h3, h4]
  ring

/-- **Maps without action** are zero. -/
theorem eq_zero_of_density_pos (hx : Function.Injective x) {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ∀ v w, B v w = -B w v) (hX : ContDiffOn ℝ ∞ X (puncturedHalf x))
    (hedge : ∀ t : ℝ, (∀ i, t ≠ x i) → B (X t) (fderivWithin ℝ X upperHalf t 1) = 0)
    (hpos : ∀ z : ℂ, 0 < z.im → fderiv ℝ X z ≠ 0 →
      0 < B (fderiv ℝ X z 1) (fderiv ℝ X z Complex.I))
    (hend : ∀ i, IsExpDecaying (-1) fun w => X (x i + Complex.exp w))
    (htop : IsExpDecaying 1 fun w => X (Complex.exp w)) : ∀ z ∈ puncturedHalf x, X z = 0 := by
  set N : Set ℂ := {z | ∀ i, z ≠ x i}
  have hNo : IsOpen N := by
    rw [show N = (range fun i => (x i : ℂ))ᶜ by ext z; simp [N, eq_comm]]
    exact (finite_range _).isClosed.isOpen_compl
  have hNx : N ∩ upperHalf = puncturedHalf x := inter_comm _ _
  have hA : ContDiffOn ℝ 1 (actionForm B X) (N ∩ upperHalf) := by
    rw [hNx]
    exact ((B.contDiff.comp_contDiffOn hX).clm_comp (contDiffOn_fderivWithin hX)).of_le (by simp)
  have hA0 (t : ℝ) (ht : (t : ℂ) ∈ N) : actionForm B X t 1 = 0 :=
    hedge t fun i h => ht i (congrArg _ h)
  let W (τ : ℝ) : Set ℂ := {z | 0 < z.im ∧ ‖z - (0 : ℝ)‖ < Real.exp (1 * τ) ∧
    ∀ i ∈ Finset.univ, Real.exp (-1 * τ) < ‖z - x i‖}
  have hsub (τ : ℝ) (z : ℂ) (hz : ∀ i ∈ Finset.univ, Real.exp (-1 * τ) ≤ ‖z - x i‖) : z ∈ N :=
    fun i h => by
      have := hz i (Finset.mem_univ i)
      rw [h, sub_self, norm_zero] at this
      exact this.not_gt (Real.exp_pos _)
  have he : Tendsto (fun τ => Real.exp (1 * τ)) atTop atTop := by
    simpa using Real.tendsto_exp_atTop
  have he' : Tendsto (fun τ => Real.exp (-1 * τ)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero
  have hlim : Tendsto (fun τ => ∫ z in W τ, halfCurl (actionForm B X) z) atTop (𝓝 0) := by
    have h1 := (tendsto_halfIntegral B hX (a := 0) (.inl rfl) (by simpa using htop)).sub
      (tendsto_finsetSum Finset.univ fun i _ => tendsto_halfIntegral B hX (.inr rfl) (hend i))
    rw [Finset.sum_const_zero, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_all.2 fun i => he.eventually_gt_atTop (|x i - 0| + 1),
      he'.eventually_lt_const one_pos, eventually_all.2 fun i => eventually_all.2 fun j =>
        eventually_imp_distrib_left.2 fun h : i ≠ j => (he'.add he').eventually_lt_const
          (show 0 + 0 < |x i - x j| by simpa [sub_eq_zero] using hx.ne h)] with τ h2 h3 h4
    exact (setIntegral_halfCurl (Real.exp_pos _) (fun _ => Real.exp_pos _)
      (fun i => by linarith [h2 i]) h4 Finset.univ hNo hA hA0
        fun z _ _ hz => hsub τ z hz).symm
  have hcurl (z : ℂ) (hz : 0 < z.im) : 0 ≤ halfCurl (actionForm B X) z := by
    rw [halfCurl_actionForm hB hX hz]
    by_cases h : fderiv ℝ X z = 0
    · simp [h]
    · exact mul_nonneg zero_le_two (hpos z hz h).le
  have hzero (z : ℂ) (hz : 0 < z.im) : fderiv ℝ X z = 0 := by
    by_contra hne
    have hc : 0 < halfCurl (actionForm B X) z := by
      rw [halfCurl_actionForm hB hX hz]
      exact mul_pos zero_lt_two (hpos z hz hne)
    set c := halfCurl (actionForm B X) z
    have hcont : ContinuousAt (halfCurl (actionForm B X)) z :=
      (continuousOn_halfCurl hNo hA).continuousAt (by
        rw [hNx]
        exact mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)
          fun w hw => LinkDisc.mem_puncturedHalf_of_pos x hw)
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
      ((hcont.eventually_const_lt (half_lt_self hc)).and
        (Complex.continuous_im.continuousAt.eventually_const_lt (half_lt_self hz)))
    have hv : 0 < volume.real (Metric.ball z ρ) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos _ _ hρ).ne' measure_ball_lt_top.ne
    refine (mul_pos (half_pos hc) hv).not_ge (ge_of_tendsto hlim ?_)
    filter_upwards [he.eventually_gt_atTop (‖z‖ + ρ), he'.eventually_lt_const (half_pos hz)]
      with τ h1 h2
    have hin : Metric.ball z ρ ⊆ W τ := fun w hw => by
      have hw' := (hball w hw).2
      refine ⟨(half_pos hz).trans hw', ?_, fun i _ => h2.trans (hw'.trans_le ?_)⟩
      · have := norm_le_norm_add_norm_sub' w z
        have := mem_ball_iff_norm.1 hw
        simp only [Complex.ofReal_zero, sub_zero]
        linarith
      · exact (le_abs_self _).trans (by simpa using Complex.abs_im_le_norm (w - x i))
    have hint : IntegrableOn (halfCurl (actionForm B X)) (W τ) :=
      integrableOn_halfCurl hNo hA fun z _ _ hz => hsub τ z hz
    refine (setIntegral_ge_of_const_le_real measurableSet_ball measure_ball_lt_top.ne
      (fun w hw => (hball w hw).1.le) (hint.mono_set hin)).trans (setIntegral_mono_set hint ?_
        hin.eventuallyLE)
    exact ae_restrict_of_forall_mem (isOpen_halfRegion x _ Finset.univ).measurableSet
      fun w hw => hcurl w hw.1
  have hΩ : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hup : {z : ℂ | 0 < z.im} ⊆ puncturedHalf x := fun z => LinkDisc.mem_puncturedHalf_of_pos x
  refine EqOn.of_subset_closure (s := {z : ℂ | 0 < z.im}) (g := fun _ => 0) (fun z hz => ?_)
    hX.continuousOn continuousOn_const hup fun z hz => ?_
  · refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨N, hN⟩ := htop.exists_norm_lt hε
    have h1 := hN (N + (Real.pi / 2 : ℝ) * Complex.I) (by
      simp only [endStrip, mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul,
        Complex.I_im]
      constructor <;> linarith [Real.pi_pos]) (by simp)
    have h2 : 0 < (Complex.exp (N + (Real.pi / 2 : ℝ) * Complex.I)).im := by
      simp [Complex.exp_im, Real.exp_pos]
    rw [zero_add, hΩ.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (convex_halfSpace_im_gt 0).isPreconnected
      ((hX.mono hup).differentiableOn (by simp)) hzero hz h2]
    exact h1.le
  · rw [Complex.closure_setOfPred_lt_im]
    exact hz.1

end KnotContact
