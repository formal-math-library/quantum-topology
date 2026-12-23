/-
The index of the half plane whose only end is the constant term `-1 / 2`.
-/
import Canon.Lemmas.KnotContact.HalfPlane.Kernel
import Canon.Lemmas.KnotContact.HalfPlane.Winding
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.ConstantEnd
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Decaying
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.OpenTests
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Regularity

/-!
# The capped half plane

With the one marked point `-i` and the weight `|z + i| ^ (1 / 2)` the operator `∂/∂x + i ∂/∂y` on
one function with real boundary values is bijective: a solution without right-hand side continues to
the plane by reflection and tends to zero, and smooth right-hand sides with compact support have
solutions by the Cauchy transform.

## Main results

* `ScaledHalfPlane.injective_capOperator`, `ScaledHalfPlane.eq_zero_of_capOperator`: the kernel and
  the functionals that vanish on the range.
* `ScaledHalfPlane.endIndex_neg_half`: the index of the end is zero.
-/

open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
open KnotContact (upperHalf endStrip IsExpBelow IsExpBound)
open FloerAnalysis

noncomputable section

namespace ScaledHalfPlane

/-- A rate in the coordinate of the end bounds the map and its scaled derivative. -/
theorem exists_norm_le_rpow {η : ℂ → ℂ} {γ : ℝ} (hη : ContDiffOn ℝ ∞ η upperHalf)
    (h : IsExpBelow γ fun w => η (Complex.exp w)) :
    ∃ δ > 0, ∃ C R : ℝ, 0 < R ∧ ∀ z ∈ upperHalf, R ≤ ‖z‖ → ‖η z‖ ≤ C * ‖z‖ ^ (γ - δ) ∧
      ‖z‖ * ‖fderivWithin ℝ η upperHalf z‖ ≤ C * ‖z‖ ^ (γ - δ) := by
  obtain ⟨δ, hδ, h1⟩ := h 1
  obtain ⟨C, R, hC⟩ := h1.2 0 zero_le_one
  obtain ⟨C', R', hC'⟩ := h1.2 1 le_rfl
  refine ⟨δ, hδ, max C C', Real.exp (max R R'), Real.exp_pos _, fun z hz hzR => ?_⟩
  have hz0 : 0 < ‖z‖ := (Real.exp_pos _).trans_le hzR
  have hz' : z ≠ 0 := norm_pos_iff.1 hz0
  have hw : Complex.log z ∈ endStrip := by
    have := arg_mem_Icc hz
    exact ⟨this.1.trans_eq (Complex.log_im z).symm, (Complex.log_im z).trans_le this.2⟩
  have hR := (Real.le_log_iff_exp_le hz0).2 hzR
  rw [← Complex.log_re] at hR
  have he : Real.exp ((γ - δ) * (Complex.log z).re) = ‖z‖ ^ (γ - δ) := by
    rw [Complex.log_re, mul_comm, Real.rpow_def_of_pos hz0]
  have h2 := hC _ hw ((le_max_left _ _).trans hR)
  have h3 := hC' _ hw ((le_max_right _ _).trans hR)
  have hd : HasFDerivWithinAt η (fderivWithin ℝ η upperHalf z) upperHalf
      (Complex.exp (Complex.log z)) := by
    rw [Complex.exp_log hz']
    exact ((hη z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
  rw [norm_iteratedFDerivWithin_zero, Complex.exp_log hz', he] at h2
  rw [norm_iteratedFDerivWithin_one _ (KnotContact.uniqueDiffOn_endStrip _ hw),
    (KnotContact.hasFDerivWithinAt_comp_exp hd).fderivWithin
      (KnotContact.uniqueDiffOn_endStrip _ hw), he, Complex.exp_log hz'] at h3
  have hp : 0 ≤ ‖z‖ ^ (γ - δ) := by positivity
  refine ⟨h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp), ?_⟩
  refine le_trans ?_ (h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp))
  rw [mul_comm, ← le_div_iff₀ hz0]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h4 := ((fderivWithin ℝ η upperHalf z).comp
    (ContinuousLinearMap.mul ℝ ℂ z)).le_opNorm (z⁻¹ * v)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', mul_inv_cancel_left₀ hz',
    norm_mul, norm_inv] at h4
  refine h4.trans_eq ?_
  ring

theorem isMarking_cap : IsMarking {-Complex.I} :=
  isMarking_singleton (by simp)

theorem scale_cap (z : ℂ) : scale {-Complex.I} z = ‖z + Complex.I‖ := by
  rw [scale, density, Finset.sum_singleton, sub_neg_eq_add, Real.sqrt_inv,
    Real.sqrt_sq (norm_nonneg _), inv_inv]

theorem one_le_scale_cap {z : ℂ} (hz : z ∈ upperHalf) : 1 ≤ scale {-Complex.I} z := by
  have h1 : 0 ≤ z.im := hz
  have h2 := Complex.abs_im_le_norm (z + Complex.I)
  rw [Complex.add_im, Complex.I_im, abs_of_nonneg (by linarith)] at h2
  rw [scale_cap]
  linarith

theorem scale_cap_le {z : ℂ} (hz : 1 ≤ ‖z‖) : scale {-Complex.I} z ≤ 2 * ‖z‖ := by
  have := norm_add_le z Complex.I
  rw [Complex.norm_I] at this
  rw [scale_cap]
  linarith

theorem upperHalf_sdiff_cap : upperHalf \ ({-Complex.I} : Finset ℂ) = upperHalf :=
  sdiff_eq_left.2 (Set.disjoint_left.2 fun z hz h => by
    have h1 := one_le_scale_cap hz
    rw [scale_cap, Finset.mem_singleton.1 (Finset.mem_coe.1 h)] at h1
    norm_num at h1)

/-- The weight `|z + i| ^ (1 / 2)`. -/
theorem isWeight_cap :
    IsWeight {-Complex.I} (|1 / 2| * 1) fun z => scale {-Complex.I} z ^ (1 / 2 : ℝ) :=
  (isWeight_scale isMarking_cap).rpow _

/-- A function below the rate `-1 / 2` is a section for the weight `|z + i| ^ (1 / 2)`. -/
theorem exists_section_of_isExpBelow {η : ℂ → ℂ} (hη : ContDiffOn ℝ ∞ η upperHalf)
    (hr : ∀ s : ℝ, (η s).im = 0) (h : IsExpBelow (-1 / 2) fun w => η (Complex.exp w)) :
    ∃ ξ : sections {-Complex.I} (fun z => scale {-Complex.I} z ^ (1 / 2 : ℝ)) (realBoundary 1),
      (ξ.1 : ℂ → _) =ᵐ[area {-Complex.I} fun z => scale {-Complex.I} z ^ (1 / 2 : ℝ)]
        jet {-Complex.I} fun z (_ : Fin 1) => η z := by
  have hv : ContDiffOn ℝ ∞ (fun z (_ : Fin 1) => η z) (upperHalf \ ({-Complex.I} : Finset ℂ)) := by
    rw [upperHalf_sdiff_cap]
    exact contDiffOn_pi.2 fun _ => hη
  refine exists_section isMarking_cap hv (fun s _ _ => hr s) ?_
  have hj := continuousOn_jet isMarking_cap hv
  have hw := isWeight_cap
  have hfar : ∃ κ > (0 : ℝ), ∃ C R : ℝ, ∀ z ∈ upperHalf \ ({-Complex.I} : Finset ℂ), R ≤ ‖z‖ →
      ‖scale {-Complex.I} z ^ (1 / 2 : ℝ) • jet {-Complex.I} (fun z (_ : Fin 1) => η z) z‖ ≤
        C * ‖z‖⁻¹ ^ κ := by
    obtain ⟨δ, hδ, C, R, hR, hC⟩ := exists_norm_le_rpow hη h
    refine ⟨δ, hδ, 2 * √2 * C, max R 1, fun z hz hzR => ?_⟩
    have hz1 := (le_max_right _ _).trans hzR
    have hz0 : 0 < ‖z‖ := by linarith
    obtain ⟨h1, h2⟩ := hC z hz.1 ((le_max_left _ _).trans hzR)
    have h3 : fderivWithin ℝ (fun z (_ : Fin 1) => η z) upperHalf z =
        .pi fun _ => fderivWithin ℝ η upperHalf z :=
      (hasFDerivWithinAt_pi.2 fun _ => ((hη z hz.1).differentiableWithinAt
        (by simp)).hasFDerivWithinAt).fderivWithin (KnotContact.uniqueDiffOn_upperHalf z hz.1)
    have h4 (u : ℂ) (hu : ‖u‖ = 1) :
        ‖scale {-Complex.I} z • fderivWithin ℝ (fun z (_ : Fin 1) => η z) upperHalf z u‖ ≤
          2 * (C * ‖z‖ ^ (-1 / 2 - δ)) := by
      rw [norm_smul, Real.norm_of_nonneg (scale_nonneg _ _), h3]
      have h5 : ‖(ContinuousLinearMap.pi fun _ : Fin 1 => fderivWithin ℝ η upperHalf z) u‖ ≤
          ‖fderivWithin ℝ η upperHalf z‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ => by
        simpa [hu] using (fderivWithin ℝ η upperHalf z).le_opNorm u
      calc scale {-Complex.I} z * _ ≤ 2 * ‖z‖ * ‖fderivWithin ℝ η upperHalf z‖ :=
            mul_le_mul (scale_cap_le hz1) h5 (norm_nonneg _) (by positivity)
        _ ≤ _ := by
            rw [mul_assoc]
            gcongr
    have h6 : ‖jet {-Complex.I} (fun z (_ : Fin 1) => η z) z‖ ≤ 2 * (C * ‖z‖ ^ (-1 / 2 - δ)) := by
      refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨h4 1 (by simp), h4 Complex.I (by simp)⟩⟩
      refine (pi_norm_le_iff_of_nonneg ?_).2 fun _ => h1.trans ?_ <;>
      linarith [(norm_nonneg _).trans h1]
    have h7 : scale {-Complex.I} z ^ (1 / 2 : ℝ) ≤ √2 * ‖z‖ ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.mul_rpow (by norm_num) hz0.le]
      exact Real.rpow_le_rpow (scale_nonneg _ _) (scale_cap_le hz1) (by norm_num)
    rw [norm_smul, Real.norm_of_nonneg (hw.pos z hz).le]
    calc _ ≤ √2 * ‖z‖ ^ (1 / 2 : ℝ) * (2 * (C * ‖z‖ ^ (-1 / 2 - δ))) :=
          mul_le_mul h7 h6 (norm_nonneg _) (by positivity)
      _ = 2 * √2 * C * (‖z‖ ^ (1 / 2 : ℝ) * ‖z‖ ^ (-1 / 2 - δ)) := by ring
      _ = _ := by
          rw [← Real.rpow_add hz0, Real.inv_rpow hz0.le, ← Real.rpow_neg hz0.le]
          ring_nf
  obtain ⟨ε, hε, C, hC⟩ := exists_norm_le_min_scale (X := {-Complex.I}) isMarking_cap
    (g := fun z =>
      scale {-Complex.I} z ^ (1 / 2 : ℝ) • jet {-Complex.I} (fun z (_ : Fin 1) => η z) z)
    (hw.contDiffOn.continuousOn.smul hj) (fun a ha => ⟨1, one_pos, 0, 1 / 2, by norm_num,
      fun z hz hza => by
        have h1 := one_le_scale_cap hz.1
        rw [scale_cap] at h1
        rw [Finset.mem_singleton.1 ha, sub_neg_eq_add] at hza
        linarith⟩) hfar
  refine memLp_area_of_norm_le isMarking_cap hw hj hε (C := C) fun z hz => ?_
  have h1 := hC z hz
  rwa [norm_smul, Real.norm_of_nonneg (hw.pos z hz).le] at h1

/-- The operator `∂/∂x + i ∂/∂y` for the weight `|z + i| ^ (1 / 2)`. -/
def capOperator : sections {-Complex.I} (fun z => scale {-Complex.I} z ^ (1 / 2 : ℝ))
    (realBoundary 1) →L[ℝ]
      Lp (Fin 1 → ℂ) 4 (area {-Complex.I} fun z => scale {-Complex.I} z ^ (1 / 2 : ℝ)) :=
  operator _ _ _ fun _ => 0

theorem isTerm_zero (d : ℕ) (X : Finset ℂ) : IsTerm (d := d) X fun _ => 0 :=
  ⟨aestronglyMeasurable_const, 0, fun z _ => by simp⟩

/-- A solution without right-hand side is zero. -/
theorem injective_capOperator : Function.Injective capOperator := by
  refine (injective_iff_map_eq_zero _).2 fun ξ hξ => ?_
  obtain ⟨C, hC, h⟩ := exists_representative 1 1 (|1 / 2| * 1)
  obtain ⟨v, hv, hreal, hξv, hb, -⟩ := h _ _ isMarking_cap (by simp) isWeight_cap _ ξ
  have hB : IsTerm (d := 1) {-Complex.I} fun _ => 0 := isTerm_zero _ _
  obtain ⟨hv', hjet, heq⟩ := contDiffOn_of_operator_eq isMarking_cap isWeight_cap
    (B := fun _ => 0) contDiffOn_const (hB.isBoundedField _) (f := fun _ => 0) contDiffOn_const
    (ξ := ξ) (by
      change (capOperator ξ : ℂ → _) =ᵐ[_] _
      rw [hξ]
      filter_upwards [Lp.coeFn_zero (Fin 1 → ℂ) 4 _] with z hz
      rw [hz, smul_zero]
      rfl) hv hreal hξv
  rw [upperHalf_sdiff_cap] at hv' hb heq hv
  have hw1 {z : ℂ} (hz : z ∈ upperHalf) :
      ‖v z 0‖ ≤ C * ‖ξ‖ / scale {-Complex.I} z ^ (1 / 2 : ℝ) := by
    rw [le_div_iff₀' (isWeight_cap.pos z (by rwa [upperHalf_sdiff_cap]))]
    exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm (v z) 0)
      (isWeight_cap.pos z (by rwa [upperHalf_sdiff_cap])).le).trans (hb z hz)
  have h0 : ∀ z ∈ upperHalf, v z 0 = v 0 0 := fun z hz => by
    refine KnotContact.eq_const_of_equation (η := fun z => v z 0) (C := C * ‖ξ‖) (γ := 0)
      (continuousOn_pi.1 hv 0) (fun z hz => ?_) (fun s => ?_) (fun z hz => ?_) le_rfl one_pos hz
    · have h1 := heq z hz.le
      have h2 := ((hv' z hz.le).differentiableWithinAt (by simp)).differentiableAt
        (KnotContact.upperHalf_mem_nhds hz)
      have h3 := hasFDerivAt_pi'.1 h2.hasFDerivAt 0
      refine ⟨h3.differentiableAt, ?_⟩
      rw [h3.fderiv]
      rw [fderivWithin_of_mem_nhds (KnotContact.upperHalf_mem_nhds hz)] at h1
      simpa using congrFun h1 0
    · exact hreal s (fun h => by simpa using congrArg Complex.im (Finset.mem_singleton.1 h)) 0
    · refine (hw1 hz).trans ?_
      rw [Real.rpow_zero, mul_one]
      exact div_le_self (by positivity) (Real.one_le_rpow (one_le_scale_cap hz) (by norm_num))
  have h4 : v 0 0 = 0 := by
    by_contra h5
    have h6 := norm_pos_iff.2 h5
    have hK : 0 ≤ C * ‖ξ‖ / ‖v 0 0‖ := by positivity
    set K := C * ‖ξ‖ / ‖v 0 0‖ with hKdef
    have hz : (((K + 1) ^ 2 : ℝ) : ℂ) ∈ upperHalf := (Complex.ofReal_im _).ge
    have h7 : K + 1 ≤ scale {-Complex.I} (((K + 1) ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by positivity) (scale_nonneg _ _), scale_cap]
      have := (le_abs_self _).trans (Complex.abs_re_le_norm ((((K + 1) ^ 2 : ℝ) : ℂ) + Complex.I))
      rwa [Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero] at this
    have h8 := (hw1 hz).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) h7)
    rw [h0 _ hz, le_div_iff₀ (by positivity)] at h8
    rw [eq_div_iff h6.ne'] at hKdef
    nlinarith
  have h5 : EqOn v (fun _ => 0) upperHalf := fun z hz => funext fun k => by
    rw [Subsingleton.elim k 0, h0 z hz, h4]
    rfl
  refine Subtype.ext ((Lp.eq_zero_iff_ae_eq_zero).2 (hjet.trans ?_))
  filter_upwards [ae_mem_area _ _] with z hz
  rw [jet, fderivWithin_congr h5 (h5 hz.1), h5 hz.1, fderivWithin_const_apply]
  simp

/-- Smooth right-hand sides with compact support. -/
theorem exists_capOperator_eq {f : ℂ → Fin 1 → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ ξ, (capOperator ξ : ℂ → _) =ᵐ[volume.restrict upperHalf] f := by
  let g (z : ℂ) : ℂ := (scale {-Complex.I} z)⁻¹ • f z 0
  have hX := isMarking_cap
  have hg : ContDiffOn ℝ ∞ g upperHalf := by
    have h1 := (isWeight_scale isMarking_cap).contDiffOn
    rw [upperHalf_sdiff_cap] at h1
    exact (h1.inv fun z hz => (one_pos.trans_le (one_le_scale_cap hz)).ne').smul
      (contDiff_pi.1 hf 0).contDiffOn
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.exists_norm_le
  have hgR (z : ℂ) (hz : R < ‖z‖) : g z = 0 := by
    rw [show g z = (scale {-Complex.I} z)⁻¹ • f z 0 from rfl,
      image_eq_zero_of_notMem_tsupport fun h => hz.not_ge (hR z h)]
    simp
  have hb (γ : ℝ) : IsExpBelow γ fun w => g (Complex.exp w) := fun n => by
    refine ⟨1, one_pos, IsExpBound.congr_far (g := fun _ => 0) (R := R + 1)
      ⟨contDiffOn_const, fun i _ => ⟨0, 0, fun w _ _ => ?_⟩⟩ ?_ fun w _ hwR => hgR _ ?_⟩
    · have h1 : iteratedFDerivWithin ℝ i (fun _ : ℂ => (0 : ℂ)) endStrip w = 0 := by simp
      rw [h1, norm_zero, zero_mul]
    · have h1 : ContDiff ℝ ∞ Complex.exp :=
        (Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ
      exact (hg.comp h1.contDiffOn KnotContact.mapsTo_exp_upperHalf).of_le
        (by exact_mod_cast le_top)
    · rw [Complex.norm_exp]
      linarith [Real.add_one_le_exp w.re]
  obtain ⟨η, hη, hr, heq, hηb⟩ := KnotContact.exists_real_solution 0 (β := 3 / 2) (by norm_num)
    (by norm_num) hg (hb _)
  obtain ⟨ξ, hξ⟩ := exists_section_of_isExpBelow hη hr (by convert hηb using 1; norm_num)
  refine ⟨ξ, ?_⟩
  filter_upwards [(isTerm_zero _ _).operator_ae_eq hX isWeight_cap ξ,
    (ae_area_iff hX isWeight_cap).1 hξ, ae_restrict_mem isClosed_upperHalf.measurableSet] with
    z h1 h2 hz
  refine h1.trans ?_
  have hs := one_pos.trans_le (one_le_scale_cap hz)
  have h3 : fderivWithin ℝ (fun z (_ : Fin 1) => η z) upperHalf z =
      .pi fun _ => fderivWithin ℝ η upperHalf z :=
    (hasFDerivWithinAt_pi.2 fun _ => ((hη z hz).differentiableWithinAt
      (by simp)).hasFDerivWithinAt).fderivWithin (KnotContact.uniqueDiffOn_upperHalf z hz)
  ext k
  have h4 := heq z hz
  rw [Subsingleton.elim k 0, h2, jet, h3]
  have h5 : (scale {-Complex.I} z : ℂ) * g z = f z 0 := by
    rw [← Complex.real_smul]
    exact smul_inv_smul₀ hs.ne' _
  simp [symbol, ← h5, ← h4, mul_add]

/-- Two maps that are close on a set of finite measure and vanish elsewhere are close in `L⁴`. -/
theorem norm_toLp_sub_le {E : Type*} [NormedAddCommGroup E] {μ : Measure ℂ} {f g : ℂ → E} {ε : ℝ}
    {K : Set ℂ} (hf : MemLp f 4 μ) {G : Lp E 4 μ} (hG : G =ᵐ[μ] g) (hK : MeasurableSet K)
    (hμ : μ K < ⊤) (hε : 0 ≤ ε) (h : ∀ z ∈ K, ‖f z - g z‖ ≤ ε) (h' : ∀ z ∉ K, f z - g z = 0) :
    ‖hf.toLp f - G‖ ≤ ε * (μ K ^ (1 / 4 : ℝ)).toReal := by
  have h3 : eLpNorm (K.indicator fun _ => ε) 4 μ = ENNReal.ofReal ε * μ K ^ (1 / 4 : ℝ) := by
    rw [eLpNorm_indicator_const hK (by simp) (by simp), Real.enorm_of_nonneg hε]
    simp
  have h2 : eLpNorm (hf.toLp f - G : Lp _ 4 μ) 4 μ ≤ ENNReal.ofReal ε * μ K ^ (1 / 4 : ℝ) := by
    rw [← h3]
    refine eLpNorm_mono_ae ?_
    filter_upwards [Lp.coeFn_sub (hf.toLp f) G, hf.coeFn_toLp, hG] with z h4 h5 h6
    rw [h4, Pi.sub_apply, h5, h6]
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz, Real.norm_of_nonneg hε]
      exact h z hz
    · rw [h' z hz, norm_zero]
      exact norm_nonneg _
  rw [Lp.norm_def]
  refine (ENNReal.toReal_mono (by finiteness) h2).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε]

/-- A functional that vanishes on the range is zero. -/
theorem eq_zero_of_capOperator {Λ : Lp (Fin 1 → ℂ) 4
      (area {-Complex.I} fun z => scale {-Complex.I} z ^ (1 / 2 : ℝ)) →L[ℝ] ℝ}
    (hΛ : ∀ ξ, Λ (capOperator ξ) = 0) : Λ = 0 := by
  refine eq_zero_of_openTests isMarking_cap isWeight_cap fun f hf hc hs hfm => ?_
  have hK := area_lt_top isWeight_cap hc.isCompact (subset_diff_of_pos isMarking_cap hs)
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  obtain ⟨m, hm⟩ : ∃ m, m = (area {-Complex.I} (fun z => scale {-Complex.I} z ^ (1 / 2 : ℝ))
    (tsupport f) ^ (1 / 4 : ℝ)).toReal := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := hm ▸ ENNReal.toReal_nonneg
  have hM : 0 < ‖Λ‖ * m + 1 := by positivity
  obtain ⟨g, hg, hgf, hgs⟩ := hf.exists_contDiff_approx ⊤ (ε := fun _ => ε / (‖Λ‖ * m + 1))
    continuous_const fun _ => by positivity
  have hgK : tsupport g ⊆ tsupport f := closure_mono hgs
  obtain ⟨ξ, hξ⟩ := exists_capOperator_eq (by exact_mod_cast hg)
    (hc.of_isClosed_subset (isClosed_tsupport g) hgK)
  have h1 := Λ.le_opNorm_of_le (norm_toLp_sub_le hfm ((ae_area_iff isMarking_cap isWeight_cap).2 hξ)
    (isClosed_tsupport f).measurableSet hK (ε := ε / (‖Λ‖ * m + 1)) (by positivity)
    (fun z _ => by rw [← dist_eq_norm, dist_comm]; exact (hgf z).le)
    fun z hz => by rw [image_eq_zero_of_notMem_tsupport hz,
      image_eq_zero_of_notMem_tsupport fun h => hz (hgK h), sub_zero])
  rw [map_sub, hΛ, sub_zero, ← hm] at h1
  refine h1.trans ?_
  calc ‖Λ‖ * (ε / (‖Λ‖ * m + 1) * m) = ε * (‖Λ‖ * m / (‖Λ‖ * m + 1)) := by ring
    _ ≤ ε * 1 := by
        gcongr
        exact div_le_one_of_le₀ (by linarith) hM.le
    _ = ε := mul_one ε

/-- The weight taken off, the operator has the constant term `-1 / 2`. -/
theorem weightTerm_cap {z : ℂ} (hz : z ∈ upperHalf) :
    weightTerm (fun z => scale {-Complex.I} z ^ (1 / 2 : ℝ)) z =
      endTerm (fun _ => (1 / 2 : ℝ) • .id ℝ (Fin 1 → ℂ)) (z - -Complex.I) := by
  have hz0 : z + Complex.I ≠ 0 := fun h => by
    have h1 : 0 ≤ z.im := hz
    have h2 := congrArg Complex.im h
    simp at h2
    linarith
  have h0 : (fun z : ℂ => scale {-Complex.I} z ^ (1 / 2 : ℝ)) =
      fun z => (‖z + Complex.I‖ ^ 2) ^ (1 / 4 : ℝ) := funext fun z => by
    rw [scale_cap, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have h1 : HasFDerivAt (fun z : ℂ => (‖z + Complex.I‖ ^ 2) ^ (1 / 4 : ℝ))
      ((1 / 4 * (‖z + Complex.I‖ ^ 2) ^ (1 / 4 - 1 : ℝ)) •
        2 • (innerSL ℝ (z + Complex.I)).comp (.id ℝ ℂ)) z :=
    ((hasFDerivAt_id (𝕜 := ℝ) z).add_const Complex.I).norm_sq.rpow_const (p := 1 / 4)
      (.inl (by simpa using hz0))
  have h3 := congrFun h0 z
  rw [weightTerm, h3, h0, endTerm, h1.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_upperHalf z hz),
    sub_neg_eq_add, Real.rpow_sub_one (by positivity)]
  generalize z + Complex.I = u at hz0
  have hu : u * (starRingEnd ℂ) u = (‖u‖ ^ 2 : ℝ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hu' := (map_ne_zero (starRingEnd ℂ)).2 hz0
  have hN : 0 < ‖u‖ ^ 2 := by positivity
  have hc : (‖u‖ ^ 2) ^ (1 / 4 : ℝ) ≠ 0 := by positivity
  generalize (‖u‖ ^ 2) ^ (1 / 4 : ℝ) = c at hc
  generalize ‖u‖ ^ 2 = N at hu hN
  have h4 (v : ℂ) : ((1 / 4 * (c / N)) • (2 • (innerSL ℝ u).comp (.id ℝ ℂ))) v =
      1 / 4 * (c / N) * (2 * (u.re * v.re + u.im * v.im)) := by
    have h5 : inner ℝ u v = u.re * v.re + u.im * v.im := by
      rw [Complex.inner]
      simp [mul_comm]
    rw [← h5]
    change 1 / 4 * (c / N) * (2 • inner ℝ u v) = _
    rw [nsmul_eq_mul, Nat.cast_two]
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have h5 : (c : ℂ)⁻¹ * ((1 / 4 * (c / N) * (2 * u.re) : ℝ) +
      Complex.I * (1 / 4 * (c / N) * (2 * u.im) : ℝ)) = ((starRingEnd ℂ) u)⁻¹ * (1 / 2 : ℝ) := by
    rw [eq_inv_mul_iff_mul_eq₀ hu']
    push_cast
    field_simp
    rw [← hu]
    linear_combination (4 * (starRingEnd ℂ) u) * Complex.re_add_im u
  ext v k
  simp only [h4, smul_apply, ContinuousLinearMap.id_apply, Pi.smul_apply, smul_eq_mul,
    Complex.real_smul, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, mul_one,
    mul_zero, add_zero, zero_add]
  rw [h5, mul_assoc]

/-- An operator with closed range is surjective if no functional vanishes on its range. -/
theorem surjective_of_forall_dual {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {u : V →L[ℝ] W} (hu : IsClosed (u.range : Set W))
    (h : ∀ Λ : W →L[ℝ] ℝ, (∀ v, Λ (u v) = 0) → Λ = 0) : Function.Surjective u := by
  refine LinearMap.range_eq_top.1 (by_contra fun h1 => ?_)
  obtain ⟨y, hy⟩ := SetLike.exists_not_mem_of_ne_top _ h1 rfl
  have h2 : ‖u.range.mkQL y‖ ≠ 0 := norm_ne_zero_iff.2 fun h3 =>
    hy ((Submodule.Quotient.mk_eq_zero _).1 h3)
  obtain ⟨g, -, hg⟩ := exists_dual_vector ℝ _ h2
  have h3 := h (g.comp u.range.mkQL) fun v => by
    have h4 : u.range.mkQL (u v) = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨v, rfl⟩
    rw [ContinuousLinearMap.comp_apply, h4, map_zero]
  exact h2 (hg.symm.trans (DFunLike.congr_fun h3 y))

theorem neg_half_ne (n : ℤ) : (-1 / 2 : ℝ) ≠ n := fun h => by
  have h1 : ((2 * n : ℤ) : ℝ) = (-1 : ℤ) := by
    push_cast
    linarith
  have := Int.cast_injective h1
  omega

/-- The index of the constant end `-1 / 2`. -/
theorem endIndex_neg_half : endIndex (fun _ => (-1 / 2 : ℝ) • .id ℝ (Fin 1 → ℂ)) = 0 := by
  have hS : IsInvertibleEnd fun _ => (-1 / 2 : ℝ) • .id ℝ (Fin 1 → ℂ) :=
    isInvertibleEnd_const neg_half_ne
  have h0 : ∀ z ∈ upperHalf, endTerm (fun _ => (-1 / 2 : ℝ) • .id ℝ (Fin 1 → ℂ)) (z - -Complex.I) =
      0 - weightTerm (fun z => scale {-Complex.I} z ^ (1 / 2 : ℝ)) z := fun z hz => by
    rw [weightTerm_cap hz]
    ext v k
    simp [endTerm]
    ring
  have h1 := hasLimits_endTerm hS.1 (a := -Complex.I) (by simp)
  have h2 : HasLimits {-Complex.I} (fun z => 0 - weightTerm
      (fun z => scale {-Complex.I} z ^ (1 / 2 : ℝ)) z) (fun _ _ => (-1 / 2 : ℝ) • .id ℝ (Fin 1 → ℂ))
      fun _ => (-1 / 2 : ℝ) • .id ℝ (Fin 1 → ℂ) :=
    ⟨h1.continuousOn.congr fun z hz => (h0 z hz.1).symm, fun a ha ha' => by
      simp [Finset.mem_singleton.1 ha] at ha', h1.hasTop.1,
      h1.hasTop.2.congr (eventually_inf_principal.2 (.of_forall h0))⟩
  obtain ⟨h3, h4⟩ := isFredholm_index isMarking_cap h2 (fun _ _ _ => hS) hS
  obtain ⟨h5, h6⟩ := isFredholm_index_of_weight isMarking_cap isWeight_cap (isTerm_zero _ _) h3
  have h7 := (isFredholm_index_of_bijective (u := capOperator) ⟨injective_capOperator,
    surjective_of_forall_dual h5.isClosed_range fun _ => eq_zero_of_capOperator⟩).2
  rw [capOperator, h6, h4, Finset.filter_false_of_mem (by simp), Finset.sum_empty, sub_zero] at h7
  exact h7

end ScaledHalfPlane

end
