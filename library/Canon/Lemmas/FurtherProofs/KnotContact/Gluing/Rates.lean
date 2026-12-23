/-
The exponent with which curves tend to cylinders.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LongNecks
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.EndRates

/-!
# Rates of convergence to cylinders

Curves for the members of a family of cylindrical structures that tend to the cylinder over a
nondegenerate chord, at a puncture or at infinity, do so with one exponent, and their derivatives
too.

## Main results

* `KnotContact.Compactness.IsNeckSetting.isRate`, `KnotContact.Gluing.exists_rate`.
-/

open Set Filter Topology Metric Bornology Asymptotics
open scoped ContDiff

noncomputable section

namespace KnotContact.Gluing

open Compactness

variable {J : Phase → Phase →L[ℝ] Phase} {L : Set Phase} {i : Chord L × Bool} {u : ℂ → Phase}
  {R a s : ℝ}

/-- The derivative of the logarithm of the closed half plane. -/
theorem hasFDerivWithinAt_halfLog_sub {z : ℂ} (hz : z ∈ upperHalf) (hza : z ≠ a) :
    HasFDerivWithinAt (fun y : ℂ => halfLog (y - a))
      (ContinuousLinearMap.mul ℝ ℂ (z - a)⁻¹) upperHalf z := by
  have h : HasDerivAt (fun y : ℂ => halfLog (y - a)) (z - a)⁻¹ z :=
    (hasDerivAt_halfLog (by simpa [upperHalf] using hz) (sub_ne_zero.2 hza)).comp_sub_const z a
  refine (h.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt.congr_fderiv ?_
  ext v
  simp [mul_comm]

/-- The logarithm carries the half plane to the strip. -/
theorem halfLog_sub_mem {z : ℂ} (hz : z ∈ upperHalf) : halfLog (z - a) ∈ endStrip := by
  have h : z - a ∈ upperHalf := by simpa [upperHalf] using hz
  rcases eq_or_ne (z - a) 0 with h0 | h0
  · rw [h0]
    constructor <;> simp [halfLog] <;> linarith [Real.pi_pos]
  · rw [Compactness.halfLog_eq_log h h0]
    constructor <;> rw [Complex.log_im]
    exacts [Complex.arg_nonneg_iff.2 h, Complex.arg_le_pi _]

/-- The exponential of the logarithm. -/
theorem add_exp_halfLog_sub {z : ℂ} (hz : z ∈ upperHalf) (hza : z ≠ a) :
    a + Complex.exp (halfLog (z - a)) = z := by
  rw [Compactness.halfLog_eq_log (by simpa [upperHalf] using hz) (sub_ne_zero.2 hza),
    Complex.exp_log (sub_ne_zero.2 hza), add_sub_cancel]

/-- The real part of the logarithm. -/
theorem re_halfLog_sub {z : ℂ} (hz : z ∈ upperHalf) (hza : z ≠ a) :
    (halfLog (z - a)).re = Real.log ‖z - a‖ := by
  rw [Compactness.halfLog_eq_log (by simpa [upperHalf] using hz) (sub_ne_zero.2 hza),
    Complex.log_re]

/-- **The distance from a cylinder** with derivatives, in the coordinate of the strip. -/
theorem jetDist_le_endDifference {x₀ : Phase} (hx₀ : ‖x₀.2‖ = 1) (A : ℝ) (hs : 0 < s) {z : ℂ}
    (hz : z ∈ upperHalf) (hza : z ≠ a) (hu : DifferentiableWithinAt ℝ u upperHalf z) :
    jetDist ‖z - a‖ (fun y => scaleFibre s (flowCylinder x₀ A (halfLog (y - a)))) u z ≤
      (2 + |A| / Real.pi) * ‖endDifference u a s (flowCylinder x₀ A) (halfLog (z - a))‖ +
        2 * ‖fderivWithin ℝ (endDifference u a s (flowCylinder x₀ A)) endStrip
          (halfLog (z - a))‖ := by
  set ℓ : ℂ → ℂ := fun y => halfLog (y - a)
  set U := flowCylinder x₀ A with hU
  set d := endDifference u a s U with hd
  set N : ℂ → ℝ := fun w => s * Real.exp (A / Real.pi * w.re)
  set M := ContinuousLinearMap.mul ℝ ℂ (z - a)⁻¹
  have hN : ∀ w, 0 < N w := fun w => by positivity
  have hr : 0 < ‖z - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hza)
  have hNU : ∀ w, ‖s • (U w).2‖ = N w := fun w => by
    simp [hU, flowCylinder, norm_smul, hx₀, abs_of_pos hs, N]
  have hsub : ∀ y ∈ upperHalf, y ≠ a →
      u y - scaleFibre s (U (ℓ y)) = ((d (ℓ y)).1, N (ℓ y) • (d (ℓ y)).2) := fun y hy hya => by
    have e : (a + Complex.exp (ℓ y) : ℂ) = y := add_exp_halfLog_sub hy hya
    simp only [hd, endDifference, e, hNU, smul_inv_smul₀ (hN _).ne']
    rfl
  have hℓ := hasFDerivWithinAt_halfLog_sub hz hza
  have hmaps : MapsTo ℓ upperHalf endStrip := fun y hy => halfLog_sub_mem hy
  have him : Differentiable ℝ Complex.im := Complex.imCLM.differentiable
  have hre : Differentiable ℝ Complex.re := Complex.reCLM.differentiable
  have hdU : Differentiable ℝ U := by
    rw [hU]
    unfold flowCylinder
    fun_prop
  have hdN : HasFDerivAt N ((N (ℓ z) * (A / Real.pi)) • Complex.reCLM) (ℓ z) := by
    refine (((Complex.reCLM.hasFDerivAt.const_mul (A / Real.pi)).exp).const_mul s).congr_fderiv ?_
    ext v
    simp [N]
    ring
  have hdd : HasFDerivWithinAt d (fderivWithin ℝ d endStrip (ℓ z)) endStrip (ℓ z) := by
    have h1 : DifferentiableWithinAt ℝ (fun w => u (a + Complex.exp w)) endStrip (ℓ z) := by
      refine DifferentiableWithinAt.comp (t := upperHalf) (g := u) _ ?_
        ((Complex.differentiable_exp (𝕜 := ℝ)).const_add (a : ℂ) (ℓ z)).differentiableWithinAt
        fun w hw => Compactness.exp_mem_upperHalf hw a
      rwa [add_exp_halfLog_sub hz hza]
    have h2 : d = fun w => ((u (a + Complex.exp w)).1 - (U w).1,
        (N w)⁻¹ • ((u (a + Complex.exp w)).2 - s • (U w).2)) := funext fun w => by
      simp only [hd, endDifference, hNU]
    rw [h2]
    exact ((h1.fst.sub (hdU _).fst.differentiableWithinAt).prodMk
      ((hdN.differentiableAt.inv (hN _).ne').differentiableWithinAt.smul
        (h1.snd.sub ((hdU _).snd.const_smul s).differentiableWithinAt))).hasFDerivWithinAt
  have hG := (hdd.comp z hℓ hmaps).fst.prodMk
    ((hdN.comp_hasFDerivWithinAt z hℓ).smul (hdd.comp z hℓ hmaps).snd)
  have hV : DifferentiableWithinAt ℝ (fun y => scaleFibre s (U (ℓ y))) upperHalf z := by
    have h1 := (hdU (ℓ z)).comp_differentiableWithinAt z hℓ.differentiableWithinAt
    exact h1.fst.prodMk (h1.snd.const_smul s)
  have hun := KnotContact.uniqueDiffOn_upperHalf z hz
  have e1 := (hG.congr_of_eventuallyEq (f₁ := fun y => u y - scaleFibre s (U (ℓ y)))
    (by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hza)] with y hy hya
      exact hsub y hy hya) (hsub z hz hza)).fderivWithin hun
  rw [fderivWithin_fun_sub hun hu hV] at e1
  have hM : ∀ v, ‖M v‖ = ‖z - a‖⁻¹ * ‖v‖ := fun v => by simp [M]
  set D := fderivWithin ℝ d endStrip (ℓ z)
  have hNz := hN (ℓ z)
  have hD (v : ℂ) : ‖D (M v)‖ ≤ ‖D‖ * (‖z - a‖⁻¹ * ‖v‖) := (D.le_opNorm _).trans_eq (by rw [hM])
  have h0 : relDist (u z) (scaleFibre s (U (ℓ z))) ≤ 2 * ‖d (ℓ z)‖ := by
    have e2 : relDist (u z) (scaleFibre s (U (ℓ z))) = ‖(u z - scaleFibre s (U (ℓ z))).1‖ +
        (N (ℓ z))⁻¹ * ‖(u z - scaleFibre s (U (ℓ z))).2‖ := by
      rw [← hNU]
      rfl
    rw [e2, hsub z hz hza, norm_smul, Real.norm_of_nonneg hNz.le, inv_mul_cancel_left₀ hNz.ne',
      two_mul]
    exact add_le_add (norm_fst_le (d (ℓ z))) (_root_.norm_snd_le (d (ℓ z)))
  have h1 : ‖(ContinuousLinearMap.fst ℝ Space Space).comp (fderivWithin ℝ u upperHalf z -
      fderivWithin ℝ (fun y => scaleFibre s (U (ℓ y))) upperHalf z)‖ ≤ ‖D‖ * ‖z - a‖⁻¹ := by
    rw [e1]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    exact (norm_fst_le (D (M v))).trans ((hD v).trans_eq (by ring))
  have h2 : ‖(ContinuousLinearMap.snd ℝ Space Space).comp (fderivWithin ℝ u upperHalf z -
      fderivWithin ℝ (fun y => scaleFibre s (U (ℓ y))) upperHalf z)‖ ≤
      N (ℓ z) * ((‖D‖ + |A| / Real.pi * ‖d (ℓ z)‖) * ‖z - a‖⁻¹) := by
    rw [e1]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have e3 : (N (ℓ z) • (D (M v)).2 + (N (ℓ z) * (A / Real.pi) * (M v).re) • (d (ℓ z)).2 : Space) =
        N (ℓ z) • ((D (M v)).2 + (A / Real.pi * (M v).re) • (d (ℓ z)).2) := by
      rw [smul_add, smul_smul, mul_assoc]
    refine (congrArg norm e3).trans_le ?_
    rw [norm_smul, Real.norm_of_nonneg hNz.le, mul_assoc (N (ℓ z))]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hNz.le
    rw [norm_smul, norm_mul, norm_div, Real.norm_of_nonneg Real.pi_pos.le]
    have h3 : ‖(M v).re‖ ≤ ‖z - a‖⁻¹ * ‖v‖ := (Complex.abs_re_le_norm _).trans_eq (hM v)
    have h4 := _root_.norm_snd_le (d (ℓ z))
    calc ‖(D (M v)).2‖ + ‖A‖ / Real.pi * ‖(M v).re‖ * ‖(d (ℓ z)).2‖
        ≤ ‖D‖ * (‖z - a‖⁻¹ * ‖v‖) + |A| / Real.pi * (‖z - a‖⁻¹ * ‖v‖) * ‖d (ℓ z)‖ := by
          gcongr
          · exact (_root_.norm_snd_le _).trans (hD v)
          · rfl
      _ = _ := by ring
  rw [jetDist]
  have e4 : ‖(scaleFibre s (U (ℓ z))).2‖ = N (ℓ z) := hNU _
  rw [e4]
  calc _ ≤ 2 * ‖d (ℓ z)‖ + ‖z - a‖ * (‖D‖ * ‖z - a‖⁻¹ + (N (ℓ z))⁻¹ *
        (N (ℓ z) * ((‖D‖ + |A| / Real.pi * ‖d (ℓ z)‖) * ‖z - a‖⁻¹))) := by gcongr
    _ = _ := by field_simp; ring

/-- The distance from the cylinder over a chord, in the coordinate of the strip. -/
theorem norm_jetDist_map_le (i : Chord L × Bool) (hs : 0 < s) {D : Set ℂ}
    (hu : IsCurve J L upperHalf D u) {z : ℂ} (hzD : z ∈ D) (hz : z ∈ upperHalf) (hza : z ≠ a)
    {b : ℝ} (h : ∀ j ≤ 1, ‖iteratedFDerivWithin ℝ j (endDifference u a s (stripCylinder i)) endStrip
      (halfLog (z - a))‖ ≤ b) :
    ‖jetDist ‖z - a‖ (fun y => scaleFibre s ((chordCylinders L).map i (y - a))) u z‖ ≤
      (4 + |(chordCylinders L).action i| / Real.pi) * b := by
  have hu' : DifferentiableWithinAt ℝ u upperHalf z :=
    (hu.contDiffOn.differentiableOn (by simp) z ⟨hzD, hz⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨D, hu.isOpen, hzD, Subset.rfl⟩)
  have h0 := h 0 zero_le_one
  have h1 := h 1 le_rfl
  rw [norm_iteratedFDerivWithin_zero] at h0
  rw [norm_iteratedFDerivWithin_one _ (uniqueDiffOn_endStrip _ (halfLog_sub_mem hz))] at h1
  have hx₀ : ‖(bif i.2 then reebFlow i.1.length i.1.start else i.1.start).2‖ = 1 := by
    cases i.2 <;> exact i.1.norm_start
  have h2 := jetDist_le_endDifference hx₀ ((chordCylinders L).action i) hs hz hza hu'
  rw [← Compactness.stripCylinder_eq] at h2
  rw [Real.norm_of_nonneg (by unfold jetDist relDist; positivity)]
  refine h2.trans ?_
  calc _ ≤ (2 + |(chordCylinders L).action i| / Real.pi) * b + 2 * b := by gcongr
    _ = _ := by ring

/-- **Rates.**  In the setting for necks, curves that tend to translates of the cylinder, at a
puncture or at infinity, do so with one exponent, and their derivatives too. -/
theorem _root_.KnotContact.Compactness.IsNeckSetting.isRate {𝒯 : Set Target} {ρ : ℝ}
    (hN : IsNeckSetting 𝒯 L R i ρ) {T : Target} (hT : T ∈ 𝒯) :
    IsRate T L R ((chordCylinders L).map i) (ρ / 96) := by
  suffices h : HasRate 𝒯 L R (⟨fun _ => (chordCylinders L).map i, 0⟩ : Cylinders Unit) (ρ / 96) from
    hasRate_iff.1 h T hT ()
  obtain ⟨η, hη, h⟩ := hN.exists_endDifference_le 1 one_pos
  obtain ⟨δ, hδ'⟩ : ∃ δ, ρ / 96 = δ := ⟨_, rfl⟩
  rw [hδ'] at h ⊢
  refine fun T hT _ u r s hr hs => ⟨fun a hu hlim => ?_, fun hu hlim => ?_⟩
  · obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (hlim.eventually (eventually_le_nhds hη))
    obtain ⟨t, ht⟩ : ∃ t, Real.exp t = min ρ r := ⟨_, Real.exp_log (lt_min hρ hr)⟩
    have h1 := (h T hT u s t hs).1 a (hu.mono (isOpen_ball.sdiff isClosed_singleton)
      (sdiff_subset_sdiff_left (ball_subset_ball (ht ▸ min_le_right _ _))))
      (fun z hz hza hzt =>
        hsub ⟨mem_ball_iff_norm.2 (hzt.trans_le (ht ▸ min_le_left _ _)), hz, hza⟩)
      hlim
    refine .of_bound ((4 + |(chordCylinders L).action i| / Real.pi) * Real.exp (-δ * t)) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds (a : ℂ) (Real.exp_pos (t - 1)))] with z hz hzt
    have hz0 : 0 < ‖z - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hz.2)
    have hzt : Real.log ‖z - a‖ < t - 1 := (Real.log_lt_iff_lt_exp hz0).2 (mem_ball_iff_norm.1 hzt)
    have hzr : ‖z - a‖ < r := by
      rw [← Real.exp_log hz0]
      exact (Real.exp_lt_exp.2 (by linarith)).trans_le (ht ▸ min_le_right ρ r)
    have hre := re_halfLog_sub hz.1 hz.2
    refine (norm_jetDist_map_le i hs hu.toIsCurve ⟨mem_ball_iff_norm.2 hzr, hz.2⟩ hz.1 hz.2
      fun j hj => h1 j hj _ (halfLog_sub_mem hz.1) (hre.trans_le hzt.le)).trans_eq ?_
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_def_of_pos hz0, hre, one_mul, mul_assoc,
      ← Real.exp_add]
    congr 2
    ring
  · obtain ⟨ρ, -, hsub⟩ := (hasBasis_cobounded_norm.inf_principal upperHalf).eventually_iff.1
      (hlim.eventually (eventually_le_nhds hη))
    obtain ⟨t, ht⟩ : ∃ t, Real.exp t = max ρ r := ⟨_, Real.exp_log (lt_max_of_lt_right hr)⟩
    have h1 := (h T hT u s t hs).2 (hu.mono isClosed_closedBall.isOpen_compl
      (compl_subset_compl.2 (closedBall_subset_closedBall (ht ▸ le_max_right _ _))))
      (fun z hz hzt => hsub ⟨((ht ▸ le_max_left ρ r).trans hzt.le), hz⟩) hlim
    refine .of_bound ((4 + |(chordCylinders L).action i| / Real.pi) * Real.exp (δ * t)) ?_
    filter_upwards [mem_inf_of_right (mem_principal_self upperHalf),
      mem_inf_of_left (hasBasis_cobounded_norm.mem_of_mem trivial (i := Real.exp (t + 1)))]
      with z hz hzt
    have hz0 : 0 < ‖z‖ := (Real.exp_pos _).trans_le hzt
    have hzt : t + 1 ≤ Real.log ‖z‖ := (Real.le_log_iff_exp_le hz0).2 hzt
    have hzr : r < ‖z‖ := by
      rw [← Real.exp_log hz0]
      exact (ht ▸ le_max_right ρ r).trans_lt (Real.exp_lt_exp.2 (by linarith))
    have hza : z ≠ (0 : ℝ) := by simpa using hz0
    have hre := re_halfLog_sub hz hza
    have h2 := norm_jetDist_map_le i hs hu.toIsCurve (by simpa using hzr) hz hza
      fun j hj => h1 j hj _ (halfLog_sub_mem hz) (hzt.trans_eq (by simpa using hre.symm))
    rw [hre, Complex.ofReal_zero, sub_zero] at h2
    simp only [sub_zero] at h2
    refine h2.trans_eq ?_
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_def_of_pos hz0, one_mul, mul_assoc,
      ← Real.exp_add]
    congr 2
    ring

/-- **Rates for one structure.**  Curves that tend to translates of the cylinder over a
nondegenerate chord, at a puncture or at infinity, do so with one exponent, and their derivatives
too. -/
theorem exists_rate (hJ : IsCylindrical J) (hL : IsLagrangianCone L) (hi : i.1.IsNondegenerate)
    (R : ℝ) :
    ∃ δ > (0 : ℝ), ∀ T ∈ cylindricalTargets J, ∀ (u : ℂ → Phase) (r s : ℝ), 0 < r → 0 < s →
      (∀ a : ℝ, IsBoundedCurve T L R upperHalf (ball (a : ℂ) r \ {(a : ℂ)}) u →
        Tendsto (fun z => relDist (u z) (scaleFibre s ((chordCylinders L).map i (z - a))))
          (𝓝[upperHalf \ {(a : ℂ)}] a) (𝓝 0) →
        (fun z => jetDist ‖z - a‖ (fun y => scaleFibre s ((chordCylinders L).map i (y - a))) u z)
          =O[𝓝[upperHalf \ {(a : ℂ)}] (a : ℂ)] fun z => ‖z - a‖ ^ δ) ∧
      (IsBoundedCurve T L R upperHalf (closedBall 0 r)ᶜ u →
        Tendsto (fun z => relDist (u z) (scaleFibre s ((chordCylinders L).map i z)))
          (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0) →
        (fun z => jetDist ‖z‖ (fun y => scaleFibre s ((chordCylinders L).map i y)) u z)
          =O[cobounded ℂ ⊓ 𝓟 upperHalf] fun z => ‖z‖ ^ (-δ)) := by
  obtain ⟨r, hN⟩ := (isFamily_cylindricalTargets hJ).exists_isNeckSetting (fun _ hT => ⟨J, hJ, hT⟩)
    hL hi R
  have h : HasRate (cylindricalTargets J) L R
      (⟨fun _ => (chordCylinders L).map i, 0⟩ : Cylinders Unit) (r / 96) :=
    hasRate_iff.2 fun T hT _ => hN.isRate hT
  exact ⟨r / 96, div_pos hN.pos (by norm_num), fun T hT => h T hT ()⟩

end KnotContact.Gluing

end
