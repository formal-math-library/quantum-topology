/-
The functions of the plane of a cancellation.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Cancel.Chart
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The functions of a cancellation

In the chart of the cancellation the top section becomes, by a blend with the model, a function
which is that of the model near the disc and the saddle and has the same signs everywhere. Its
multiplier in the equation of the disc closes off the cap, and a nonnegative function, constant
across the axis where it matters and falling fast along it, raises the bottom section so that no
critical point of the sum lies on zero.

## Main results

* `HandleCalculus.Gamma4.SaddlePair.exists_cancelFunctions`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

/-- The bottom section on the axis. -/
def axisBottom (x : ℝ) : ℝ :=
  axisProfile x - 1 / 100 * bumpProfile (x ^ 2)

/-- The bottom section on the axis is the model's. -/
theorem axisBottom_eq (x : ℝ) : axisBottom x = modelSection (-(1 / 100)) (x : ℂ) := by
  rw [modelSection_ofReal, axisBottom, saddleBump_eq_bumpProfile, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  ring

/-- The bottom section on the axis is smooth. -/
theorem contDiff_axisBottom : ContDiff ℝ ∞ axisBottom :=
  contDiff_axisProfile.sub (contDiff_const.mul (contDiff_bumpProfile.comp (contDiff_id.pow 2)))

/-- The slope of the bottom section on the axis. -/
theorem deriv_axisBottom (x : ℝ) :
    deriv axisBottom x =
      deriv axisProfile x + 2 * x * (-(1 / 100) * deriv bumpProfile (x ^ 2)) := by
  have hp : HasDerivAt axisProfile (deriv axisProfile x) x :=
    (contDiff_axisProfile.differentiable (by simp) x).hasDerivAt
  have hb : HasDerivAt bumpProfile (deriv bumpProfile (x ^ 2)) (x ^ 2) :=
    (contDiff_bumpProfile.differentiable (by simp) _).hasDerivAt
  have hs : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_id' x).fun_pow 2
  have h : HasDerivAt axisBottom
      (deriv axisProfile x - 1 / 100 * (deriv bumpProfile (x ^ 2) * (2 * x))) x :=
    hp.sub ((hb.comp (h := fun x : ℝ => x ^ 2) x hs).const_mul (1 / 100 : ℝ))
  rw [h.deriv]
  ring

/-- A multiple of the bottom section added to its slope makes it negative where it is not
positive, left of the saddle. -/
theorem exists_axisRate :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ≤ 0, axisBottom x ≤ 0 → deriv axisBottom x + M * axisBottom x < 0 := by
  have hneg : ∀ x ∈ Icc (-(5 / 2) : ℝ) 0,
      axisBottom x < 0 ∨ (axisBottom x = 0 ∧ deriv axisBottom x < 0) := fun x hx => by
    have hb := (bumpProfile_mem_Icc (x ^ 2)).1
    rcases hx.1.lt_or_eq with h | rfl
    · left
      rcases eq_or_ne x 0 with rfl | h0
      · rw [axisBottom, axisProfile_of_ge (by norm_num), bumpProfile_eq_one (by norm_num)]
        norm_num
      · linarith [axisBottom, axisProfile_neg h h0, show axisBottom x =
          axisProfile x - 1 / 100 * bumpProfile (x ^ 2) from rfl]
    · right
      refine ⟨?_, ?_⟩
      · rw [axisBottom, axisProfile_neg_five_halves, bumpProfile,
          Real.smoothTransition.zero_of_nonpos (by norm_num)]
        norm_num
      · rw [deriv_axisBottom, deriv_axisProfile_neg_five_halves]
        have := abs_lt.1 (abs_mul_deriv_bumpProfile_lt (s := -(1 / 100)) (by norm_num)
          ((-(5 / 2) : ℝ) ^ 2))
        linarith [this.1, this.2]
  have hq := contDiff_axisBottom.continuous
  have hq' := contDiff_axisBottom.continuous_deriv (by simp)
  obtain ⟨n, hn⟩ := (isCompact_Icc (a := (-(5 / 2) : ℝ)) (b := 0)).elim_directed_cover
    (fun n : ℕ => {x | deriv axisBottom x + (n : ℝ) * min (axisBottom x) 0 < 0})
    (fun n => isOpen_lt (hq'.add (continuous_const.mul (hq.min continuous_const))) continuous_const)
    (fun x hx => by
      rw [mem_iUnion]
      rcases hneg x hx with h | ⟨h, h'⟩
      · obtain ⟨m, hm⟩ := exists_nat_gt (deriv axisBottom x / -axisBottom x)
        refine ⟨m, ?_⟩
        rw [div_lt_iff₀ (by linarith)] at hm
        show deriv axisBottom x + _ < 0
        rw [min_eq_left h.le]
        linarith
      · exact ⟨0, by simpa using h'⟩)
    (Monotone.directed_le fun a b hab x (hx : _ < (0 : ℝ)) => lt_of_le_of_lt
      (add_le_add_right (mul_le_mul_of_nonpos_right (Nat.cast_le.2 hab) (min_le_right _ _)) _) hx)
  refine ⟨n, Nat.cast_nonneg n, fun x hx h => ?_⟩
  have hx' : -(5 / 2) ≤ x := by
    by_contra! h'
    linarith [modelSection_pos_of_lt (s := -(1 / 100)) (by norm_num)
      (show (x : ℂ).re < -(5 / 2) by simpa using h'), axisBottom_eq x]
  have := hn ⟨hx', hx⟩
  simp only [mem_ofPred_eq, min_eq_left h] at this
  exact this

/-- The nonnegative function which raises the bottom section: constant across the axis where it
matters and falling fast along it. -/
def raiseFun (M δ : ℝ) (w : ℂ) : ℝ :=
  10 * Real.exp (-(M * w.re)) * Real.smoothTransition (1 - 20 * w.re) *
    Real.smoothTransition (2 - modelSection (-(1 / 100)) w / δ)

/-- The raise is smooth. -/
theorem contDiff_raiseFun (M δ : ℝ) : ContDiff ℝ ∞ (raiseFun M δ) :=
  ((contDiff_const.mul (contDiff_const.mul Complex.reCLM.contDiff).neg.exp).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub
      (contDiff_const.mul Complex.reCLM.contDiff)))).mul
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_modelSection _).div_const δ)))

/-- The raise is nonnegative. -/
theorem raiseFun_nonneg (M δ : ℝ) (w : ℂ) : 0 ≤ raiseFun M δ w :=
  mul_nonneg (mul_nonneg (by positivity) (Real.smoothTransition.nonneg _))
    (Real.smoothTransition.nonneg _)

/-- The raise lives where the bottom section is low, left of `1/20`. -/
theorem raiseFun_ne_zero {M δ : ℝ} (hδ : 0 < δ) {w : ℂ} (h : raiseFun M δ w ≠ 0) :
    modelSection (-(1 / 100)) w ≤ 2 * δ ∧ w.re < 1 / 20 := by
  constructor
  · by_contra! h'
    refine h ?_
    have : 2 ≤ modelSection (-(1 / 100)) w / δ := by rw [le_div_iff₀ hδ]; linarith
    rw [raiseFun, Real.smoothTransition.zero_of_nonpos (by linarith :
      2 - modelSection (-(1 / 100)) w / δ ≤ 0), mul_zero]
  · by_contra! h'
    exact h (by rw [raiseFun, Real.smoothTransition.zero_of_nonpos
      (by linarith : 1 - 20 * w.re ≤ 0), mul_zero, zero_mul])

/-- Where the bottom section is low the raise only depends on the place along the axis. -/
theorem raiseFun_of_le {M δ : ℝ} (hδ : 0 < δ) {w : ℂ} (h : modelSection (-(1 / 100)) w ≤ δ) :
    raiseFun M δ w = 10 * Real.exp (-(M * w.re)) * Real.smoothTransition (1 - 20 * w.re) := by
  have : modelSection (-(1 / 100)) w / δ ≤ 1 := by rwa [div_le_one hδ]
  rw [raiseFun, Real.smoothTransition.one_of_one_le
    (by linarith : 1 ≤ 2 - modelSection (-(1 / 100)) w / δ), mul_one]

/-- The slope along the axis of the raise. -/
theorem hasDerivAt_raise (M x : ℝ) :
    ∃ d : ℝ, HasDerivAt (fun x => 10 * Real.exp (-(M * x)) * Real.smoothTransition (1 - 20 * x))
        d x ∧
      d ≤ -M * (10 * Real.exp (-(M * x)) * Real.smoothTransition (1 - 20 * x)) ∧
      (x ≤ 0 → d = -M * (10 * Real.exp (-(M * x)) * Real.smoothTransition (1 - 20 * x))) := by
  have h1 : HasDerivAt (fun x => 10 * Real.exp (-(M * x))) (10 * (Real.exp (-(M * x)) * -(M * 1)))
      x := ((hasDerivAt_id' x).const_mul M).fun_neg.exp.const_mul 10
  have h2 : HasDerivAt (fun x => Real.smoothTransition (1 - 20 * x))
      (deriv Real.smoothTransition (1 - 20 * x) * -(20 * 1)) x :=
    (Canon.hasDerivAt_smoothTransition _).comp x (((hasDerivAt_id' x).const_mul 20).const_sub 1)
  refine ⟨_, h1.mul h2, ?_, fun hx => ?_⟩
  · have := mul_nonneg (by positivity : (0 : ℝ) ≤ 10 * Real.exp (-(M * x)))
      (Real.smoothTransition.monotone.deriv_nonneg (x := 1 - 20 * x))
    nlinarith
  · rw [Canon.deriv_smoothTransition_eq_zero (.inr (by linarith))]
    ring

/-- The functions of a cancellation in its chart: the top section of the model near the disc and
the saddle, the multiplier of the cap and the raise. -/
structure CancelFunctions (X : SaddlePair) (c : Cut) where
  /-- The chart. -/
  plane : ℂ ≃ₘ[ℝ] ℂ
  /-- The top section. -/
  top : ℂ → ℝ
  /-- The multiplier of the cap. -/
  capMul : ℂ → ℝ
  /-- The raise. -/
  raise : ℂ → ℝ
  /-- Where the functions are not those of the pair. -/
  support : Set ℂ
  plane_eq : ∀ w : ℂ, ‖w‖ ≤ 3 / 2 → plane w = X.chart 0 w
  plane_mem_iff : ∀ w, plane w ∈ c.chart '' closedBall 0 1 ↔ w ∈ modelDisc
  contDiff_top : ContDiff ℝ ∞ top
  contDiff_capMul : ContDiff ℝ ∞ capMul
  contDiff_raise : ContDiff ℝ ∞ raise
  capMul_nonneg : ∀ w, 0 ≤ capMul w
  raise_nonneg : ∀ w, 0 ≤ raise w
  exists_ratio : ∀ w, ∃ k > 0,
    top w = k * (X.sectionFun (1 / 100) (-(1 / 100)) (plane w) / X.factor 0)
  top_eq : ∀ w : ℂ, ‖w‖ ≤ 3 / 2 → top w = modelSection (1 / 100) w
  fderiv_top_ne_zero : ∀ w, top w = 0 → fderiv ℝ top w ≠ 0
  capMul_pos : ∀ w ∈ modelDisc,
    0 < capMul w ∧ top w = (‖c.chart.symm (plane w)‖ ^ 2 - 1) * capMul w
  raise_pos_of_capMul : ∀ w, capMul w ≠ 0 → 0 < raise w
  raise_pos_zero : 0 < raise 0
  top_pos : ∀ w, 0 < raise w → w ∉ modelDisc → 0 < top w
  top_add_raise_pos : ∀ w, 0 < raise w → 0 < top w + raise w
  fderiv_ne_zero : ∀ w, 0 < raise w → ∀ b a : ℝ, b ∈ Icc (-(1 / 50)) 0 → 0 ≤ a →
    (a < 1 → b = -(1 / 50)) → top w + b * saddleBump w + a * raise w = 0 →
    fderiv ℝ (fun y => top y + b * saddleBump y + a * raise y) w ≠ 0
  isCompact_support : IsCompact support
  ball_subset_support : closedBall 0 1 ⊆ support
  mem_support : ∀ w, raise w ≠ 0 → w ∈ support
  disjoint_box : Disjoint (plane '' support) (X.chart 1 '' closedBall 0 1)

/-- **The functions of a cancellation exist.** -/
theorem SaddlePair.exists_cancelFunctions {X : SaddlePair} {c : Cut} (hL : X.IsLoop c.chart)
    (hempty : ∀ v ∈ c.chart '' ball 0 1, X.sectionFun (1 / 100) (-(1 / 100)) v ≠ 0) :
    Nonempty (CancelFunctions X c) := by
  obtain ⟨Λ, hΛ, hfac, hΛpos⟩ := exists_loop_quotient hL hempty
  obtain ⟨Ω, hΩ, hΩD⟩ := exists_planeChart hL hempty
  obtain ⟨R, hR, hRs⟩ := exists_modelDisc_chart
  have hf0 := X.factor_pos 0
  set f : ℂ → ℝ := fun w => X.sectionFun (1 / 100) (-(1 / 100)) (Ω w) / X.factor 0 with hfdef
  set e : ℂ → ℝ := fun w => ‖c.chart.symm (Ω w)‖ ^ 2 - 1 with hedef
  set ψ : ℂ ≃ₘ[ℝ] ℂ := c.chart.trans Ω.symm with hψdef
  have hψe : ∀ w, ‖ψ.symm w‖ ^ 2 - 1 = e w := fun w => rfl
  have hψD : ψ '' closedBall 0 1 = modelDisc := Set.ext fun w => by
    rw [← hΩD]
    exact ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, by rw [← h]; exact (Ω.apply_symm_apply _).symm⟩,
      fun ⟨u, hu, h⟩ => ⟨u, hu, (congrArg Ω.symm h).trans (Ω.symm_apply_apply w)⟩⟩
  have hψs : ψ '' sphere 0 1 = {w | modelSection (1 / 100) w = 0 ∧ w.re ≤ 0} := by
    have e1 : ψ '' frontier (closedBall 0 1) = frontier (ψ '' closedBall 0 1) :=
      ψ.toHomeomorph.image_frontier _
    have e2 : R '' frontier (closedBall 0 1) = frontier (R '' closedBall 0 1) :=
      R.toHomeomorph.image_frontier _
    rw [frontier_closedBall (0 : ℂ) one_ne_zero] at e1 e2
    rw [e1, hψD, ← hR, ← e2, hRs]
  obtain ⟨ΛM, hΛM, hMfac, hMne⟩ := exists_disc_quotient ψ (contDiff_modelSection (1 / 100))
    (fun w hw => by rw [hψs] at hw; exact hw.1)
    (fun w hw h => by
      have h' : w ∈ ψ '' sphere 0 1 :=
        hψs ▸ ⟨h, (hψD ▸ image_mono ball_subset_closedBall hw : w ∈ modelDisc).2⟩
      exact disjoint_left.1 ((disjoint_image_iff ψ.injective).2
        (disjoint_left.2 fun u hu hu' => (mem_ball.1 hu).ne (mem_sphere.1 hu'))) hw h')
    (fun w hw => by
      rw [hψs] at hw
      exact fderiv_modelSection_ne_zero_of_mem ⟨hw.1.le, hw.2⟩ hw.1)
  simp only [hψe] at hMfac
  have hΛMpos : ∀ w ∈ modelDisc, 0 < ΛM w := fun w hw => by
    by_contra! hle
    -- it would be negative at the centre
    have h0 : ψ 0 ∈ modelDisc := hψD ▸ mem_image_of_mem ψ (mem_closedBall_self zero_le_one)
    have hc : 0 ≤ ΛM (ψ 0) := by
      have h1 := hMfac (ψ 0)
      rw [← hψe, ψ.symm_apply_apply] at h1
      norm_num at h1
      linarith [h0.1]
    obtain ⟨y, hy, hy0⟩ := ((convex_closedBall (0 : ℂ) 1).isPreconnected.image _
      ψ.continuous.continuousOn).intermediate_value₂ (hψD ▸ hw)
      (mem_image_of_mem ψ (mem_closedBall_self zero_le_one)) hΛM.continuous.continuousOn
      continuousOn_const hle hc
    exact hMne y hy hy0
  set Λf : ℂ → ℝ := fun w => Λ (Ω w) / X.factor 0 with hΛfdef
  have hΛf : ContDiff ℝ ∞ Λf := (hΛ.comp Ω.contDiff).div_const _
  have hffac : ∀ w, f w = e w * Λf w := fun w => by
    simp only [hfdef, hΛfdef, hfac, hedef]
    ring
  have hec : ContDiff ℝ ∞ e :=
    ((contDiff_norm_sq ℝ).comp (c.chart.symm.contDiff.comp Ω.contDiff)).sub contDiff_const
  have hfc : ContDiff ℝ ∞ f := ((X.contDiff_sectionFun _ _).comp Ω.contDiff).div_const _
  have hfreg : ∀ w, f w = 0 → fderiv ℝ f w ≠ 0 := fun w hw hd => by
    simp only [hfdef, div_eq_zero_iff, hf0.ne', or_false] at hw
    refine X.fderiv_topSection_ne_zero hw ?_
    have h2 : X.sectionFun (1 / 100) (-(1 / 100)) =
        fun v => X.factor 0 * f (Ω.symm v) := funext fun v => by
      simp only [hfdef, Ω.apply_symm_apply]
      field_simp
    have hdiff : DifferentiableAt ℝ (fun v => f (Ω.symm v)) (Ω w) :=
      (hfc.comp Ω.symm.contDiff).differentiable (by simp) _
    rw [h2, fderiv_const_mul hdiff,
      fderiv_fun_comp _ (hfc.differentiable (by simp) _)
      (Ω.symm.contDiff.differentiable (by simp) _), Ω.symm_apply_apply, hd,
      ContinuousLinearMap.zero_comp, smul_zero]
  have hfM : ∀ w : ℂ, ‖w‖ ≤ 3 / 2 → f w = modelSection (1 / 100) w := fun w hw => by
    simp only [hfdef]
    rw [hΩ w hw, X.sectionFun_chart_zero (by linarith), mul_div_cancel_left₀ _ hf0.ne']
  -- where the two top sections are multiples of one equation
  set W : Set ℂ := {w | 0 < ΛM w} ∩ {w | 0 < Λf w} ∩ Ω ⁻¹' (X.chart 1 '' closedBall 0 1)ᶜ
  have hW : IsOpen W := ((isOpen_lt continuous_const hΛM.continuous).inter
    (isOpen_lt continuous_const hΛf.continuous)).inter
    (((isCompact_closedBall (0 : ℂ) 1).image (X.chart 1).continuous).isClosed.isOpen_compl.preimage
      Ω.continuous)
  have hDW : modelDisc ⊆ W := fun w hw =>
    ⟨⟨hΛMpos w hw, div_pos (hΛpos _ ((hΩD w).2 hw)) hf0⟩,
      disjoint_left.1 hL.disjoint_box ((hΩD w).2 hw)⟩
  have hDc : IsCompact modelDisc := hψD ▸ (isCompact_closedBall (0 : ℂ) 1).image ψ.continuous
  obtain ⟨χ₀, hχ₀, hχ1, hχc, hχW⟩ := Canon.exists_contDiff_bump hDc hW hDW
  set χ : ℂ → ℝ := fun w => Real.smoothTransition (χ₀ w) with hχdef
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp hχ₀
  have hχout : ∀ w ∉ W, ∀ᶠ y in 𝓝 w, χ y = 0 := fun w hw =>
    Filter.mem_of_superset ((isClosed_tsupport χ₀).isOpen_compl.mem_nhds fun h => hw (hχW h))
      fun y hy => by simp [hχdef, image_eq_zero_of_notMem_tsupport hy]
  obtain ⟨U₁, hU₁, hDU₁, hU₁1⟩ := eventually_nhdsSet_iff_exists.1 hχ1
  set S : ℂ → ℝ := fun w => χ w * modelSection (1 / 100) w + (1 - χ w) * f w with hSdef
  set Λ' : ℂ → ℝ := fun w => χ w * ΛM w + (1 - χ w) * Λf w with hΛ'def
  have hSfac : ∀ w, S w = e w * Λ' w := fun w => by
    simp only [hSdef, hΛ'def, hMfac, hffac]
    ring
  have hSc : ContDiff ℝ ∞ S :=
    (hχ.mul (contDiff_modelSection _)).add ((contDiff_const.sub hχ).mul hfc)
  have hΛ' : ContDiff ℝ ∞ Λ' := (hχ.mul hΛM).add ((contDiff_const.sub hχ).mul hΛf)
  have hΛ'pos : ∀ w ∈ W, 0 < Λ' w := fun w hw => by
    rcases (Real.smoothTransition.nonneg (χ₀ w)).lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos h hw.1.1)
        (mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _)) hw.1.2.le)
    · simp only [hΛ'def, hχdef, ← h]
      simpa using hw.1.2
  set U₀ : Set ℂ := ball 0 (3 / 2) ∪ U₁ ∩ W
  have hU₀ : IsOpen U₀ := isOpen_ball.union (hU₁.inter hW)
  have hSM : ∀ w ∈ U₀, S w = modelSection (1 / 100) w := by
    rintro w (hw | hw)
    · simp only [hSdef, hfM w (mem_ball_zero_iff.1 hw).le]
      ring
    · simp [hSdef, hχdef, hU₁1 w hw.1]
  -- the low values of the bottom section are where the top one is that of the model
  set Z : ℝ → Set ℂ := fun δ => {w | modelSection (-(1 / 100)) w ≤ δ ∧ w.re ≤ 1 / 20} with hZdef
  have hZc : ∀ δ ≤ (1 : ℝ), IsCompact (Z δ) := fun δ hδ => by
    refine isCompact_of_isClosed_isBounded ((isClosed_le (contDiff_modelSection _).continuous
      continuous_const).inter (isClosed_le Complex.continuous_re continuous_const))
      ((isBounded_closedBall (x := (0 : ℂ)) (r := 8)).subset ?_)
    rintro w ⟨h1, h2⟩
    have h3 : w.im ^ 2 + axisProfile w.re + -(1 / 100) * saddleBump w ≤ δ := h1
    have h4 : -3 ≤ w.re := by
      by_contra! h
      rw [axisProfile_of_le h.le] at h3
      nlinarith [(saddleBump_mem_Icc w).2, sq_nonneg w.im]
    rw [mem_closedBall_zero_iff]
    nlinarith [sq_norm_eq_re_im w, neg_sq_le_axisProfile w.re, (saddleBump_mem_Icc w).2,
      norm_nonneg w]
  have hZ0 : ∀ w, modelSection (-(1 / 100)) w ≤ 0 → w.re ≤ 1 / 20 → w ∈ U₀ := fun w h1 h2 => by
    rcases lt_or_ge ‖w‖ (3 / 2) with h | h
    · exact .inl (mem_ball_zero_iff.2 h)
    · have hB : saddleBump w = 0 := saddleBump_eq_zero (by linarith)
      have h1' : modelSection (1 / 100) w ≤ 0 := by
        simpa [modelSection, hB] using h1
      have hre : w.re ≤ 0 := by
        by_contra! h'
        linarith [modelSection_pos_of_strip (w := w) (by linarith) (by linarith)]
      exact .inr ⟨hDU₁ ⟨h1', hre⟩, hDW ⟨h1', hre⟩⟩
  obtain ⟨δ, hδ, hδ1, hZU⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 200 ∧ Z (2 * δ) ⊆ U₀ := by
    rcases (Z 1 \ U₀).eq_empty_or_nonempty with h | hne
    · refine ⟨1 / 200, by norm_num, le_rfl, fun w hw => by_contra fun hwU => ?_⟩
      exact h.subset (show w ∈ Z 1 \ U₀ from ⟨⟨hw.1.trans (by norm_num), hw.2⟩, hwU⟩)
    · obtain ⟨m, hm, hmin⟩ := ((hZc 1 le_rfl).diff hU₀).exists_isMinOn hne
        (contDiff_modelSection (-(1 / 100))).continuous.continuousOn
      have hpos : 0 < modelSection (-(1 / 100)) m := not_le.1 fun h => hm.2 (hZ0 m h hm.1.2)
      refine ⟨min (1 / 200) (modelSection (-(1 / 100)) m / 3), lt_min (by norm_num) (by linarith),
        min_le_left _ _, fun w hw => by_contra fun hwU => ?_⟩
      have h1 : w ∈ Z 1 \ U₀ := ⟨⟨hw.1.trans (by
        linarith [min_le_left (1 / 200 : ℝ) (modelSection (-(1 / 100)) m / 3)]), hw.2⟩, hwU⟩
      linarith [show modelSection (-(1 / 100)) m ≤ modelSection (-(1 / 100)) w from hmin h1, hw.1,
        min_le_right (1 / 200 : ℝ) (modelSection (-(1 / 100)) m / 3)]
  obtain ⟨M, hM0, hM⟩ := exists_axisRate
  have hZmem : ∀ w, 0 < raiseFun M δ w → w ∈ Z (2 * δ) ∧ w.re < 1 / 20 := fun w hw =>
    ⟨⟨(raiseFun_ne_zero hδ hw.ne').1, (raiseFun_ne_zero hδ hw.ne').2.le⟩,
      (raiseFun_ne_zero hδ hw.ne').2⟩
  have hbot : ∀ w, modelSection (1 / 100) w =
      modelSection (-(1 / 100)) w + 1 / 50 * saddleBump w := fun w => by
    simp only [modelSection]
    ring
  have hraiseD : ∀ w ∈ modelDisc, 0 < raiseFun M δ w := fun w hw => by
    rw [raiseFun_of_le hδ (by linarith [hbot w, hw.1, (saddleBump_mem_Icc w).1])]
    exact mul_pos (by positivity)
      (Real.smoothTransition.pos_of_pos (by linarith [re_le_of_mem_modelDisc hw]))
  have htop_pos : ∀ w, 0 < raiseFun M δ w → w ∉ modelDisc → 0 < S w := fun w hw hwD => by
    obtain ⟨hwZ, hre⟩ := hZmem w hw
    rw [hSM w (hZU hwZ)]
    rcases le_or_gt w.re 0 with h | h
    · exact not_le.1 fun h' => hwD ⟨h', h⟩
    · exact modelSection_pos_of_strip (by linarith) (by linarith)
  -- where the raise is the profile along the axis it dominates the bottom section
  have hlarge : ∀ w ∈ Z (2 * δ), w.re ≤ 0 → 0 <
      modelSection (-(1 / 100)) w +
        10 * Real.exp (-(M * w.re)) * Real.smoothTransition (1 - 20 * w.re) := fun w hw hre => by
    have h1 := modelSection_re_le (s := -(1 / 100)) (by norm_num) w
    rw [← axisBottom_eq] at h1
    have h2 : axisBottom w.re = axisProfile w.re - 1 / 100 * bumpProfile (w.re ^ 2) := rfl
    have h3 : (10 : ℝ) ≤ 10 * Real.exp (-(M * w.re)) :=
      le_mul_of_one_le_right (by norm_num) (Real.one_le_exp (by nlinarith))
    rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 1 - 20 * w.re), mul_one]
    have h4 : -3 ≤ w.re := by
      by_contra! h
      linarith [modelSection_pos_of_lt (s := -(1 / 100)) (w := (w.re : ℂ)) (by norm_num)
        (by simp; linarith), axisBottom_eq w.re,
        (show axisBottom w.re ≤ 2 * δ from h1.trans hw.1), axisProfile_of_le h.le,
        (bumpProfile_mem_Icc (w.re ^ 2)).2, sq_nonneg w.re,
        show (9 : ℝ) ≤ w.re ^ 2 by nlinarith]
    nlinarith [neg_sq_le_axisProfile w.re, (bumpProfile_mem_Icc (w.re ^ 2)).2]
  obtain ⟨κ, hκ, hκ1, hκc, hκs⟩ := Canon.exists_contDiff_bump hDc
    (hW.inter (isOpen_lt continuous_const (contDiff_raiseFun M δ).continuous))
    (subset_inter hDW hraiseD)
  refine ⟨{
    plane := Ω
    top := S
    capMul := fun w => κ w ^ 2 * Λ' w
    raise := raiseFun M δ
    support := closedBall 0 1 ∪ Z (2 * δ)
    plane_eq := hΩ
    plane_mem_iff := hΩD
    contDiff_top := hSc
    contDiff_capMul := (hκ.pow 2).mul hΛ'
    contDiff_raise := contDiff_raiseFun M δ
    capMul_nonneg := fun w => ?_
    raise_nonneg := raiseFun_nonneg M δ
    exists_ratio := fun w => ?_
    top_eq := fun w hw => by simp only [hSdef, hfM w hw]; ring
    fderiv_top_ne_zero := fun w hw => ?_
    capMul_pos := fun w hw => ⟨by simpa [hκ1.self_of_nhdsSet w hw] using hΛ'pos w (hDW hw),
      by simp [hκ1.self_of_nhdsSet w hw, hSfac, hedef]⟩
    raise_pos_of_capMul := fun w hw => ?_
    raise_pos_zero := ?_
    top_pos := htop_pos
    top_add_raise_pos := fun w hw => ?_
    fderiv_ne_zero := fun w hw b a hb ha hab hz hd => ?_
    isCompact_support := (isCompact_closedBall _ _).union (hZc _ (by linarith))
    ball_subset_support := subset_union_left
    mem_support := fun w hw =>
      .inr (hZmem w ((raiseFun_nonneg M δ w).lt_of_ne' hw)).1
    disjoint_box := disjoint_left.2 ?_ }⟩
  · by_cases h : w ∈ tsupport κ
    · exact mul_nonneg (sq_nonneg _) (hΛ'pos w (hκs h).1).le
    · simp [image_eq_zero_of_notMem_tsupport h]
  · show ∃ k > 0, S w = k * f w
    by_cases hw : w ∈ W
    · refine ⟨Λ' w / Λf w, div_pos (hΛ'pos w hw) hw.1.2, ?_⟩
      rw [hSfac, hffac]
      have hne : Λf w ≠ 0 := ne_of_gt (show 0 < Λf w from hw.1.2)
      field_simp
    · exact ⟨1, one_pos, by simp [hSdef, (hχout w hw).self_of_nhds]⟩
  · by_cases hwW : w ∈ W
    · intro hd
      have he : e w = 0 := by
        rw [hSfac] at hw
        exact (mul_eq_zero.1 hw).resolve_right (hΛ'pos w hwW).ne'
      rw [show S = fun y => e y * Λ' y from funext hSfac,
        fderiv_fun_mul (hec.differentiable (by simp) w) (hΛ'.differentiable (by simp) w), he,
        zero_smul, zero_add, smul_eq_zero] at hd
      refine hfreg w (by rw [hffac, he, zero_mul]) ?_
      rw [show f = fun y => e y * Λf y from funext hffac,
        fderiv_fun_mul (hec.differentiable (by simp) w) (hΛf.differentiable (by simp) w), he,
        hd.resolve_left (hΛ'pos w hwW).ne', zero_smul, smul_zero, add_zero]
    · have hev : S =ᶠ[𝓝 w] f := (hχout w hwW).mono fun y hy => by simp [hSdef, hy]
      rw [hev.fderiv_eq]
      exact hfreg w (hev.eq_of_nhds ▸ hw)
  · have h : w ∈ tsupport κ := by_contra fun h => hw (by
      simp [image_eq_zero_of_notMem_tsupport h])
    exact (hκs h).2
  · rw [raiseFun_of_le hδ]
    · simp
    · rw [modelSection_eq (by simp), saddleBump_eq_one (by simp), saddleForm]
      simp
      linarith
  · obtain ⟨hwZ, hre⟩ := hZmem w hw
    rcases lt_or_ge 0 (S w) with h | h
    · linarith
    have hwD : w ∈ modelDisc := by_contra fun h' => (htop_pos w hw h').not_ge h
    rw [hSM w (hZU hwZ), hbot] at h ⊢
    rw [raiseFun_of_le hδ (by linarith [(saddleBump_mem_Icc w).1])]
    linarith [hlarge w hwZ hwD.2, (saddleBump_mem_Icc w).1]
  · obtain ⟨hwZ, hre⟩ := hZmem w hw
    have hev₀ : ∀ᶠ y in 𝓝 w, S y = modelSection (-(1 / 100)) y + 1 / 50 * saddleBump y :=
      Filter.mem_of_superset (hU₀.mem_nhds (hZU hwZ)) fun y hy => (hSM y hy).trans (hbot y)
    have hlow : modelSection (-(1 / 100)) w < δ := by
      by_contra! hge
      rw [hev₀.self_of_nhds] at hz
      nlinarith [mul_nonneg ha hw.le, (saddleBump_mem_Icc w).1, hb.1]
    set s : ℝ := 1 / 100 + b with hs
    have hsabs : |s| ≤ 1 / 100 := abs_le.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩
    let r : ℝ → ℝ := fun x => 10 * Real.exp (-(M * x)) * Real.smoothTransition (1 - 20 * x)
    have hev : (fun y => S y + b * saddleBump y + a * raiseFun M δ y) =ᶠ[𝓝 w]
        fun y => modelSection s y + a * r y.re := by
      filter_upwards [hev₀,
        (contDiff_modelSection (-(1 / 100))).continuous.continuousAt.eventually_lt
        continuousAt_const hlow] with y hy hy'
      rw [hy, raiseFun_of_le hδ hy'.le, ← hbot y, hs, modelSection_add]
    obtain ⟨d, hd', hdle, hdeq⟩ := hasDerivAt_raise M w.re
    have hder : HasFDerivAt (fun y => modelSection s y + a * r y.re)
        (fderiv ℝ (modelSection s) w + a • (d • Complex.reCLM)) w :=
      ((contDiff_modelSection s).differentiable (by simp) w).hasFDerivAt.add
        ((hd'.comp_hasFDerivAt w Complex.reCLM.hasFDerivAt).const_mul a)
    rw [hev.fderiv_eq, hder.fderiv] at hd
    have hz' : modelSection s w + a * r w.re = 0 := hev.eq_of_nhds ▸ hz
    have hI := congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) hd
    have h1 := congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) hd
    simp only [add_apply, smul_apply, smul_eq_mul, Complex.reCLM_apply, zero_apply,
      fderiv_modelSection_I, fderiv_modelSection_one, Complex.I_re, Complex.one_re, mul_zero,
      add_zero, mul_one] at hI h1
    have hb' := abs_lt.1 (abs_mul_deriv_bumpProfile_lt hsabs (‖w‖ ^ 2))
    have him : w.im = 0 := by
      rcases mul_eq_zero.1 hI with h | h <;> linarith
    have hw' : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [him])
    have hr0 : 0 ≤ r w.re := mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)
    rcases lt_or_ge 0 w.re with hx | hx
    · rw [deriv_axisProfile_of_gt (by linarith)] at h1
      have hdneg : d ≤ 0 := hdle.trans (by nlinarith [mul_nonneg hM0 hr0])
      nlinarith [mul_nonpos_iff.2 (.inl ⟨ha, hdneg⟩)]
    · by_cases ha1 : a < 1
      · have hs' : s = -(1 / 100) := by rw [hs, hab ha1]; norm_num
        rw [hs', hw', Complex.ofReal_re, ← axisBottom_eq] at hz'
        rw [hs', hw', Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_re,
          ← deriv_axisBottom, hdeq hx] at h1
        have hq : axisBottom w.re ≤ 0 := by nlinarith [mul_nonneg ha hr0]
        nlinarith [hM w.re hx hq]
      · have h3 : modelSection s w = modelSection (-(1 / 100)) w +
            (s + 1 / 100) * saddleBump w := by
          simp only [modelSection]
          ring
        nlinarith [hlarge w hwZ hx, mul_le_mul_of_nonneg_right (not_lt.1 ha1) hr0,
          mul_nonneg (show (0 : ℝ) ≤ s + 1 / 100 by linarith [hb.1]) (saddleBump_mem_Icc w).1]
  · rintro _ ⟨w, hw, rfl⟩
    have hwU : w ∈ U₀ := by
      rcases hw with h | h
      · exact .inl (closedBall_subset_ball (by norm_num) h)
      · exact hZU h
    rcases hwU with h | h
    · rw [hΩ w (mem_ball_zero_iff.1 h).le]
      exact X.chart_notMem (by decide) (by linarith [mem_ball_zero_iff.1 h])
    · exact h.2.2

end HandleCalculus.Gamma4

end
