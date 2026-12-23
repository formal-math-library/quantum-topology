/-
Slices of solutions of switched end equations: no slice vanishes alone, and far to the right some
slice rotates no faster than the limit equation.
-/
import Canon.Lemmas.GaugeAnalysis.CanonicalFraming.CircleIntegral
import Canon.Lemmas.FloerApplications.Taubes.Independence.Notions
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Slices

For a solution `u` let `f = ∫ |u|²` and `g = ∫ ⟪uₛ, u⟫` over a circle.  Then `f' = 2 g` and
`g' = 2 ∫ |uₛ|² - ∫ ⟪Vₛ u, u⟫`, so `R = g / f` satisfies `R' ≥ -|Vₛ|`.  For `s ≥ 0` it increases
to a limit that is at most zero, and where `R'` is small the angle of the slice rotates no faster
than the equation of `S`, up to an error of small integral.

## Main results

* `GaugeAnalysis.eq_zero_of_slice`, `exists_rotating_slice`.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter MeasureTheory FarFloer.Taubes

noncomputable section

namespace GaugeAnalysis

variable {V : ℝ → ℝ → ℂ →L[ℝ] ℂ} {S : ℝ → ℂ →L[ℝ] ℂ} {σ : ℝ → ℝ} {u : CylinderField} {c : ℝ}

/-- The square of the norm of a slice. -/
def sliceNorm (u : CylinderField) (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, ‖u s t‖ ^ 2

/-- Half the derivative of `sliceNorm`. -/
def sliceGrowth (u : CylinderField) (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ⟪timeDerivative u s t, u s t⟫

/-- The derivative of a switched potential along the axis. -/
def potentialRate (V : ℝ → ℝ → ℂ →L[ℝ] ℂ) (s t : ℝ) : ℂ →L[ℝ] ℂ :=
  fderiv ℝ (fun q : ℝ × ℝ => V q.1 q.2) (s, t) (1, 0)

/-- The potential has this derivative. -/
theorem hasDerivAt_potential (hV : IsSwitched V S σ) (s t : ℝ) :
    HasDerivAt (fun x => V x t) (potentialRate V s t) s :=
  (hV.smooth.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt (f := fun x => (x, t)) s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))

/-- The derivative of the potential is continuous. -/
theorem continuous_potentialRate (hV : IsSwitched V S σ) :
    Continuous fun q : ℝ × ℝ => potentialRate V q.1 q.2 :=
  ((hV.smooth.fderiv_right (m := 0) (by simp)).continuous).clm_apply continuous_const

/-- The derivative of the potential has period one. -/
theorem periodic_potentialRate (hV : IsSwitched V S σ) (s : ℝ) :
    Function.Periodic (potentialRate V s) 1 := fun t => by
  rw [← (hasDerivAt_potential hV s (t + 1)).deriv, ← (hasDerivAt_potential hV s t).deriv]
  exact congrArg (deriv · s) (funext fun x => hV.periodic x t)

/-- On a compact interval the derivative of the potential is bounded. -/
theorem exists_potentialRate_le (hV : IsSwitched V S σ) (a b : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc a b, ∀ t, ‖potentialRate V s t‖ ≤ L := by
  obtain ⟨L, hL⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc a b ×ˢ Icc (0 : ℝ) 1) (continuous_potentialRate hV).continuousOn
  refine ⟨max L 0, le_max_right _ _, fun s hs t => ?_⟩
  obtain ⟨t', ht', e⟩ := (periodic_potentialRate hV s).exists_mem_Ico₀ one_pos t
  rw [e]
  exact (hL (s, t') ⟨hs, Ico_subset_Icc_self ht'⟩).trans (le_max_left _ _)

/-- The derivative of the norm of a slice. -/
theorem hasDerivAt_sliceNorm (hu : IsPeriodicField u) (s : ℝ) :
    HasDerivAt (sliceNorm u) (2 * sliceGrowth u s) s := by
  have hG : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => ‖u q.1 q.2‖ ^ 2) (univ ×ˢ univ) :=
    ((hu.smooth.of_le (by simp)).norm_sq ℝ).contDiffOn
  refine (hasDerivAt_circleIntegral isOpen_univ hG (mem_univ s)).congr_deriv ?_
  rw [sliceGrowth, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  show fderiv ℝ (fun q : ℝ × ℝ => ‖u q.1 q.2‖ ^ 2) (s, t) (1, 0) =
    2 * ⟪timeDerivative u s t, u s t⟫
  rw [(hasDerivAt_band_fst isOpen_univ hG (mem_univ s) t).unique
    (hu.hasDerivAt_fst s t).norm_sq, timeDerivative, (hu.hasDerivAt_fst s t).deriv, real_inner_comm]

/-- The two mixed derivatives of a field agree. -/
theorem circleDerivative_timeDerivative (hu : IsPeriodicField u) (s t : ℝ) :
    circleDerivative (timeDerivative u) s t = timeDerivative (circleDerivative u) s t := by
  set W : ℝ × ℝ → ℂ := fun q => u q.1 q.2
  have hd : DifferentiableAt ℝ (fderiv ℝ W) (s, t) :=
    (hu.smooth.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable one_ne_zero (s, t)
  have e1 : timeDerivative u = fun x y => fderiv ℝ W (x, y) (1, 0) :=
    funext₂ fun x y => (hu.hasDerivAt_fst x y).deriv
  have e2 : circleDerivative u = fun x y => fderiv ℝ W (x, y) (0, 1) :=
    funext₂ fun x y => (hu.hasDerivAt_snd x y).deriv
  have h1 := (hu.timeDerivative.hasDerivAt_snd s t).deriv
  have h2 := (hu.circleDerivative.hasDerivAt_fst s t).deriv
  rw [e1] at h1
  rw [e2] at h2
  show deriv (timeDerivative u s) t = deriv (fun x => circleDerivative u x t) s
  rw [e1, e2, h1, h2, fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using (hu.smooth.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.2 le_top)) (0, 1) (1, 0)

/-- The derivative of the growth of a slice of a solution. -/
theorem hasDerivAt_sliceGrowth (hV : IsSwitched V S σ) (hu : IsPeriodicField u)
    (h : ∀ s > c, ∀ t, cylinderOperator V u s t = 0) {s : ℝ} (hs : c < s) :
    HasDerivAt (sliceGrowth u) ((2 * ∫ t in (0 : ℝ)..1, ‖timeDerivative u s t‖ ^ 2) -
      ∫ t in (0 : ℝ)..1, ⟪potentialRate V s t (u s t), u s t⟫) s := by
  set w := timeDerivative u with hwdef
  have hw : IsPeriodicField w := hu.timeDerivative
  have hG : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => ⟪w q.1 q.2, u q.1 q.2⟫) (univ ×ˢ univ) :=
    ((hw.smooth.of_le (by simp)).inner ℝ (hu.smooth.of_le (by simp))).contDiffOn
  refine (hasDerivAt_circleIntegral isOpen_univ hG (mem_univ s)).congr_deriv ?_
  have hcont : ∀ {f : CylinderField}, IsPeriodicField f → Continuous (f s) := fun hf =>
    hf.continuous_right s
  have hrate : Continuous fun t => ⟪potentialRate V s t (u s t), u s t⟫ :=
    (((continuous_potentialRate hV).comp (Continuous.prodMk_right s)).clm_apply
      (hcont hu)).inner (hcont hu)
  have hVc : Continuous fun t => V s t := hV.smooth.continuous.comp (Continuous.prodMk_right s)
  have hpoint : ∀ t, fderiv ℝ (fun q : ℝ × ℝ => ⟪w q.1 q.2, u q.1 q.2⟫) (s, t) (1, 0) =
      (2 * ‖w s t‖ ^ 2 - ⟪potentialRate V s t (u s t), u s t⟫) +
        (⟪-(Complex.I * w s t), circleDerivative u s t⟫ +
          ⟪-(Complex.I * circleDerivative w s t), u s t⟫) := fun t => by
    rw [(hasDerivAt_band_fst isOpen_univ hG (mem_univ s) t).unique
      (((hw.hasDerivAt_fst s t).differentiableAt.hasDerivAt).inner ℝ
        ((hu.hasDerivAt_fst s t).differentiableAt.hasDerivAt))]
    have he : (fun x => w x t) =ᶠ[𝓝 s]
        fun x => -(Complex.I * circleDerivative u x t) - V x t (u x t) := by
      filter_upwards [Ioi_mem_nhds hs] with x hx
      have := h x hx t
      simp only [cylinderOperator] at this
      simp only [w, timeDerivative, circleDerivative]
      linear_combination this
    have hd : HasDerivAt (fun x => -(Complex.I * circleDerivative u x t) - V x t (u x t))
        (-(Complex.I * circleDerivative w s t) -
          (potentialRate V s t (u s t) + V s t (w s t))) s := by
      have h1 : HasDerivAt (fun x => circleDerivative u x t) (circleDerivative w s t) s := by
        rw [hwdef, circleDerivative_timeDerivative hu s t]
        exact (hu.circleDerivative.hasDerivAt_fst s t).differentiableAt.hasDerivAt
      exact ((h1.const_mul Complex.I).fun_neg).fun_sub ((hasDerivAt_potential hV s t).clm_apply
        (hu.hasDerivAt_fst s t).differentiableAt.hasDerivAt)
    rw [he.deriv_eq, hd.deriv]
    have hw0 : w s t = -(Complex.I * circleDerivative u s t) - V s t (u s t) := he.eq_of_nhds
    have hswap : ⟪V s t (w s t), u s t⟫ = ⟪w s t, V s t (u s t)⟫ := hV.symm s t _ _
    have hnorm : ‖w s t‖ ^ 2 = ⟪w s t, w s t⟫ := (real_inner_self_eq_norm_sq _).symm
    show ⟪w s t, deriv (fun x => u x t) s⟫ + _ = _
    rw [show deriv (fun x => u x t) s = w s t from rfl, inner_sub_left, inner_add_left, hswap, hnorm]
    have : ⟪w s t, w s t⟫ = ⟪w s t, -(Complex.I * circleDerivative u s t)⟫ -
        ⟪w s t, V s t (u s t)⟫ := by rw [← inner_sub_right, ← hw0]
    have hI : ⟪w s t, -(Complex.I * circleDerivative u s t)⟫ =
        -⟪-(Complex.I * w s t), circleDerivative u s t⟫ := by
      simp only [Complex.inner, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]
      ring
    linarith
  have i1 : IntervalIntegrable (fun t => 2 * ‖w s t‖ ^ 2 -
      ⟪potentialRate V s t (u s t), u s t⟫) volume 0 1 :=
    (((hcont hw).norm.pow 2).const_mul 2 |>.sub hrate).intervalIntegrable _ _
  have hd : ∀ t, HasDerivAt (fun t => ⟪-(Complex.I * w s t), u s t⟫)
      (⟪-(Complex.I * w s t), circleDerivative u s t⟫ +
        ⟪-(Complex.I * circleDerivative w s t), u s t⟫) t := fun t =>
    (((hw.hasDerivAt_snd s t).differentiableAt.hasDerivAt.const_mul Complex.I).fun_neg).inner ℝ
      (hu.hasDerivAt_snd s t).differentiableAt.hasDerivAt
  have i2 : IntervalIntegrable (fun t => ⟪-(Complex.I * w s t), circleDerivative u s t⟫ +
      ⟪-(Complex.I * circleDerivative w s t), u s t⟫) volume 0 1 :=
    ((((continuous_const.mul (hcont hw)).neg).inner (hcont hu.circleDerivative)).add
      (((continuous_const.mul (hcont hw.circleDerivative)).neg).inner
        (hcont hu))).intervalIntegrable _ _
  have j1 : IntervalIntegrable (fun t => 2 * ‖w s t‖ ^ 2) volume 0 1 :=
    (((hcont hw).norm.pow 2).const_mul 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr fun t _ => hpoint t, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) i2,
    intervalIntegral.integral_sub j1 (hrate.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  have p1 : u s 1 = u s 0 := by simpa using hu.periodic s 0
  have p2 : w s 1 = w s 0 := by simpa using hw.periodic s 0
  simp [p1, p2]

/-- The square of a slice vanishes only for the zero slice. -/
theorem eq_zero_of_sliceNorm (hu : IsPeriodicField u) {s : ℝ} (h : sliceNorm u s = 0) (t : ℝ) :
    u s t = 0 := by
  obtain ⟨t', ht', e⟩ := (hu.periodic s).exists_mem_Ico₀ one_pos t
  rw [e]
  by_contra h0
  refine absurd h (ne_of_gt ?_)
  exact intervalIntegral.integral_pos zero_lt_one ((hu.continuous_right s).norm.pow 2).continuousOn
    (fun x _ => sq_nonneg _) ⟨t', Ico_subset_Icc_self ht', pow_pos (norm_pos_iff.2 h0) 2⟩

theorem sliceNorm_nonneg (u : CylinderField) (s : ℝ) : 0 ≤ sliceNorm u s :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _

/-- The derivative of the quotient of growth and norm. -/
theorem hasDerivAt_sliceRatio (hV : IsSwitched V S σ) (hu : IsPeriodicField u)
    (h : ∀ s > c, ∀ t, cylinderOperator V u s t = 0) {s : ℝ} (hs : c < s)
    (hf : sliceNorm u s ≠ 0) :
    HasDerivAt (fun s => sliceGrowth u s / sliceNorm u s)
      (((2 * ∫ t in (0 : ℝ)..1,
          ‖timeDerivative u s t - (sliceGrowth u s / sliceNorm u s) • u s t‖ ^ 2) -
        ∫ t in (0 : ℝ)..1, ⟪potentialRate V s t (u s t), u s t⟫) / sliceNorm u s) s := by
  refine ((hasDerivAt_sliceGrowth hV hu h hs).fun_div (hasDerivAt_sliceNorm hu s) hf).congr_deriv ?_
  set R := sliceGrowth u s / sliceNorm u s with hR
  have hw := hu.timeDerivative.continuous_right s
  have hu' := hu.continuous_right s
  have e : ∀ t, ‖timeDerivative u s t - R • u s t‖ ^ 2 = ‖timeDerivative u s t‖ ^ 2 -
      2 * R * ⟪timeDerivative u s t, u s t⟫ + R ^ 2 * ‖u s t‖ ^ 2 := fun t => by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have i1 : IntervalIntegrable (fun t => ‖timeDerivative u s t‖ ^ 2) volume 0 1 :=
    (hw.norm.pow 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => 2 * R * ⟪timeDerivative u s t, u s t⟫) volume 0 1 :=
    ((hw.inner hu').const_mul _).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun t => R ^ 2 * ‖u s t‖ ^ 2) volume 0 1 :=
    ((hu'.norm.pow 2).const_mul _).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr fun t _ => e t, intervalIntegral.integral_add (i1.sub i2) i3,
    intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  show _ = (2 * ((∫ t in (0 : ℝ)..1, ‖timeDerivative u s t‖ ^ 2) - 2 * R * sliceGrowth u s +
    R ^ 2 * sliceNorm u s) - _) / sliceNorm u s
  rw [hR]
  field_simp
  ring

/-- Where the slices do not vanish the quotient decreases no faster than the potential moves. -/
theorem sliceRatio_le (hV : IsSwitched V S σ) (hu : IsPeriodicField u)
    (h : ∀ s > c, ∀ t, cylinderOperator V u s t = 0) {a b L : ℝ} (hca : c < a) (hab : a ≤ b)
    (hL : ∀ s ∈ Icc a b, ∀ t, ‖potentialRate V s t‖ ≤ L)
    (hf : ∀ s ∈ Icc a b, sliceNorm u s ≠ 0) :
    sliceGrowth u a / sliceNorm u a ≤ sliceGrowth u b / sliceNorm u b + L * (b - a) := by
  have hd : ∀ s ∈ Icc a b, HasDerivAt (fun s => sliceGrowth u s / sliceNorm u s + L * s) _ s :=
    fun s hs => (hasDerivAt_sliceRatio hV hu h (hca.trans_le hs.1) (hf s hs)).add
      ((hasDerivAt_id s).const_mul L)
  have hm : MonotoneOn (fun s => sliceGrowth u s / sliceNorm u s + L * s) (Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs => by
    have hs' := interior_subset hs
    rw [(hd s hs').deriv]
    have hpos : 0 < sliceNorm u s := lt_of_le_of_ne (sliceNorm_nonneg u s) (hf s hs').symm
    have hle : ∫ t in (0 : ℝ)..1, ⟪potentialRate V s t (u s t), u s t⟫ ≤ L * sliceNorm u s := by
      rw [sliceNorm, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one ?_
        (((hu.continuous_right s).norm.pow 2).const_mul L |>.intervalIntegrable _ _) fun t _ => ?_
      · exact ((((continuous_potentialRate hV).comp (Continuous.prodMk_right s)).clm_apply
          (hu.continuous_right s)).inner (hu.continuous_right s)).intervalIntegrable _ _
      · refine (real_inner_le_norm _ _).trans ?_
        rw [sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hL s hs' t) (norm_nonneg _))) (norm_nonneg _)
    have h0 : 0 ≤ 2 * ∫ t in (0 : ℝ)..1,
        ‖timeDerivative u s t - (sliceGrowth u s / sliceNorm u s) • u s t‖ ^ 2 :=
      mul_nonneg zero_le_two (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _)
    rw [mul_one, div_add' _ _ _ (hf s hs')]
    exact div_nonneg (by linarith) hpos.le
  have := hm (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  simp only at this
  linarith

/-- A solution of a switched equation with one zero slice is zero on the whole region. -/
theorem eq_zero_of_slice (hV : IsSwitched V S σ) (hu : IsPeriodicField u) {s₀ : ℝ} (hc : c < s₀)
    (h : ∀ s > c, ∀ t, cylinderOperator V u s t = 0) (h₀ : ∀ t, u s₀ t = 0) :
    ∀ s > c, ∀ t, u s t = 0 := by
  intro s₁ hs₁
  refine eq_zero_of_sliceNorm hu ?_
  by_contra hne
  have hF0 : sliceNorm u s₀ = 0 := by simp [sliceNorm, h₀]
  have hcont : Continuous (sliceNorm u) :=
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_sliceNorm hu s).continuousAt
  have hclosed : IsClosed {x | sliceNorm u x = 0} := isClosed_eq hcont continuous_const
  have hd : ∀ K x, HasDerivAt (fun x => sliceNorm u x * Real.exp (-(2 * K) * x))
      (2 * (sliceGrowth u x - K * sliceNorm u x) * Real.exp (-(2 * K) * x)) x := fun K x =>
    ((hasDerivAt_sliceNorm hu x).fun_mul ((hasDerivAt_id x).const_mul (-(2 * K))).exp).congr_deriv
      (by simp only [id, mul_one]; ring)
  have hpos : 0 < sliceNorm u s₁ := lt_of_le_of_ne (sliceNorm_nonneg u s₁) (Ne.symm hne)
  rcases lt_trichotomy s₀ s₁ with hlt | rfl | hgt
  · obtain ⟨a, ha⟩ := (isCompact_Icc.inter_right hclosed).exists_isGreatest
      (s := Icc s₀ s₁ ∩ {x | sliceNorm u x = 0}) ⟨s₀, left_mem_Icc.2 hlt.le, hF0⟩
    have ha0 : sliceNorm u a = 0 := ha.1.2
    have hnz : ∀ x, a < x → x ≤ s₁ → sliceNorm u x ≠ 0 := fun x hx hx' h0 =>
      hx.not_ge (ha.2 ⟨⟨ha.1.1.1.trans hx.le, hx'⟩, h0⟩)
    obtain ⟨L, hL0, hL⟩ := exists_potentialRate_le hV a s₁
    set K := sliceGrowth u s₁ / sliceNorm u s₁ + L * (s₁ - a)
    have hanti : AntitoneOn (fun x => sliceNorm u x * Real.exp (-(2 * K) * x)) (Icc a s₁) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc a s₁)
        (fun x _ => (hd K x).continuousAt.continuousWithinAt)
        (fun x _ => (hd K x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hd K x).deriv]
      refine mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two ?_)
        (Real.exp_pos _).le
      have hR := sliceRatio_le hV hu h ((hc.trans_le ha.1.1.1).trans hx.1) hx.2.le (L := L)
        (fun y hy => hL y ⟨hx.1.le.trans hy.1, hy.2⟩) fun y hy => hnz y (hx.1.trans_le hy.1) hy.2
      have hxpos : 0 < sliceNorm u x :=
        lt_of_le_of_ne (sliceNorm_nonneg u x) (hnz x hx.1 hx.2.le).symm
      have hle : sliceGrowth u x / sliceNorm u x ≤ K :=
        hR.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith [hx.1]) hL0))
      rw [div_le_iff₀ hxpos] at hle
      linarith
    have := hanti (left_mem_Icc.2 ha.1.1.2) (right_mem_Icc.2 ha.1.1.2) ha.1.1.2
    simp only [ha0, zero_mul] at this
    exact absurd this (not_le.2 (mul_pos hpos (Real.exp_pos _)))
  · exact hne hF0
  · obtain ⟨a, ha⟩ := (isCompact_Icc.inter_right hclosed).exists_isLeast
      (s := Icc s₁ s₀ ∩ {x | sliceNorm u x = 0}) ⟨s₀, right_mem_Icc.2 hgt.le, hF0⟩
    have ha0 : sliceNorm u a = 0 := ha.1.2
    have hnz : ∀ x, x < a → s₁ ≤ x → sliceNorm u x ≠ 0 := fun x hx hx' h0 =>
      hx.not_ge (ha.2 ⟨⟨hx', hx.le.trans ha.1.1.2⟩, h0⟩)
    obtain ⟨L, hL0, hL⟩ := exists_potentialRate_le hV s₁ a
    set K := sliceGrowth u s₁ / sliceNorm u s₁ - L * (a - s₁)
    have hmono : MonotoneOn (fun x => sliceNorm u x * Real.exp (-(2 * K) * x)) (Icc s₁ a) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc s₁ a)
        (fun x _ => (hd K x).continuousAt.continuousWithinAt)
        (fun x _ => (hd K x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hd K x).deriv]
      refine mul_nonneg (mul_nonneg zero_le_two ?_) (Real.exp_pos _).le
      have hR := sliceRatio_le hV hu h hs₁ hx.1.le (L := L)
        (fun y hy => hL y ⟨hy.1, hy.2.trans hx.2.le⟩) fun y hy => hnz y (hy.2.trans_lt hx.2) hy.1
      have hxpos : 0 < sliceNorm u x :=
        lt_of_le_of_ne (sliceNorm_nonneg u x) (hnz x hx.2 hx.1.le).symm
      have hle : K ≤ sliceGrowth u x / sliceNorm u x := by
        have := mul_le_mul_of_nonneg_left (show x - s₁ ≤ a - s₁ by linarith [hx.2]) hL0
        linarith
      rw [le_div_iff₀ hxpos] at hle
      linarith
    have := hmono (left_mem_Icc.2 ha.1.1.1) (right_mem_Icc.2 ha.1.1.1) ha.1.1.1
    simp only [ha0, zero_mul] at this
    exact absurd this (not_le.2 (mul_pos hpos (Real.exp_pos _)))

/-- Far to the right some slice of an admitted solution rotates no faster than the equation of
`S`, up to an error of small integral. -/
theorem exists_rotating_slice (hV : IsSwitched V S σ) (hu : u ∈ cylinderFields)
    (h : ∀ s > -1, ∀ t, cylinderOperator V u s t = 0) (hne : ∃ t, u 0 t ≠ 0) {κ : ℝ}
    (hκ : 0 < κ) (L : ℝ) :
    ∃ s ≥ L, (∀ t, u s t ≠ 0) ∧ ∃ δ : ℝ → ℝ, Continuous δ ∧ (∀ t, 0 ≤ δ t) ∧
      (∫ t in (0 : ℝ)..1, δ t) ≤ κ ∧
      ∀ t, (circleDerivative u s t / u s t).im ≤ ⟪S t (u s t), u s t⟫ / ‖u s t‖ ^ 2 + δ t := by
  have hp := isPeriodicField_of_mem hu
  have hfne : ∀ s > -1, sliceNorm u s ≠ 0 := fun s hs h0 => by
    obtain ⟨t, ht⟩ := hne
    exact ht (eq_zero_of_slice hV hp hs h (eq_zero_of_sliceNorm hp h0) 0 (by norm_num) t)
  have hfpos : ∀ s ≥ 0, 0 < sliceNorm u s := fun s hs =>
    lt_of_le_of_ne (sliceNorm_nonneg u s) (hfne s (by linarith)).symm
  have hrate : ∀ s > 0, ∀ t, potentialRate V s t = 0 := fun s hs t =>
    (hasDerivAt_potential hV s t).unique ((hasDerivAt_const s (S t)).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hs] with x hx using hV.pos x hx.le t))
  set R : ℝ → ℝ := fun s => sliceGrowth u s / sliceNorm u s with hRdef
  have hR' : ∀ s > 0, HasDerivAt R ((2 * ∫ t in (0 : ℝ)..1,
      ‖timeDerivative u s t - R s • u s t‖ ^ 2) / sliceNorm u s) s := fun s hs => by
    simpa [hrate s hs, R] using hasDerivAt_sliceRatio hV hp h (by linarith : (-1 : ℝ) < s)
      (hfne s (by linarith))
  have hmono : MonotoneOn R (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s hs => (hasDerivAt_sliceRatio hV hp h (lt_of_lt_of_le neg_one_lt_zero hs)
        (hfne s (lt_of_lt_of_le neg_one_lt_zero hs))).continuousAt.continuousWithinAt)
      (fun s hs => (hR' s (by simpa using hs)).differentiableAt.differentiableWithinAt)
      fun s hs => ?_
    rw [interior_Ici] at hs
    rw [(hR' s hs).deriv]
    exact div_nonneg (mul_nonneg zero_le_two
      (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _)) (hfpos s hs.le).le
  have hnonpos : ∀ s ≥ 0, R s ≤ 0 := by
    intro s₁ hs₁
    by_contra! hpos
    have hinc : MonotoneOn (sliceNorm u) (Ici s₁) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici s₁)
        (fun s _ => (hasDerivAt_sliceNorm hp s).continuousAt.continuousWithinAt)
        (fun s _ => (hasDerivAt_sliceNorm hp s).differentiableAt.differentiableWithinAt)
        fun s hs => ?_
      rw [interior_Ici] at hs
      rw [(hasDerivAt_sliceNorm hp s).deriv]
      have h1 : 0 < R s := hpos.trans_le (hmono hs₁ (hs₁.trans hs.le) hs.le)
      rw [hRdef] at h1
      nlinarith [(div_pos_iff_of_pos_right (hfpos s (hs₁.trans hs.le))).1 h1]
    obtain ⟨-, -, ⟨δ, hδ, C, hC⟩, -⟩ := id hu
    have hbd : ∀ s ≥ max s₁ 0, sliceNorm u s₁ ≤ C ^ 2 * Real.exp (-(2 * δ) * s) := fun s hs => by
      refine (hinc self_mem_Ici ((le_max_left _ _).trans hs) ((le_max_left _ _).trans hs)).trans ?_
      refine (intervalIntegral.integral_mono_on (g := fun _ => C ^ 2 * Real.exp (-(2 * δ) * s))
        zero_le_one (((hp.continuous_right s).norm.pow 2).intervalIntegrable _ _)
        intervalIntegrable_const fun t _ => ?_).trans_eq (by simp)
      rw [show -(2 * δ) * s = -δ * s + -δ * s by ring, Real.exp_add,
        show C ^ 2 * (Real.exp (-δ * s) * Real.exp (-δ * s)) = (C * Real.exp (-δ * s)) ^ 2 by ring]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC s ((le_max_right _ _).trans hs) t) 2
    have hlim : Tendsto (fun s => C ^ 2 * Real.exp (-(2 * δ) * s)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (by linarith : 0 < 2 * δ))).const_mul (C ^ 2)
    exact absurd (ge_of_tendsto hlim ((eventually_ge_atTop _).mono hbd)) (not_le.2 (hfpos s₁ hs₁))
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (hV.smooth.continuous.comp (Continuous.prodMk_right (0 : ℝ))).continuousOn
  have hS : ∀ t, ‖S t‖ ≤ K := fun t => by
    obtain ⟨t', ht', e⟩ := (hV.periodic 0).exists_mem_Ico₀ one_pos t
    rw [← hV.pos 0 le_rfl, e]
    exact hK t' (Ico_subset_Icc_self ht')
  set M := 2 * K + 1 with hMdef
  have hM : 0 ≤ M := by linarith [(norm_nonneg _).trans (hS 0)]
  set c₀ := Real.exp (-M) / 2 with hc₀def
  have hc₀ : 0 < c₀ := by positivity
  set ε := min (Real.exp (-M)) (κ ^ 2 * c₀) with hεdef
  have hε : 0 < ε := lt_min (Real.exp_pos _) (by positivity)
  -- a point where the quotient hardly moves
  obtain ⟨s, hsL, hs0, hsmall⟩ : ∃ s ≥ L, 0 < s ∧ (2 * ∫ t in (0 : ℝ)..1,
      ‖timeDerivative u s t - R s • u s t‖ ^ 2) / sliceNorm u s < ε := by
    obtain ⟨B, hB⟩ : ∃ B, Tendsto (fun n : ℕ => R (max L 0 + n)) atTop (𝓝 B) := by
      refine ⟨_, tendsto_atTop_ciSup (fun a b hab => hmono ?_ ?_ ?_) ⟨0, ?_⟩⟩
      · exact mem_Ici.2 (by positivity)
      · exact mem_Ici.2 (by positivity)
      · exact add_le_add le_rfl (Nat.cast_le.2 hab)
      · rintro _ ⟨n, rfl⟩; exact hnonpos _ (by positivity)
    have hdiff : Tendsto (fun n : ℕ => R (max L 0 + (n + 1 : ℕ)) - R (max L 0 + n)) atTop (𝓝 0) := by
      simpa using ((tendsto_add_atTop_iff_nat 1).2 hB).sub hB
    obtain ⟨n, hn⟩ := (hdiff.eventually (gt_mem_nhds hε)).exists
    set x := max L 0 + n
    have hx : 0 ≤ x := by positivity
    have hx1 : max L 0 + ((n + 1 : ℕ) : ℝ) = x + 1 := by simp only [x]; push_cast; ring
    rw [hx1] at hn
    obtain ⟨y, hy, hy'⟩ := exists_hasDerivAt_eq_slope R _ (lt_add_one x)
      (fun y hy => (hasDerivAt_sliceRatio hV hp h (by linarith [hy.1] : (-1 : ℝ) < y)
        (hfne y (by linarith [hy.1]))).continuousAt.continuousWithinAt)
      fun y hy => hR' y (hx.trans_lt hy.1)
    refine ⟨y, ?_, hx.trans_lt hy.1, ?_⟩
    · exact (((le_max_left L 0).trans (le_add_of_nonneg_right n.cast_nonneg)).trans hy.1.le)
    · rw [hy', add_sub_cancel_left, div_one]; exact hn
  set ρ : ℝ → ℝ := fun t => ‖u s t‖ ^ 2 with hρ
  set e : ℝ → ℂ := fun t => timeDerivative u s t - R s • u s t with he
  have hf := hfpos s hs0.le
  have hec : Continuous e :=
    (hp.timeDerivative.continuous_right s).sub ((hp.continuous_right s).const_smul (R s))
  set E := ∫ t in (0 : ℝ)..1, ‖e t‖ ^ 2 with hE
  have hE' : E ≤ ε / 2 * sliceNorm u s := by
    rw [div_lt_iff₀ hf] at hsmall
    simp only [E, e]
    linarith
  have hode : ∀ t, circleDerivative u s t =
      Complex.I * (S t (u s t) + R s • u s t + e t) := fun t => by
    have := h s (by linarith) t
    simp only [cylinderOperator, hV.pos s hs0.le] at this
    simp only [e, timeDerivative, circleDerivative]
    linear_combination (-Complex.I) * this + (deriv (u s) t) * Complex.I_mul_I
  have hlow : ∀ t, c₀ * sliceNorm u s ≤ ρ t := by
    obtain ⟨t₀, ht₀, hmax⟩ : ∃ t₀ ∈ Icc (0 : ℝ) 1, sliceNorm u s ≤ ρ t₀ := by
      obtain ⟨t₀, ht₀, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
        ((hp.continuous_right s).norm.pow 2).continuousOn
      refine ⟨t₀, ht₀, (intervalIntegral.integral_mono_on zero_le_one
        (((hp.continuous_right s).norm.pow 2).intervalIntegrable _ _)
        (intervalIntegrable_const (c := ρ t₀)) fun t ht => hm ht).trans_eq (by simp)⟩
    intro t
    have hρp : Function.Periodic ρ 1 := (hp.periodic s).comp fun z => ‖z‖ ^ 2
    obtain ⟨t', ht', et⟩ := hρp.exists_mem_Ico one_pos t t₀
    rw [et]
    let F : ℝ → ℝ := fun x => Real.exp (M * (x - t₀)) * ρ x +
      ∫ y in t₀..x, Real.exp M * ‖e y‖ ^ 2
    have hFd : ∀ x, HasDerivAt F (Real.exp (M * (x - t₀)) * (M * ρ x) +
        Real.exp (M * (x - t₀)) * (2 * ⟪u s x, circleDerivative u s x⟫) +
          Real.exp M * ‖e x‖ ^ 2) x := fun x => by
      refine ((((hasDerivAt_id x).sub_const t₀).const_mul M).exp.fun_mul
        (hp.hasDerivAt_snd s x).differentiableAt.hasDerivAt.norm_sq |>.fun_add
        ((continuous_const.mul (hec.norm.pow 2)).integral_hasStrictDerivAt t₀ x).hasDerivAt
        ).congr_deriv ?_
      simp only [id, mul_one, circleDerivative, ρ, Pi.mul_apply, Pi.pow_apply]
      ring
    have hFm : MonotoneOn F (Icc t₀ (t₀ + 1)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x _ => (hFd x).continuousAt.continuousWithinAt)
        (fun x _ => (hFd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hFd x).deriv]
      have hie : -(K * ρ x) - (ρ x + ‖e x‖ ^ 2) / 2 ≤ ⟪u s x, circleDerivative u s x⟫ := by
        rw [hode, mul_add, mul_add, inner_add_right, inner_add_right,
          show Complex.I * (R s • u s x) = R s • (Complex.I * u s x) from mul_smul_comm _ _ _,
          real_inner_smul_right, show ⟪u s x, Complex.I * u s x⟫ = 0 by
            simp [Complex.inner, Complex.mul_re, Complex.mul_im]; ring, mul_zero, add_zero]
        have h1 := neg_le_of_abs_le (abs_real_inner_le_norm (u s x) (Complex.I * S x (u s x)))
        have h2 := neg_le_of_abs_le (abs_real_inner_le_norm (u s x) (Complex.I * e x))
        rw [norm_mul, Complex.norm_I, one_mul] at h1 h2
        have h3 : ‖u s x‖ * ‖S x (u s x)‖ ≤ K * ρ x := by
          simp only [hρ]
          rw [sq, mul_left_comm]
          exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hS x) (norm_nonneg _))) (norm_nonneg _)
        nlinarith [sq_nonneg (‖u s x‖ - ‖e x‖)]
      have hex : Real.exp (M * (x - t₀)) ≤ Real.exp M :=
        Real.exp_le_exp.2 (mul_le_of_le_one_right hM (by linarith [hx.2]))
      nlinarith [mul_le_mul_of_nonneg_left hie (Real.exp_pos (M * (x - t₀))).le,
        mul_le_mul_of_nonneg_right hex (sq_nonneg ‖e x‖), Real.exp_pos (M * (x - t₀)),
        mul_nonneg (Real.exp_pos (M * (x - t₀))).le (sq_nonneg ‖e x‖)]
    have hstep := hFm (left_mem_Icc.2 (by linarith)) (Ico_subset_Icc_self ht') ht'.1
    simp only [F, sub_self, mul_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same,
      add_zero] at hstep
    have hint : ∫ y in t₀..t', Real.exp M * ‖e y‖ ^ 2 ≤ Real.exp M * E := by
      have hper : Function.Periodic (fun y => Real.exp M * ‖e y‖ ^ 2) 1 := fun y => by
        simp only [e, hp.timeDerivative.periodic s y, hp.periodic s y]
      rw [hE, ← intervalIntegral.integral_const_mul, ← zero_add (1 : ℝ),
        ← hper.intervalIntegral_add_eq t₀ 0]
      exact intervalIntegral.integral_mono_interval le_rfl ht'.1 ht'.2.le
        (Eventually.of_forall fun y => by positivity)
        ((continuous_const.mul (hec.norm.pow 2)).intervalIntegrable _ _)
    have hexp : Real.exp (M * (t' - t₀)) * ρ t' ≤ Real.exp M * ρ t' :=
      mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.2 (mul_le_of_le_one_right hM (by linarith [ht'.2]))) (sq_nonneg _)
    have hmin : ε ≤ Real.exp (-M) := min_le_left _ _
    have hinv : Real.exp (-M) * Real.exp M = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have : Real.exp (-M) * sliceNorm u s ≤ ρ t' + E := by
      have := mul_le_mul_of_nonneg_left (hmax.trans (hstep.trans (add_le_add hexp hint)))
        (Real.exp_pos (-M)).le
      rw [← mul_add, ← mul_assoc, hinv, one_mul] at this
      linarith
    rw [hc₀def]
    nlinarith [mul_le_mul_of_nonneg_right hmin hf.le]
  have hne' : ∀ t, u s t ≠ 0 := fun t h0 => by
    have := hlow t
    simp [ρ, h0] at this
    nlinarith [mul_pos hc₀ hf]
  refine ⟨s, hsL, hne', fun t => ‖e t‖ / ‖u s t‖, hec.norm.div (hp.continuous_right s).norm
    fun t => norm_ne_zero_iff.2 (hne' t), fun t => by positivity, ?_, fun t => ?_⟩
  · refine (intervalIntegral.integral_mono_on zero_le_one
      ((hec.norm.div (hp.continuous_right s).norm fun t =>
        norm_ne_zero_iff.2 (hne' t)).intervalIntegrable _ _)
      ((continuous_const.add (continuous_const.mul (hec.norm.pow 2))).intervalIntegrable _ _)
      (g := fun t => κ / 2 + (2 * κ * (c₀ * sliceNorm u s))⁻¹ * ‖e t‖ ^ 2) fun t _ => ?_).trans ?_
    · have h1 : 0 < ‖u s t‖ := norm_pos_iff.2 (hne' t)
      have h2 : (‖e t‖ / ‖u s t‖) ^ 2 ≤ ‖e t‖ ^ 2 / (c₀ * sliceNorm u s) := by
        rw [div_pow]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hc₀ hf) (hlow t)
      rw [show (2 * κ * (c₀ * sliceNorm u s))⁻¹ * ‖e t‖ ^ 2 =
        ‖e t‖ ^ 2 / (c₀ * sliceNorm u s) / (2 * κ) by rw [div_div]; ring]
      simp only [Pi.div_apply]
      rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (‖e t‖ / ‖u s t‖ - κ)]
    · have j : IntervalIntegrable
          (fun t => (2 * κ * (c₀ * sliceNorm u s))⁻¹ * ‖e t‖ ^ 2) volume 0 1 :=
        ((hec.norm.pow 2).const_mul _).intervalIntegrable _ _
      rw [intervalIntegral.integral_add intervalIntegrable_const j,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      have h1 : (2 * κ * (c₀ * sliceNorm u s))⁻¹ * E ≤ κ / 2 := by
        rw [inv_mul_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right (min_le_right (Real.exp (-M)) (κ ^ 2 * c₀)) hf.le,
          mul_nonneg (mul_nonneg (sq_nonneg κ) hc₀.le) hf.le]
      simp only [sub_zero, one_smul]
      linarith
  · have hdiv : (S t (u s t) / u s t).re = ⟪S t (u s t), u s t⟫ / ‖u s t‖ ^ 2 := by
      rw [Complex.inner, Complex.div_re, ← Complex.normSq_eq_norm_sq, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [hode, mul_div_assoc, Complex.I_mul_im, add_div, add_div, Complex.add_re, Complex.add_re,
      hdiv, Complex.real_smul, mul_div_cancel_right₀ _ (hne' t), Complex.ofReal_re]
    have h3 : (e t / u s t).re ≤ ‖e t‖ / ‖u s t‖ :=
      (Complex.re_le_norm _).trans_eq (norm_div _ _)
    linarith [hnonpos s hs0.le]

end GaugeAnalysis

end
