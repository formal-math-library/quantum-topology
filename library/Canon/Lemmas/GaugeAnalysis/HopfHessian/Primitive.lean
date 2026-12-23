/-
Bounded primitives of closed bounded forms on the charts of the complement of the Hopf link with
its arc.
-/
import Canon.Lemmas.GaugeAnalysis.HopfHessian.Closed
import Canon.Lemmas.GaugeAnalysis.HopfHessian.Metric
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# Bounded primitives on the charts

In logarithmic coordinates `(log z, log w)` each of the three charts is a convex box, so a closed
form in a developing gauge has a primitive there.  It does not change in the radial direction,
the imaginary parts range over intervals of length `2π`, and in the remaining direction the
derivative decays like `exp(-|r| / 2)` as the point approaches one of the circles, so the primitive
is bounded.

## Main results

* `GaugeAnalysis.HopfHessian.exists_bounded_primitive`: bounded primitives on the charts.
-/

open scoped Quaternion ContDiff RealInnerProductSpace Topology Real ComplexConjugate
open Metric Filter SingularInstanton GaugeAnalysis.HopfFlat

noncomputable section

namespace GaugeAnalysis.HopfHessian

/-! ### Exponential coordinates -/

/-- The quaternion with a given pair of coordinates, as a linear map. -/
def ofPair : ℂ × ℂ →L[ℝ] ℍ[ℝ] :=
  (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).smulRight (1 : ℍ[ℝ]) +
    (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).smulRight (imUnit 0) +
    (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).smulRight (imUnit 1) +
    (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).smulRight (imUnit 2)

/-- The linear map has the values of `ofCoordPair`. -/
theorem ofPair_apply (p : ℂ × ℂ) : ofPair p = ofCoordPair p := by
  simp [ofPair, ofCoordPair]

/-- The exponential coordinates. -/
def expPair (q : ℂ × ℂ) : ℍ[ℝ] := ofPair (Complex.exp q.1, Complex.exp q.2)

/-- The coordinates of a point in exponential coordinates. -/
theorem coordPair_expPair (q : ℂ × ℂ) :
    coordPair (expPair q) = (Complex.exp q.1, Complex.exp q.2) := by
  rw [expPair, ofPair_apply, coordPair_ofCoordPair]

/-- The exponential coordinates are smooth. -/
theorem contDiff_expPair : ContDiff ℝ ∞ expPair :=
  ofPair.contDiff.comp ((((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp
    contDiff_fst).prodMk (((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp contDiff_snd))

/-- The differential of the exponential coordinates. -/
theorem fderiv_expPair (q u : ℂ × ℂ) :
    fderiv ℝ expPair q u = ofPair (Complex.exp q.1 * u.1, Complex.exp q.2 * u.2) := by
  have h := ofPair.hasFDerivAt.comp q
    (((Complex.hasStrictFDerivAt_exp_real q.1).hasFDerivAt.comp q hasFDerivAt_fst).prodMk
      ((Complex.hasStrictFDerivAt_exp_real q.2).hasFDerivAt.comp q hasFDerivAt_snd))
  rw [show expPair = ofPair ∘ fun p : ℂ × ℂ => (Complex.exp p.1, Complex.exp p.2) from rfl]
  exact (congrArg (fun L : ℂ × ℂ →L[ℝ] ℍ[ℝ] => L u) h.fderiv).trans (by simp)

/-- The numbers with an argument in the open interval of length `2π` around `m`. -/
def branchSet (m : ℝ) : Set ℂ :=
  {z | z * Complex.exp (-((m : ℂ) * Complex.I)) ∈ Complex.slitPlane}

/-- The branch of the logarithm with imaginary part near `m`. -/
def branchLog (m : ℝ) (z : ℂ) : ℂ :=
  Complex.log (z * Complex.exp (-((m : ℂ) * Complex.I))) + (m : ℂ) * Complex.I

/-- The branch at `0` is defined on the slit plane. -/
theorem branchSet_zero : branchSet 0 = Complex.slitPlane := by
  simp [branchSet]

/-- The branch at `π` is defined off the non-negative reals. -/
theorem branchSet_pi : branchSet π = negSlit := by
  simp [branchSet, negSlit, Complex.exp_neg, Complex.exp_pi_mul_I]

/-- The exponential carries the strip around `m` into the domain of the branch. -/
theorem exp_mem_branchSet {m : ℝ} {a : ℂ} (ha : a.im ∈ Set.Ioo (m - π) (m + π)) :
    Complex.exp a ∈ branchSet m := by
  show Complex.exp a * Complex.exp (-((m : ℂ) * Complex.I)) ∈ Complex.slitPlane
  rw [← Complex.exp_add]
  have him : (a + -((m : ℂ) * Complex.I)).im = a.im - m := by simp [sub_eq_add_neg]
  have hl := Complex.log_exp (x := a + -((m : ℂ) * Complex.I))
    (by linarith [ha.1]) (by linarith [ha.2])
  refine Complex.mem_slitPlane_iff_arg.2 ⟨?_, Complex.exp_ne_zero _⟩
  rw [← Complex.log_im, hl, him]
  exact (by linarith [ha.2] : a.im - m < π).ne

/-- The branch takes its values in the strip and inverts the exponential. -/
theorem branchLog_spec {m : ℝ} {z : ℂ} (hz : z ∈ branchSet m) :
    (branchLog m z).im ∈ Set.Ioo (m - π) (m + π) ∧ Complex.exp (branchLog m z) = z ∧
      DifferentiableAt ℝ (branchLog m) z := by
  obtain ⟨h1, h0⟩ := Complex.mem_slitPlane_iff_arg.1 hz
  refine ⟨?_, ?_, ?_⟩
  · have h2 := Complex.neg_pi_lt_arg (z * Complex.exp (-((m : ℂ) * Complex.I)))
    have h3 := lt_of_le_of_ne (Complex.arg_le_pi _) h1
    simp only [branchLog, Complex.add_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    constructor <;> linarith
  · rw [branchLog, Complex.exp_add, Complex.exp_log h0, mul_assoc, ← Complex.exp_add,
      neg_add_cancel, Complex.exp_zero, mul_one]
  · exact (((DifferentiableAt.comp (g := Complex.log)
      (f := fun w : ℂ => w * Complex.exp (-((m : ℂ) * Complex.I))) z
      (Complex.differentiableAt_log hz) ((differentiableAt_id (𝕜 := ℂ) (x := z)).mul_const _)
      ).add_const _).restrictScalars ℝ)

/-- The centres of the imaginary parts on the three charts. -/
def chartCentre : Fin 3 → ℝ × ℝ := ![(π, π), (0, π), (π, 0)]

/-- The box of a pair of centres. -/
def box (m : ℝ × ℝ) : Set (ℂ × ℂ) :=
  {q | q.1.im ∈ Set.Ioo (m.1 - π) (m.1 + π) ∧ q.2.im ∈ Set.Ioo (m.2 - π) (m.2 + π)}

/-- The charts are the domains of the branches. -/
theorem chartPair_eq (i : Fin 3) :
    chartPair i = branchSet (chartCentre i).1 ×ˢ branchSet (chartCentre i).2 := by
  fin_cases i <;> simp [chartPair, chartCentre, branchSet_zero, branchSet_pi]

/-- The exponential carries the box into the chart. -/
theorem expPair_mem_chart {i : Fin 3} {q : ℂ × ℂ} (hq : q ∈ box (chartCentre i)) :
    expPair q ∈ chart i := by
  show coordPair (expPair q) ∈ chartPair i
  rw [coordPair_expPair, chartPair_eq]
  exact ⟨exp_mem_branchSet hq.1, exp_mem_branchSet hq.2⟩

/-- The exponentials of the three boxes cover the cone over the complement of the link with its arc,
and nothing else. -/
theorem expPair_mem_cone_iff {q : ℂ × ℂ} :
    expPair q ∈ cone ↔ ∃ i, ∃ p ∈ box (chartCentre i), expPair p = expPair q := by
  rw [mem_cone_iff]
  refine exists_congr fun i => ⟨fun h => ?_, fun ⟨p, hp, e⟩ => e ▸ expPair_mem_chart hp⟩
  have h' : coordPair (expPair q) ∈ chartPair i := h
  rw [coordPair_expPair, chartPair_eq] at h'
  obtain ⟨h₁, e₁, -⟩ := branchLog_spec h'.1
  obtain ⟨h₂, e₂, -⟩ := branchLog_spec h'.2
  exact ⟨(_, _), ⟨h₁, h₂⟩, congrArg ofPair (Prod.ext e₁ e₂)⟩

/-- The point both of whose coordinates are `1` lies on the arc, so it is in no chart. -/
theorem expPair_zero_notMem_cone : expPair 0 ∉ cone := by
  simp [cone, coordPair_expPair, twoCone]

/-- The box is open. -/
theorem isOpen_box (m : ℝ × ℝ) : IsOpen (box m) :=
  (isOpen_Ioo.preimage (Complex.continuous_im.comp continuous_fst)).inter
    (isOpen_Ioo.preimage (Complex.continuous_im.comp continuous_snd))

/-- The box is convex. -/
theorem convex_box (m : ℝ × ℝ) : Convex ℝ (box m) :=
  ((convex_Ioo _ _).linear_preimage (Complex.imLm.comp (LinearMap.fst ℝ ℂ ℂ))).inter
    ((convex_Ioo _ _).linear_preimage (Complex.imLm.comp (LinearMap.snd ℝ ℂ ℂ)))

/-! ### The size of the form in exponential coordinates -/

/-- The square of the length is the sum of those of the coordinates. -/
theorem norm_sq_expPair (q : ℂ × ℂ) :
    ‖expPair q‖ ^ 2 = Real.exp q.1.re ^ 2 + Real.exp q.2.re ^ 2 := by
  have h := coordPair_expPair q
  rw [coordPair_apply, Prod.mk.injEq] at h
  rw [norm_sq_eq_coord, h.1, h.2, Complex.norm_exp, Complex.norm_exp]

/-- The ratio `|z| |w| / (|z|² + |w|²)`. -/
def expRatio (q : ℂ × ℂ) : ℝ := Real.exp q.1.re * Real.exp q.2.re / ‖expPair q‖ ^ 2

/-- The ratio is positive. -/
theorem expRatio_pos (q : ℂ × ℂ) : 0 < expRatio q := by
  rw [expRatio, norm_sq_expPair]
  positivity

/-- The ratio is at most one. -/
theorem expRatio_le_one (q : ℂ × ℂ) : expRatio q ≤ 1 := by
  rw [expRatio, norm_sq_expPair, div_le_one (by positivity)]
  nlinarith [sq_nonneg (Real.exp q.1.re - Real.exp q.2.re), Real.exp_pos q.1.re,
    Real.exp_pos q.2.re]

/-- The ratio decays exponentially in the difference of the real parts. -/
theorem expRatio_le_exp (q : ℂ × ℂ) : expRatio q ≤ Real.exp (-|q.1.re - q.2.re|) := by
  rw [expRatio, norm_sq_expPair, div_le_iff₀ (by positivity)]
  rcases le_total q.2.re q.1.re with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    have e : Real.exp (-(q.1.re - q.2.re)) * Real.exp q.1.re = Real.exp q.2.re := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Real.exp q.1.re * Real.exp q.2.re
        = Real.exp (-(q.1.re - q.2.re)) * Real.exp q.1.re ^ 2 := by rw [← e]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
          (Real.exp_nonneg _)
  · rw [abs_of_nonpos (sub_nonpos.2 h), neg_neg]
    have e : Real.exp (q.1.re - q.2.re) * Real.exp q.2.re = Real.exp q.1.re := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Real.exp q.1.re * Real.exp q.2.re
        = Real.exp (q.1.re - q.2.re) * Real.exp q.2.re ^ 2 := by rw [← e]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _))
          (Real.exp_nonneg _)

/-- An inner product in complex coordinates. -/
theorem inner_eq_coord (p q : ℍ[ℝ]) : ⟪p, q⟫ =
    (conj (coordOne p) * coordOne q).re + (conj (coordTwo p) * coordTwo q).re := by
  simp [inner_eq_components, coordOne_apply, coordTwo_apply]
  ring

/-- The coframe on an image of the differential of the exponential coordinates. -/
theorem abs_coframe_fderiv_expPair_le (q u : ℂ × ℂ) (a : Fin 3) :
    |coframe a (expPair q) (fderiv ℝ expPair q u)| ≤
      if a = 0 then |u.1.im| + |u.2.im| else (‖u.1‖ + ‖u.2‖) * expRatio q := by
  set y := expPair q
  have hy : coordPair y = _ := coordPair_expPair q
  rw [coordPair_apply, Prod.mk.injEq] at hy
  have hv : coordPair (fderiv ℝ expPair q u) =
      (Complex.exp q.1 * u.1, Complex.exp q.2 * u.2) := by
    rw [fderiv_expPair, ofPair_apply, coordPair_ofCoordPair]
  rw [coordPair_apply, Prod.mk.injEq] at hv
  have hn : 0 < ‖y‖ ^ 2 := by rw [norm_sq_expPair]; positivity
  have hsplit : |coframe a y (fderiv ℝ expPair q u)| =
      |⟪y * imUnit a, fderiv ℝ expPair q u⟫| / ‖y‖ ^ 2 := by
    rw [coframe, smul_apply, innerSL_apply_apply, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.2 hn), inv_mul_eq_div]
  rw [hsplit, div_le_iff₀ hn, inner_eq_coord]
  have hr : expRatio q * ‖y‖ ^ 2 = ‖coordOne y‖ * ‖coordTwo y‖ := by
    rw [expRatio, div_mul_cancel₀ _ hn.ne', hy.1, hy.2, Complex.norm_exp, Complex.norm_exp]
  have hb : ∀ (p₁ p₂ : ℂ) (μ : ℂ), |(conj p₁ * (p₂ * μ)).re| ≤ ‖p₁‖ * ‖p₂‖ * ‖μ‖ :=
    fun p₁ p₂ μ => (Complex.abs_re_le_norm _).trans_eq (by simp [mul_assoc])
  fin_cases a
  · simp only [Fin.zero_eta, if_true]
    rw [(coord_mul_imUnit_zero y).1, (coord_mul_imUnit_zero y).2, hv.1, hv.2, hy.1, hy.2]
    have e : ∀ (p μ : ℂ), (conj (Complex.I * p) * (p * μ)).re = Complex.normSq p * μ.im :=
      fun p μ => by
        simp [Complex.normSq_apply]
        ring
    rw [show (conj (-(Complex.I * Complex.exp q.2)) * (Complex.exp q.2 * u.2)).re =
      -(Complex.normSq (Complex.exp q.2) * u.2.im) by rw [map_neg, neg_mul, Complex.neg_re, e], e]
    have hs : ‖y‖ ^ 2 = Complex.normSq (Complex.exp q.1) + Complex.normSq (Complex.exp q.2) := by
      rw [norm_sq_eq_coord, hy.1, hy.2, Complex.sq_norm, Complex.sq_norm]
    have h1 := Complex.normSq_nonneg (Complex.exp q.1)
    have h2 := Complex.normSq_nonneg (Complex.exp q.2)
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2, hs]
    nlinarith [abs_nonneg u.1.im, abs_nonneg u.2.im]
  all_goals
    simp only [Fin.reduceFinMk, Fin.mk_one, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, if_false]
    rw [mul_assoc, hr]
    refine (abs_add_le _ _).trans ?_
    simp only [(coord_mul_imUnit_one y).1, (coord_mul_imUnit_one y).2,
      (coord_mul_imUnit_two y).1, (coord_mul_imUnit_two y).2, hv.1, hv.2, hy.1, hy.2]
    refine (add_le_add (hb _ _ _) (hb _ _ _)).trans (le_of_eq ?_)
    simp only [norm_neg, norm_mul, Complex.norm_I, one_mul]
    ring

/-- The length of a bounded form on an image of the differential of the exponential
coordinates. -/
theorem norm_radialForm_expPair_le {b : Form} {C : ℝ} (hC : 0 ≤ C) {q : ℂ × ℂ}
    (hq : ‖expPair q‖⁻¹ • expPair q ∈ greatHopf.complement)
    (hbd : ∀ a, ∀ x ∈ greatHopf.complement,
      ‖b a x‖ ≤ C * Real.sqrt (coneMetric hopfFn x a a)) (u : ℂ × ℂ) :
    ‖radialForm b (expPair q) (fderiv ℝ expPair q u)‖ ≤
      C * (|u.1.im| + |u.2.im| + 2 * (‖u.1‖ + ‖u.2‖) * Real.sqrt (expRatio q)) := by
  set y := expPair q
  set x := ‖y‖⁻¹ • y
  have hp := expRatio_pos q
  have hy : coordPair y = _ := coordPair_expPair q
  rw [coordPair_apply, Prod.mk.injEq] at hy
  have hk : hopfK x = 4 * expRatio q := by
    rw [hopfK, hopfFn, norm_mul, map_smul, map_smul, norm_smul, norm_smul, norm_inv, norm_norm,
      hy.1, hy.2, Complex.norm_exp, Complex.norm_exp, expRatio]
    ring
  have h0 : ‖b 0 x‖ ≤ C := by
    refine (hbd 0 x hq).trans (mul_le_of_le_one_right hC ?_)
    rw [Real.sqrt_le_one]
    simpa using hopfMetric_diag_le hq 0
  have h12 : ∀ a : Fin 3, a ≠ 0 → ‖b a x‖ * expRatio q ≤ C * Real.sqrt (expRatio q) := by
    intro a ha
    have h1 : Real.sqrt (coneMetric hopfFn x a a) * expRatio q ≤ Real.sqrt (expRatio q) := by
      have h2 := hopfMetric_diag_le hq a
      rw [if_neg ha, hk] at h2
      have h3 : coneMetric hopfFn x a a * expRatio q ≤ 1 := by
        rw [div_mul_eq_div_div, le_div_iff₀ hp] at h2
        linarith
      calc Real.sqrt (coneMetric hopfFn x a a) * expRatio q
          = Real.sqrt (coneMetric hopfFn x a a * expRatio q) * Real.sqrt (expRatio q) := by
            rw [Real.sqrt_mul' _ hp.le, mul_assoc, Real.mul_self_sqrt hp.le]
        _ ≤ Real.sqrt (expRatio q) :=
            mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 h3)
    calc ‖b a x‖ * expRatio q ≤ C * Real.sqrt (coneMetric hopfFn x a a) * expRatio q :=
          mul_le_mul_of_nonneg_right (hbd a x hq) hp.le
      _ ≤ C * Real.sqrt (expRatio q) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h1 hC
  rw [radialForm_apply, Fin.sum_univ_three]
  refine (norm_add₃_le ..).trans ?_
  simp only [norm_smul, Real.norm_eq_abs]
  have c0 := abs_coframe_fderiv_expPair_le q u 0
  have c1 := abs_coframe_fderiv_expPair_le q u 1
  have c2 := abs_coframe_fderiv_expPair_le q u 2
  rw [if_pos rfl] at c0
  rw [if_neg (by decide)] at c1 c2
  have hu : 0 ≤ ‖u.1‖ + ‖u.2‖ := by positivity
  have e0 := mul_le_mul c0 h0 (norm_nonneg _) (by positivity)
  have e1 := (mul_le_mul_of_nonneg_right c1 (norm_nonneg (b 1 x))).trans_eq
    (mul_right_comm (‖u.1‖ + ‖u.2‖) (expRatio q) ‖b 1 x‖)
  have e2 := (mul_le_mul_of_nonneg_right c2 (norm_nonneg (b 2 x))).trans_eq
    (mul_right_comm (‖u.1‖ + ‖u.2‖) (expRatio q) ‖b 2 x‖)
  have f1 := mul_le_mul_of_nonneg_left (h12 1 (by decide)) hu
  have f2 := mul_le_mul_of_nonneg_left (h12 2 (by decide)) hu
  linarith

/-- A function with derivative of length at most `M exp(-|r| / 2)` has bounded variation. -/
theorem norm_sub_le_of_exp_decay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g g' : ℝ → E} {M : ℝ} (hg : ∀ r, HasDerivAt g (g' r) r)
    (hb : ∀ r, ‖g' r‖ ≤ M * Real.exp (-|r| / 2)) (r : ℝ) : ‖g r - g 0‖ ≤ 2 * M := by
  have key : ∀ {h h' : ℝ → E}, (∀ t, HasDerivAt h (h' t) t) →
      (∀ t, 0 ≤ t → ‖h' t‖ ≤ M * Real.exp (-t / 2)) → ∀ t, 0 ≤ t → ‖h t - h 0‖ ≤ 2 * M := by
    intro h h' hh hbh t ht
    have hB : ∀ s : ℝ, HasDerivAt (fun s => 2 * M - 2 * M * Real.exp (-s / 2))
        (M * Real.exp (-s / 2)) s := fun s => by
      refine ((((hasDerivAt_id' s).neg.div_const 2).exp.const_mul (2 * M)).const_sub
        (2 * M)).congr_deriv ?_
      simp
      ring
    have hle := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun s => h s - h 0)
      (f' := h') (a := 0) (b := t)
      (fun s _ => ((hh s).continuousAt.sub continuousAt_const).continuousWithinAt)
      (fun s _ => ((hh s).sub_const (h 0)).hasDerivWithinAt) (by simp) hB
      (fun s hs => hbh s hs.1) ⟨ht, le_rfl⟩
    refine hle.trans (sub_le_self _ ?_)
    have hM : 0 ≤ M := by
      have h0 := (norm_nonneg _).trans (hbh 0 le_rfl)
      simpa using h0
    positivity
  rcases le_total 0 r with h | h
  · exact key hg (fun t ht => by simpa [abs_of_nonneg ht] using hb t) r h
  · have hgn : ∀ t, HasDerivAt (fun s => g (-s)) (-g' (-t)) t := fun t =>
      ((hg (-t)).scomp t (hasDerivAt_neg t)).congr_deriv (by simp)
    simpa using key hgn (fun t ht => by
      simpa [norm_neg, abs_of_nonneg ht] using hb (-t)) (-r) (neg_nonneg.2 h)

/-! ### The primitives -/

/-- A closed form in a developing gauge has an imaginary primitive in exponential coordinates. -/
theorem exists_primitive_box {B b : Form} {W : ℍ[ℝ] → ℍ[ℝ]} (i : Fin 3)
    (hBre : ∀ a, ∀ x ∈ greatHopf.complement, (B a x).re = 0)
    (hb : ∀ a, SmoothOn (b a) greatHopf.complement)
    (hbre : ∀ a, ∀ x ∈ greatHopf.complement, (b a x).re = 0)
    (hclosed : ∀ a, ∀ x ∈ greatHopf.complement, covCurl B b a x = 0)
    (hW : IsDeveloping B (chart i) W) :
    ∃ F : ℂ × ℂ → ℍ[ℝ], (∀ q, (F q).re = 0) ∧ ∀ q ∈ box (chartCentre i),
      HasFDerivAt F ((pullForm b W (expPair q)).comp (fderiv ℝ expPair q)) q := by
  set m := chartCentre i
  set θ : ℂ × ℂ → (ℂ × ℂ →L[ℝ] ℍ[ℝ]) := fun q =>
    (pullForm b W (expPair q)).comp (fderiv ℝ expPair q)
  have hη := contDiffOn_pullForm hb hW (isOpen_chart i) (chart_subset i)
  have hd : ∀ q ∈ box m, HasFDerivAt (pullForm b W ∘ expPair)
      ((fderiv ℝ (pullForm b W) (expPair q)).comp (fderiv ℝ expPair q)) q := fun q hq =>
    (((hη.contDiffAt ((isOpen_chart i).mem_nhds (expPair_mem_chart hq))).differentiableAt
      (by simp)).hasFDerivAt).comp q ((contDiff_expPair.differentiable (by simp)) q).hasFDerivAt
  have hd2 : ∀ q, HasFDerivAt (fderiv ℝ expPair) (fderiv ℝ (fderiv ℝ expPair) q) q := fun q =>
    (((contDiff_expPair.fderiv_right (m := ∞) le_rfl).differentiable (by simp)) q).hasFDerivAt
  have hsym : ∀ q, IsSymmSndFDerivAt ℝ expPair q := fun q =>
    contDiff_expPair.contDiffAt.isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  obtain ⟨F₀, hF₀⟩ := (convex_box m).exists_forall_hasFDerivAt_of_fderiv_symmetric (isOpen_box m)
    (show DifferentiableOn ℝ θ (box m) from fun q hq =>
      ((hd q hq).clm_comp (hd2 q)).differentiableAt.differentiableWithinAt)
    (fun q hq u w => by
      rw [show fderiv ℝ θ q = _ from ((hd q hq).clm_comp (hd2 q)).fderiv]
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
        ContinuousLinearMap.flip_apply, Function.comp_apply]
      rw [hsym q u w, fderiv_pullForm_symm hb hBre hclosed hW (isOpen_chart i) (chart_subset i)
        (expPair_mem_chart hq)])
  obtain ⟨P, hP, hPre⟩ : ∃ P : ℍ[ℝ] →L[ℝ] ℍ[ℝ],
      (∀ v : ℍ[ℝ], v.re = 0 → P v = v) ∧ ∀ v : ℍ[ℝ], (P v).re = 0 :=
    ⟨ContinuousLinearMap.id ℝ ℍ[ℝ] - (innerSL ℝ (1 : ℍ[ℝ])).smulRight (1 : ℍ[ℝ]),
      fun v hv => by simp [inner_eq_components, hv], fun v => by simp [inner_eq_components]⟩
  refine ⟨fun q => P (F₀ q), fun q => hPre _, fun q hq => ?_⟩
  have h := P.hasFDerivAt.comp q (hF₀ q hq)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
  simp only [θ, ContinuousLinearMap.comp_apply]
  exact hP _ (re_pullForm hbre (chart_subset i _ (expPair_mem_chart hq)).2 _)

/-- A primitive in exponential coordinates of a bounded form is bounded. -/
theorem norm_primitive_box_le {B b : Form} {W : ℍ[ℝ] → ℍ[ℝ]} {F : ℂ × ℂ → ℍ[ℝ]} {C : ℝ} (i : Fin 3)
    (hC : 0 ≤ C)
    (hbd : ∀ a, ∀ x ∈ greatHopf.complement, ‖b a x‖ ≤ C * Real.sqrt (coneMetric hopfFn x a a))
    (hW : IsDeveloping B (chart i) W)
    (hF : ∀ q ∈ box (chartCentre i),
      HasFDerivAt F ((pullForm b W (expPair q)).comp (fderiv ℝ expPair q)) q)
    {q : ℂ × ℂ} (hq : q ∈ box (chartCentre i)) :
    ‖F q‖ ≤ ‖F (⟨0, (chartCentre i).1⟩, ⟨0, (chartCentre i).2⟩)‖ + 2 * (2 * C) + C * (6 * π) := by
  set m := chartCentre i
  set θ : ℂ × ℂ → (ℂ × ℂ →L[ℝ] ℍ[ℝ]) := fun q =>
    (pullForm b W (expPair q)).comp (fderiv ℝ expPair q)
  have hθ : ∀ q ∈ box m, ∀ u, ‖θ q u‖ ≤
      C * (|u.1.im| + |u.2.im| + 2 * (‖u.1‖ + ‖u.2‖) * Real.sqrt (expRatio q)) := fun q hq u => by
    show ‖pullForm b W (expPair q) (fderiv ℝ expPair q u)‖ ≤ _
    rw [norm_pullForm b (hW.norm_eq _ (expPair_mem_chart hq))]
    exact norm_radialForm_expPair_le hC (chart_subset i _ (expPair_mem_chart hq)).2 hbd u
  set α := q.1.re
  set β := q.2.re
  have hmem : ∀ r s : ℝ, ((⟨r, q.1.im⟩ : ℂ), (⟨s, q.2.im⟩ : ℂ)) ∈ box m := fun _ _ => hq
  -- the radial direction
  have hrad : F q = F (⟨α - β, q.1.im⟩, ⟨0, q.2.im⟩) := by
    set l : ℝ → ℂ × ℂ := fun t =>
      ((⟨α - β, q.1.im⟩ : ℂ), (⟨0, q.2.im⟩ : ℂ)) + t • ((1 : ℂ), (1 : ℂ))
    have hl : ∀ t, l t ∈ box m := fun t => by
      simpa [l, box] using hmem 0 0
    have hld : ∀ t, HasDerivAt l ((1 : ℂ), (1 : ℂ)) t := fun t => by
      exact (((hasDerivAt_id' t).smul_const ((1 : ℂ), (1 : ℂ))).const_add
        ((⟨α - β, q.1.im⟩ : ℂ), (⟨0, q.2.im⟩ : ℂ))).congr_deriv (one_smul ℝ _)
    have h0 : ∀ t, HasDerivAt (F ∘ l) 0 t := fun t => by
      refine ((hF _ (hl t)).comp_hasDerivAt t (hld t)).congr_deriv ?_
      show pullForm b W (expPair (l t)) (fderiv ℝ expPair (l t) ((1 : ℂ), (1 : ℂ))) = 0
      rw [fderiv_expPair, mul_one, mul_one, pullForm_apply]
      have hz : radialForm b (expPair (l t)) (expPair (l t)) = 0 := by
        have hy0 := (chart_subset i _ (expPair_mem_chart (hl t))).1
        have e : ∀ a, coframe a (expPair (l t)) (expPair (l t)) = 0 := fun a => by
          simpa [inner_eq_components, re_imUnit] using coframe_mul a hy0 1
        simp [radialForm_apply, e]
      rw [show ofPair (Complex.exp (l t).1, Complex.exp (l t).2) = expPair (l t) from rfl, hz,
        mul_zero, zero_mul]
    have hc := is_const_of_deriv_eq_zero (fun t => (h0 t).differentiableAt)
      (fun t => (h0 t).deriv) β 0
    simpa [l, α, β, Function.comp_def, Complex.ext_iff, Prod.ext_iff] using
      (show F q = F (l β) by
        congr 1
        simp [l, α, β, Complex.ext_iff, Prod.ext_iff]).trans hc
  -- the decaying direction
  set g : ℝ → ℍ[ℝ] := fun r => F ((⟨r, q.1.im⟩ : ℂ), (⟨0, q.2.im⟩ : ℂ))
  have hline : ∀ r : ℝ, HasDerivAt (fun s : ℝ => ((⟨s, q.1.im⟩ : ℂ), (⟨0, q.2.im⟩ : ℂ)))
      ((1 : ℂ), (0 : ℂ)) r := fun r => by
    have e : (fun s : ℝ => ((⟨s, q.1.im⟩ : ℂ), (⟨0, q.2.im⟩ : ℂ))) =
        fun s : ℝ => ((⟨0, q.1.im⟩ : ℂ), (⟨0, q.2.im⟩ : ℂ)) + s • ((1 : ℂ), (0 : ℂ)) := by
      funext s
      simp [Complex.ext_iff, Prod.ext_iff]
    rw [e]
    exact (((hasDerivAt_id' r).smul_const ((1 : ℂ), (0 : ℂ))).const_add
      ((⟨0, q.1.im⟩ : ℂ), (⟨0, q.2.im⟩ : ℂ))).congr_deriv (one_smul ℝ _)
  have hg : ‖g (α - β) - g 0‖ ≤ 2 * (2 * C) := by
    refine norm_sub_le_of_exp_decay
      (fun r => (hF _ (hmem r 0)).comp_hasDerivAt r (hline r)) (fun r => ?_) _
    refine (hθ _ (hmem r 0) _).trans ?_
    have hs : Real.sqrt (expRatio ((⟨r, q.1.im⟩ : ℂ), (⟨0, q.2.im⟩ : ℂ))) ≤
        Real.exp (-|r| / 2) := by
      rw [← Real.sqrt_sq (Real.exp_nonneg (-|r| / 2)), ← Real.exp_nat_mul]
      refine Real.sqrt_le_sqrt ((expRatio_le_exp _).trans_eq ?_)
      congr 1
      push_cast
      simp
      ring
    simp only [Complex.one_im, Complex.zero_im, abs_zero, add_zero, zero_add, norm_one,
      norm_zero, mul_one]
    calc C * (2 * Real.sqrt (expRatio _)) ≤ C * (2 * Real.exp (-|r| / 2)) := by gcongr
      _ = 2 * C * Real.exp (-|r| / 2) := by ring
  -- the imaginary directions
  have himag : ‖g 0 - F (⟨0, m.1⟩, ⟨0, m.2⟩)‖ ≤ C * (6 * π) := by
    set d : ℂ × ℂ := ((⟨0, q.1.im - m.1⟩ : ℂ), (⟨0, q.2.im - m.2⟩ : ℂ))
    set l : ℝ → ℂ × ℂ := fun t => ((⟨0, m.1⟩ : ℂ), (⟨0, m.2⟩ : ℂ)) + t • d
    have hc : ((⟨0, m.1⟩ : ℂ), (⟨0, m.2⟩ : ℂ)) ∈ box m := by
      simp [box, Real.pi_pos]
    have hl : ∀ t ∈ Set.Icc (0 : ℝ) 1, l t ∈ box m := fun t ht => by
      refine (convex_box m).add_smul_mem hc ?_ ht
      convert hmem 0 0 using 1
      simp [d, Complex.ext_iff, Prod.ext_iff]
    have hld : ∀ t, HasDerivAt l d t := fun t => by
      exact (((hasDerivAt_id' t).smul_const d).const_add
        ((⟨0, m.1⟩ : ℂ), (⟨0, m.2⟩ : ℂ))).congr_deriv (one_smul ℝ _)
    have hd1 : |q.1.im - m.1| ≤ π := abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
    have hd2 : |q.2.im - m.2| ≤ π := abs_le.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
    have hdb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖θ (l t) d‖ ≤ C * (6 * π) := fun t ht => by
      refine (hθ _ (hl t ht) _).trans (mul_le_mul_of_nonneg_left ?_ hC)
      have h1 : ‖d.1‖ ≤ π := by
        simpa [d, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_sq_eq_abs] using hd1
      have h2 : ‖d.2‖ ≤ π := by
        simpa [d, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_sq_eq_abs] using hd2
      have h3 := mul_le_of_le_one_right
        (by positivity : 0 ≤ 2 * (‖d.1‖ + ‖d.2‖))
        (Real.sqrt_le_one.2 (expRatio_le_one (l t)))
      simp only [d] at *
      linarith
    have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := F ∘ l) (f' := fun t => θ (l t) d)
      (fun t ht => ((hF _ (hl t ht)).comp_hasDerivAt t (hld t)).hasDerivWithinAt)
      (fun t ht => hdb t (Set.Ico_subset_Icc_self ht))
    have e0 : l 0 = ((⟨0, m.1⟩ : ℂ), (⟨0, m.2⟩ : ℂ)) := by simp [l]
    have e1 : l 1 = ((⟨0, q.1.im⟩ : ℂ), (⟨0, q.2.im⟩ : ℂ)) := by
      simp [l, d, Complex.ext_iff, Prod.ext_iff]
    simpa [g, e0, e1] using h
  rw [hrad]
  show ‖g (α - β)‖ ≤ _
  have t1 := norm_le_norm_add_norm_sub' (g (α - β)) (g 0)
  have t2 := norm_le_norm_add_norm_sub' (g 0) (F (⟨0, m.1⟩, ⟨0, m.2⟩))
  linarith

/-- **Bounded primitives** of a closed bounded form on the charts, in a developing gauge. -/
theorem exists_bounded_primitive {B b : Form} {W : ℍ[ℝ] → ℍ[ℝ]} {C : ℝ} (i : Fin 3)
    (hBre : ∀ a, ∀ x ∈ greatHopf.complement, (B a x).re = 0)
    (hb : ∀ a, SmoothOn (b a) greatHopf.complement)
    (hbre : ∀ a, ∀ x ∈ greatHopf.complement, (b a x).re = 0)
    (hclosed : ∀ a, ∀ x ∈ greatHopf.complement, covCurl B b a x = 0) (hC : 0 ≤ C)
    (hbd : ∀ a, ∀ x ∈ greatHopf.complement, ‖b a x‖ ≤ C * Real.sqrt (coneMetric hopfFn x a a))
    (hW : IsDeveloping B (chart i) W) :
    ∃ f : ℍ[ℝ] → ℍ[ℝ], (∀ y ∈ chart i, HasFDerivAt f (pullForm b W y) y) ∧
      (∀ y ∈ chart i, (f y).re = 0) ∧ ∃ M, ∀ y ∈ chart i, ‖f y‖ ≤ M := by
  obtain ⟨F, hFre, hF⟩ := exists_primitive_box i hBre hb hbre hclosed hW
  set m := chartCentre i
  set L : ℍ[ℝ] → ℂ × ℂ := fun y =>
    (branchLog m.1 (coordPair y).1, branchLog m.2 (coordPair y).2)
  have hmemL : ∀ y ∈ chart i, L y ∈ box m ∧ expPair (L y) = y ∧ DifferentiableAt ℝ L y := by
    intro y hy
    have h : coordPair y ∈ chartPair i := hy
    rw [chartPair_eq] at h
    obtain ⟨a1, a2, a3⟩ := branchLog_spec h.1
    obtain ⟨b1, b2, b3⟩ := branchLog_spec h.2
    refine ⟨⟨a1, b1⟩, ?_, ?_⟩
    · rw [expPair, ofPair_apply]
      simp only [L, m] at a2 b2 ⊢
      rw [a2, b2]
      exact ofCoordPair_coordPair y
    · exact (a3.comp y coordPair.differentiableAt.fst).prodMk
        (b3.comp y coordPair.differentiableAt.snd)
  refine ⟨F ∘ L, fun y hy => ?_, fun y _ => hFre _, _,
    fun y hy => norm_primitive_box_le i hC hbd hW hF (hmemL y hy).1⟩
  obtain ⟨hb1, hb2, hb3⟩ := hmemL y hy
  refine ((hF _ hb1).comp y hb3.hasFDerivAt).congr_fderiv ?_
  have hid : (fderiv ℝ expPair (L y)).comp (fderiv ℝ L y) = ContinuousLinearMap.id ℝ ℍ[ℝ] :=
    (((contDiff_expPair.differentiable (by simp)) (L y)).hasFDerivAt.comp y
      hb3.hasFDerivAt).unique ((hasFDerivAt_id y).congr_of_eventuallyEq
        (mem_of_superset ((isOpen_chart i).mem_nhds hy) fun z hz => (hmemL z hz).2.1))
  show ((pullForm b W (expPair (L y))).comp (fderiv ℝ expPair (L y))).comp (fderiv ℝ L y) = _
  rw [ContinuousLinearMap.comp_assoc, hid, ContinuousLinearMap.comp_id, hb2]

end GaugeAnalysis.HopfHessian
