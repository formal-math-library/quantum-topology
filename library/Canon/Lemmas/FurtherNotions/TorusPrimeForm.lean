/-
The prime forms of a spectral curve on the square torus.
-/
import Canon.Lemmas.FurtherTheory.TorusRoot.Path
import Canon.Lemmas.FurtherNotions.OddTheta
import Canon.Lemmas.FurtherNotions.TrefoilCurve.Kernel

/-!
# The prime forms of a spectral curve on the square torus

The paths lead from `i / 2 + a` to `i / 2 + b`, where `0 < a < b < 1 / 2`.

## Main results

* `FurtherNotions.TorusPrimeForm.primeFactor_eq`: the factor made of prime forms in terms of the odd
  theta function.
-/

noncomputable section

open Filter Set TopologicalRecursion FurtherTheory FurtherTheory.TorusRoot
open scoped Topology Manifold Real

namespace FurtherNotions.TorusPrimeForm

open TopologicalRecursion.SquareTorusCurve Manifold Manifold.SquareTorus EynardOrantin.Torus
open FurtherTheory.SquareTorus OddTheta Metric

attribute [local instance] riemannSurface

/-- The integral of a second derivative over the differences of the points of two intervals. -/
theorem integral_integral_sub {F F' F'' : ℝ → ℂ} {D : Set ℝ} (hF : ∀ x ∈ D, HasDerivAt F (F' x) x)
    (hF' : ∀ x ∈ D, HasDerivAt F' (F'' x) x) (hF'' : ContinuousOn F'' D) {a b c d : ℝ}
    (h : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc c d, x - y ∈ D) :
    ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, (b - a : ℂ) * (d - c) *
      F'' (a + s * (b - a) - (c + t * (d - c))) =
        F (b - c) + F (a - d) - F (b - d) - F (a - c) := by
  have h1 : ∀ {a b r : ℝ}, r ∈ uIcc (0 : ℝ) 1 → a + r * (b - a) ∈ uIcc a b := fun hr => by
    rw [uIcc_of_le zero_le_one] at hr
    rw [← segment_eq_uIcc, segment_eq_image']
    exact ⟨_, hr, rfl⟩
  have h2 : ∀ e s : ℝ, HasDerivAt (fun s : ℝ => a + s * (b - a) - e) (b - a) s := fun e s => by
    simpa using (((hasDerivAt_id s).mul_const (b - a)).const_add a).sub_const e
  have h3 : ∀ s t : ℝ, HasDerivAt (fun t : ℝ => a + s * (b - a) - (c + t * (d - c))) (-(d - c)) t :=
    fun s t => by simpa using (((hasDerivAt_id t).mul_const (d - c)).const_add c).const_sub _
  have e1 : ∀ s ∈ uIcc (0 : ℝ) 1, ∫ t in (0 : ℝ)..1, (b - a : ℂ) * (d - c) *
      F'' (a + s * (b - a) - (c + t * (d - c))) =
        (b - a : ℂ) * F' (a + s * (b - a) - c) - (b - a : ℂ) * F' (a + s * (b - a) - d) :=
    fun s hs => by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => -(b - a : ℂ) * F' (a + s * (b - a) - (c + t * (d - c)))) (fun t ht => ?_)
          (ContinuousOn.intervalIntegrable ?_)).trans ?_
      · refine (((hF' _ (h _ (h1 hs) _ (h1 ht))).scomp t (h3 s t)).const_mul _).congr_deriv ?_
        rw [Complex.real_smul]
        push_cast
        ring
      · exact (hF''.comp (by fun_prop) fun t ht => h _ (h1 hs) _ (h1 ht)).const_mul _
      · simp
        ring
  rw [intervalIntegral.integral_congr e1]
  have hF2 : ContinuousOn F' D := fun x hx => (hF' x hx).continuousAt.continuousWithinAt
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => F (a + s * (b - a) - c) - F (a + s * (b - a) - d)) (fun s hs => ?_)
      (ContinuousOn.intervalIntegrable (ContinuousOn.sub ?_ ?_))).trans ?_
  · refine (((hF _ (h _ (h1 hs) _ left_mem_uIcc)).scomp s (h2 c s)).sub
      ((hF _ (h _ (h1 hs) _ right_mem_uIcc)).scomp s (h2 d s))).congr_deriv ?_
    rw [Complex.real_smul, Complex.real_smul]
    push_cast
    rfl
  · exact (hF2.comp (by fun_prop) fun s hs => h _ (h1 hs) _ left_mem_uIcc).const_mul _
  · exact (hF2.comp (by fun_prop) fun s hs => h _ (h1 hs) _ right_mem_uIcc).const_mul _
  · simp
    ring

/-- The path from `i / 2 + a` to `i / 2 + b`. -/
def line (a b : ℝ) : ℝ → SquareTorus := loop (Complex.I / 2 + a) ((b - a : ℝ) : ℂ)

/-- The Bergman kernel along two of the paths. -/
theorem bergman_line (a b c d s t : ℝ) :
    curve.bergman (line a b s) (line c d t) * velocity (line c d) t * velocity (line a b) s =
      (b - a : ℂ) * (d - c) * (((1 / (a + s * (b - a) - (c + t * (d - c))) ^ 2 : ℝ) : ℂ) +
        regularPart ((a + s * (b - a) - (c + t * (d - c)) : ℝ) : ℂ)) := by
  have h1 := periods.weierstrassPExcept_add 0 ((a + s * (b - a) - (c + t * (d - c)) : ℝ) : ℂ)
  simp only [Submodule.coe_zero, sub_zero] at h1
  have h2 : Complex.I / 2 + a + s * ((b - a : ℝ) : ℂ) -
      (Complex.I / 2 + c + t * ((d - c : ℝ) : ℂ)) =
        ((a + s * (b - a) - (c + t * (d - c)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [line, line, velocity_loop, velocity_loop, loop, loop, bergman_proj, h2, ← h1,
    FurtherNotions.SquareTorus.constantC_eq, regularPart]
  push_cast
  ring

variable {a b c d : ℝ}

/-- The integral of the Bergman kernel over two paths that do not meet. -/
theorem exp_iteratedIntegral (ha : 0 < a) (hab : a < b) (hb : b < 1 / 2) (hc : 0 < c)
    (hcd : c < d) (hd : d < 1 / 2) (h : Disjoint (Icc a b) (Icc c d)) :
    Complex.exp (iteratedIntegral 2 ![line a b, line c d] fun p => curve.bergman (p 0) (p 1)) =
      normalised (b - d) * normalised (a - c) / (normalised (a - d) * normalised (b - c)) := by
  obtain ⟨J, J', -, hJ, hJ', -, hE⟩ := exists_normalised_eq
  have hmem : ∀ {x y : ℝ}, x ∈ Icc a b → y ∈ Icc c d → ((x - y : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 :=
    fun hx hy => by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hne : ∀ {x y : ℝ}, x ∈ Icc a b → y ∈ Icc c d → x - y ≠ 0 := fun hx hy h1 =>
    disjoint_left.1 h hx (sub_eq_zero.1 h1 ▸ hy)
  have h1 := integral_integral_sub (a := a) (b := b) (c := c) (d := d)
    (F := fun x => J x - (Real.log x : ℝ)) (F' := fun x => J' x - (x⁻¹ : ℝ))
    (F'' := fun x => ((1 / x ^ 2 : ℝ) : ℂ) + regularPart x)
    (D := {x | (x : ℂ) ∈ ball (0 : ℂ) 1 ∧ x ≠ 0})
    (fun x hx => (hJ x hx.1).comp_ofReal.sub (Real.hasDerivAt_log hx.2).ofReal_comp)
    (fun x hx => ((hJ' x hx.1).comp_ofReal.sub (hasDerivAt_inv hx.2).ofReal_comp).congr_deriv
      (by push_cast; ring))
    (ContinuousOn.add (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.div (continuousOn_pow 2) fun x hx => pow_ne_zero 2 hx.2))
        (differentiableOn_regularPart.continuousOn.comp (by fun_prop) fun x hx => hx.1))
    (fun x hx y hy => by
      rw [uIcc_of_le hab.le] at hx
      rw [uIcc_of_le hcd.le] at hy
      exact ⟨hmem hx hy, hne hx hy⟩)
  obtain ⟨σ, hσ, h2⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, |x - y| = σ * (x - y) := by
    rcases lt_or_ge b c with h2 | h2
    · refine ⟨-1, by norm_num, fun x hx y hy => ?_⟩
      rw [abs_of_neg (by linarith [hx.2, hy.1]), neg_one_mul]
    · refine ⟨1, one_ne_zero, fun x hx y hy => ?_⟩
      have h3 : d < a := by
        by_contra! h3
        exact disjoint_left.1 h (⟨le_max_left _ _, max_le hab.le h2⟩ : max a c ∈ Icc a b)
          ⟨le_max_right _ _, max_le h3 hcd.le⟩
      rw [abs_of_pos (by linarith [hx.1, hy.2]), one_mul]
  have h3 : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d,
      σ * normalised ((x - y : ℝ) : ℂ) = Complex.exp (-(J (x - y : ℝ) - (Real.log (x - y) : ℝ))) :=
    fun x hx y hy => by
      rw [hE _ (hmem hx hy), neg_sub, Complex.exp_sub, Complex.exp_neg, ← Complex.ofReal_exp,
        Real.exp_log_eq_abs (hne hx hy), h2 x hx y hy]
      push_cast
      field_simp
  have ha' := left_mem_Icc.2 hab.le
  have hb' := right_mem_Icc.2 hab.le
  have hc' := left_mem_Icc.2 hcd.le
  have hd' := right_mem_Icc.2 hcd.le
  have h4 : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, normalised ((x - y : ℝ) : ℂ) ≠ 0 := fun x hx y hy h4 => by
    have h5 := h3 x hx y hy
    rw [h4, mul_zero] at h5
    exact Complex.exp_ne_zero _ h5.symm
  have e1 := h3 b hb' d hd'
  have e2 := h3 a ha' c hc'
  have e3 := h3 a ha' d hd'
  have e4 := h3 b hb' c hc'
  have n3 := h4 a ha' d hd'
  have n4 := h4 b hb' c hc'
  rw [TrefoilCurve.iteratedIntegral_two]
  simp only [bergman_line]
  rw [h1]
  simp only [Complex.ofReal_sub] at e1 e2 e3 e4 n3 n4 ⊢
  rw [eq_div_iff (mul_ne_zero n3 n4)]
  refine mul_left_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hσ)) ?_
  have h5 : ∀ u v w : ℂ, (σ : ℂ) ^ 2 * (u * (v * w)) = u * ((σ * v) * (σ * w)) := fun u v w => by
    ring
  rw [h5, e3, e4, sq, mul_mul_mul_comm, e1, e2, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  ring

/-- The limit of the prime form at the ends of the path is not zero. -/
theorem tendsto_inversePrimeForm_line (ha : 0 < a) (hab : a < b) (hb : b < 1 / 2) :
    let C := (normalised (b - a) * (curve.du (line a b 0) *
      (curve.du (line a b 1) / curve.du (line a b 0)) ^ (1 / 2 : ℂ)))⁻¹
    C ≠ 0 ∧ Tendsto (fun ε => inversePrimeForm curve (line a b) ε (1 - ε)) (𝓝[>] 0) (𝓝 C) := by
  intro C
  obtain ⟨J, J', hJ0, hJ, hJ', hJn, hE⟩ := exists_normalised_eq
  have hb0 := ha.trans hab
  have hq := sub_pos.2 hab
  obtain ⟨k, hk, hpos⟩ := exists_sign hb0 hb
  obtain ⟨R, hR, hB⟩ := exists_bergman_loop hq (by linarith)
  have hk0 : (k : ℂ) ≠ 0 := by
    intro h
    rw [Complex.ofReal_eq_zero.1 h] at hk
    norm_num at hk
  set φ : ℝ → ℝ := fun t => k * potential b ((a + t * (b - a)) / b) with hφ
  have h1 : ∀ t : ℝ, HasDerivAt φ
      (k * (deriv (potential b) ((a + t * (b - a)) / b) * ((b - a) / b))) t := fun t => by
    have h2 : HasDerivAt (fun t : ℝ => (a + t * (b - a)) / b) ((b - a) / b) t := by
      simpa using (((hasDerivAt_id t).mul_const (b - a)).const_add a).div_const b
    exact ((analyticAt_potential b _).differentiableAt.hasDerivAt.comp t h2).const_mul k
  have h2 : ∀ t : ℝ, curve.du (line a b t) * (b - a) = k * (deriv φ t : ℝ) := fun t => by
    have h3 := formAlong_path b ((a + t * (b - a)) / b)
    have h4 := formAlong_du (Complex.I / 2 + a) ((b - a : ℝ) : ℂ) t
    have h5 : (b : ℂ) ≠ 0 := by exact_mod_cast hb0.ne'
    have h6 : (k : ℂ) ^ 2 = 1 := by exact_mod_cast hk
    rw [formAlong_loop] at h4
    rw [path, formAlong_du, show Complex.I / 2 + (((a + t * (b - a)) / b : ℝ) : ℂ) * b =
      Complex.I / 2 + a + t * ((b - a : ℝ) : ℂ) by push_cast; field_simp; ring] at h3
    rw [(h1 t).deriv]
    refine (congrArg _ (Complex.ofReal_sub b a).symm).trans (h4.trans ?_)
    push_cast at h3 ⊢
    rw [← h3]
    generalize logDeriv shiftedP (Complex.I / 2 + a + t * (b - a)) = w
    field_simp
    linear_combination -(w * (b - a)) * h6
  have h3 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv φ t := fun t ht => by
    have h4 := hpos ((a + t * (b - a)) / b) ⟨by have := mul_nonneg ht.1 hq.le; positivity, by
      rw [div_le_one hb0]
      nlinarith [ht.2]⟩
    rw [deriv_const_mul_field] at h4
    rw [(h1 t).deriv, ← mul_assoc]
    exact mul_pos h4 (div_pos hq hb0)
  have h4 := tendsto_inversePrimeForm_of_pos (S := curve) (γ := line a b) (φ := φ) one_pos
      (tendsto_id.mono_left nhdsWithin_le_nhds) tendsto_one_sub
      (eventually_Icc_subset.mono fun ε h => ⟨h.1, h.2.trans Ioo_subset_Icc_self⟩)
      (fun t _ => analyticAt_const.mul (AnalyticAt.comp (g := potential b)
        (f := fun t => (a + t * (b - a)) / b) (analyticAt_potential _ _) (by fun_prop)))
      h3 hk0 hR (fun t _ =>
        (formAlong_loop _ _ _ t).trans ((congrArg _ (Complex.ofReal_sub b a)).trans (h2 t))) (hB _)
  suffices h : _ = C from h ▸ ⟨div_ne_zero (Complex.exp_ne_zero _)
    (mul_ne_zero hk0 (by norm_num)), h4⟩
  have hball : ((b - a : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
    linarith
  have h5 : ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, R s t = 2 * J (b - a : ℝ) := by
    have h6 := integral_integral_sub (a := a) (b := b) (c := a) (d := b) (F := fun x => J x)
      (F' := fun x => J' x) (F'' := fun x => regularPart x) (D := {x | (x : ℂ) ∈ ball (0 : ℂ) 1})
      (fun x hx => (hJ x hx).comp_ofReal) (fun x hx => (hJ' x hx).comp_ofReal)
      (differentiableOn_regularPart.continuousOn.comp (by fun_prop) fun x hx => hx)
      (fun x hx y hy => by
        rw [uIcc_of_le hab.le] at hx hy
        rw [mem_ofPred_eq, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])
    rw [← neg_sub b a, Complex.ofReal_neg, hJn _ hball, sub_self, sub_self, Complex.ofReal_zero,
      hJ0, sub_zero, sub_zero, ← two_mul] at h6
    rw [← h6]
    refine intervalIntegral.integral_congr fun s hs => intervalIntegral.integral_congr_ae ?_
    filter_upwards [MeasureTheory.compl_mem_ae_iff.2 (MeasureTheory.measure_singleton s)]
      with t hts ht
    rw [uIcc_of_le zero_le_one] at hs
    rw [uIoc_of_le zero_le_one] at ht
    have h7 := hB (Complex.I / 2 + a) s hs t (Ioc_subset_Icc_self ht) (Ne.symm hts)
    have h8 := (bergman_line a b a b s t).symm.trans h7
    have h9 : (b - a) * (b - a) * (1 / (a + s * (b - a) - (a + t * (b - a))) ^ 2) =
        1 / (s - t) ^ 2 := by
      rw [show a + s * (b - a) - (a + t * (b - a)) = (b - a) * (s - t) by ring, mul_pow]
      field_simp
    have h10 := congrArg ((↑) : ℝ → ℂ) h9
    push_cast at h8 h10 ⊢
    linear_combination h10 - h8
  have hx := h3 0 ⟨le_rfl, zero_le_one⟩
  have hy := h3 1 ⟨zero_le_one, le_rfl⟩
  have hq0 : (b - a : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have h6 := (eq_div_iff hq0).2 (h2 0)
  have h7 := (eq_div_iff hq0).2 (h2 1)
  have h8 : curve.du (line a b 0) * (curve.du (line a b 1) / curve.du (line a b 0)) ^ (1 / 2 : ℂ) =
      k / (b - a) * Complex.exp ((Real.log (deriv φ 0 * deriv φ 1) : ℝ) / 2) := by
    rw [h6, h7, div_div_div_cancel_right₀ hq0, mul_div_mul_left _ _ hk0,
      ← Complex.ofReal_div, Complex.cpow_def_of_ne_zero (by exact_mod_cast (div_pos hy hx).ne'),
      ← Complex.ofReal_log (div_pos hy hx).le, Real.log_div hy.ne' hx.ne',
      Real.log_mul hx.ne' hy.ne', mul_div_right_comm, mul_assoc]
    have h9 : ((deriv φ 0 : ℝ) : ℂ) = Complex.exp (Real.log (deriv φ 0) : ℝ) := by
      rw [← Complex.ofReal_exp, Real.exp_log hx]
    refine congrArg _ ((congrArg (· * _) h9).trans ?_)
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  show _ = (normalised (b - a) * (curve.du (line a b 0) * _))⁻¹
  rw [h8, h5, ← Complex.ofReal_sub b a, hE _ hball, sub_div, Complex.exp_sub, Complex.exp_neg,
    mul_div_cancel_left₀ _ two_ne_zero, Complex.ofReal_sub]
  have h9 := Complex.exp_ne_zero (J (b - a))
  have h10 := Complex.exp_ne_zero ((Real.log (deriv φ 0 * deriv φ 1) : ℝ) / 2)
  rw [Complex.ofReal_one, Complex.ofReal_zero, sub_zero, mul_one]
  field_simp

/-- The factor made of prime forms. -/
theorem primeFactor_eq {N : ℕ} {a b : Fin N → ℝ} (hab : ∀ k, 0 < a k ∧ a k < b k ∧ b k < 1 / 2)
    (h : Pairwise fun k l => Disjoint (Icc (a k) (b k)) (Icc (a l) (b l))) :
    primeFactor curve (fun k => line (a k) (b k)) =
      (∏ k, ∏ l ∈ Finset.Ioi k, normalised (b k - b l) * normalised (a k - a l) /
        (normalised (a k - b l) * normalised (b k - a l))) /
          ∏ k, normalised (b k - a k) * (curve.du (line (a k) (b k) 0) *
            (curve.du (line (a k) (b k) 1) / curve.du (line (a k) (b k) 0)) ^ (1 / 2 : ℂ)) := by
  refine Eq.trans ?_ (div_eq_mul_inv _ _).symm
  rw [← Finset.prod_inv_distrib]
  refine congrArg₂ _ (Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun l hl => ?_)
    (Finset.prod_congr rfl fun k _ => ?_)
  · exact exp_iteratedIntegral (hab k).1 (hab k).2.1 (hab k).2.2 (hab l).1 (hab l).2.1 (hab l).2.2
      (h (Finset.mem_Ioi.1 hl).ne)
  · exact (tendsto_inversePrimeForm_line (hab k).1 (hab k).2.1 (hab k).2.2).2.limUnder_eq

end FurtherNotions.TorusPrimeForm

end
