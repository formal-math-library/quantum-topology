/-
The Gauss integral of a knot with itself.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Knot.GaussLinking

/-!
# A knot whose Gauss integral with itself is not small

The Gauss integral of a closed curve with itself is no multiple of `4π` in general, and it need not
be small.  For the knot `t ↦ (sin 2t, sin t, cos t / 100)`, whose shadow is a figure eight, it is
less than `-2π`, so that the integer nearest to its quotient by `4π` is not `0`.

* `Knot.GaussSelfIntegral.linkingIntegral_curve_lt`: the value for this knot.
* `Knot.GaussSelfIntegral.exists_round_linkingIntegral_ne_zero`: there is a knot whose Gauss
  integral with itself, divided by `4π`, has a nearest integer that is not `0`.
-/

open Real MeasureTheory Set
open scoped Manifold ContDiff

noncomputable section

namespace Knot.GaussSelfIntegral

open GaussLinking

/-- The closed curve `t ↦ (sin 2t, sin t, cos t / 100)`. -/
def curve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[sin (2 * t), sin t, cos t / 100]

/-- The velocity of the curve. -/
theorem hasDerivAt_curve (t : ℝ) :
    HasDerivAt curve (!₂[2 * cos (2 * t), cos t, -sin t / 100] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · simpa [curve, mul_comm] using ((hasDerivAt_id t).const_mul 2).sin
  · exact hasDerivAt_sin t
  · exact (hasDerivAt_cos t).div_const 100

/-- The part of `size` that depends on the sum of the two parameters alone. -/
def base (w : ℝ) : ℝ :=
  (1 + cos w) / 2 + (1 - cos w) / 20000

/-- The square of the distance of two points of the curve, divided by `4 sin² (v / 2)`, where `w` is
the sum and `v` the difference of their parameters. -/
def size (w v : ℝ) : ℝ :=
  4 * cos w ^ 2 * cos (v / 2) ^ 2 + base w

/-- The Gauss integrand of the curve with itself, in the sum and the difference of the two
parameters. -/
def kernel (w v : ℝ) : ℝ :=
  cos w * |sin (v / 2)| / (100 * √(size w v) ^ 3)

theorem base_pos (w : ℝ) : 0 < base w := by
  have h₁ := cos_le_one w
  have h₂ := neg_one_le_cos w
  unfold base
  linarith

theorem size_pos (w v : ℝ) : 0 < size w v :=
  add_pos_of_nonneg_of_pos (by positivity) (base_pos w)

theorem gaussIntegrand_curve (s t : ℝ) :
    gaussIntegrand (deriv (fun x => coords3 (curve x)) s) (deriv (fun x => coords3 (curve x)) t)
      (coords3 (curve s) - coords3 (curve t)) = kernel (s + t) (s - t) := by
  have hd (x : ℝ) : deriv (fun x => coords3 (curve x)) x =
      (2 * cos (2 * x), cos x, -sin x / 100) :=
    (coords3.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_curve x)).deriv
  obtain ⟨a, b, rfl, rfl⟩ : ∃ a b, s = a + b ∧ t = a - b :=
    ⟨(s + t) / 2, (s - t) / 2, by ring, by ring⟩
  have e₁ : (a + b) + (a - b) = 2 * a := by ring
  have e₂ : (a + b) - (a - b) = 2 * b := by ring
  have e₃ : 2 * (a + b) = 2 * a + 2 * b := by ring
  have e₄ : 2 * (a - b) = 2 * a - 2 * b := by ring
  have e₅ : 2 * b / 2 = b := by ring
  have ha := sin_sq_add_cos_sq a
  have hb := sin_sq_add_cos_sq b
  have hdet : det3 (2 * cos (2 * (a + b)), cos (a + b), -sin (a + b) / 100)
      (2 * cos (2 * (a - b)), cos (a - b), -sin (a - b) / 100)
      (coords3 (curve (a + b)) - coords3 (curve (a - b))) =
      8 / 100 * cos (2 * a) * sin b ^ 4 := by
    simp only [det3, coords3_apply, curve, Prod.fst_sub, Prod.snd_sub]
    simp only [e₃, e₄, cos_add, cos_sub, sin_add, sin_sub]
    rw [cos_two_mul' b, sin_two_mul b]
    simp
    linear_combination (8 / 100 * cos (2 * a) * sin b ^ 4) * ha
  have hdot : dot3 (coords3 (curve (a + b)) - coords3 (curve (a - b)))
      (coords3 (curve (a + b)) - coords3 (curve (a - b))) =
      (2 * |sin b|) ^ 2 * size (2 * a) (2 * b) := by
    have h₁ : (1 + cos (2 * a)) / 2 = cos a ^ 2 := by rw [cos_two_mul]; ring
    have h₂ : (1 - cos (2 * a)) / 20000 = sin a ^ 2 / 10000 := by rw [cos_two_mul']; linarith
    simp only [dot3, coords3_apply, curve, Prod.fst_sub, Prod.snd_sub, size, base, e₅, mul_pow,
      sq_abs, h₁, h₂]
    simp only [e₃, e₄, cos_add, cos_sub, sin_add, sin_sub]
    rw [sin_two_mul b]
    simp
    ring
  rw [hd, hd, gaussIntegrand, hdet, hdot, e₁, e₂, kernel, e₅, sqrt_mul (by positivity),
    sqrt_sq (by positivity)]
  have hQ := sqrt_pos.2 (size_pos (2 * a) (2 * b))
  rcases eq_or_ne (sin b) 0 with h | h
  · simp [h]
  · have h' : sin b ^ 4 = |sin b| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    have h'' := abs_pos.2 h
    rw [h']
    field_simp
    norm_num

theorem continuous_kernel {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => kernel (f x) (g x) := by
  have h : Continuous fun x => size (f x) (g x) := by
    unfold size base
    fun_prop
  refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
  have := sqrt_pos.2 (size_pos (f x) (g x))
  positivity

/-- The integrand has period `2π` in the sum of the two parameters. -/
theorem periodic_kernel (v : ℝ) : Function.Periodic (kernel · v) (2 * π) := fun w => by
  simp only [kernel, size, base, cos_add_two_pi]

/-- The integrand has period `2π` in the difference of the two parameters. -/
theorem kernel_add_two_pi (w v : ℝ) : kernel w (v + 2 * π) = kernel w v := by
  have h : (v + 2 * π) / 2 = v / 2 + π := by ring
  simp only [kernel, size, h, cos_add_pi, sin_add_pi, abs_neg, neg_sq]

/-- The integrals of a continuous function over the square, in either order. -/
theorem integral_swap_of_continuous {F : ℝ → ℝ → ℝ} (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2) :
    ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, F x y =
      ∫ y in (0 : ℝ)..2 * π, ∫ x in (0 : ℝ)..2 * π, F x y :=
  intervalIntegral_intervalIntegral_swap
    ((hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))

/-- The integral over the square, in the sum and the difference of the two parameters. -/
theorem integral_kernel : ∫ s in (0 : ℝ)..2 * π, ∫ t in (0 : ℝ)..2 * π, kernel (s + t) (s - t) =
    ∫ w in (0 : ℝ)..2 * π, ∫ v in (0 : ℝ)..2 * π, kernel w v := by
  have h₁ (s : ℝ) : ∫ t in (0 : ℝ)..2 * π, kernel (s + t) (s - t) =
      ∫ v in (0 : ℝ)..2 * π, kernel (2 * s - v) v := by
    have hF : Function.Periodic (fun t => kernel (s + t) (s - t)) (2 * π) := fun t => by
      have e := kernel_add_two_pi (s + t) (s - (t + 2 * π))
      rw [show s - (t + 2 * π) + 2 * π = s - t by ring] at e
      change kernel (s + (t + 2 * π)) (s - (t + 2 * π)) = kernel (s + t) (s - t)
      rw [e, ← add_assoc]
      exact periodic_kernel _ _
    have h := hF.intervalIntegral_add_eq 0 (s - 2 * π)
    rw [zero_add, sub_add_cancel] at h
    rw [h]
    have h' := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * π)
      (fun t => kernel (s + t) (s - t)) s
    rw [sub_zero] at h'
    rw [← h']
    refine intervalIntegral.integral_congr fun v _ => ?_
    congr 1 <;> ring
  have h₂ (v : ℝ) : ∫ s in (0 : ℝ)..2 * π, kernel (2 * s - v) v =
      ∫ w in (0 : ℝ)..2 * π, kernel w v := by
    have hc : Continuous (kernel · v) := continuous_kernel continuous_id continuous_const
    have h := (periodic_kernel v).intervalIntegral_add_zsmul_eq 2 (-v) fun _ _ =>
      hc.intervalIntegrable _ _
    rw [(periodic_kernel v).intervalIntegral_add_eq (-v) 0, zero_add] at h
    rw [intervalIntegral.integral_comp_mul_sub (kernel · v) two_ne_zero v]
    have e₁ : (2 : ℝ) * 0 - v = -v := by ring
    have e₂ : 2 * (2 * π) - v = -v + (2 : ℤ) • (2 * π) := by rw [zsmul_eq_mul]; push_cast; ring
    rw [e₁, e₂, h, zsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  have e₁ := integral_swap_of_continuous (F := fun s v => kernel (2 * s - v) v)
    (continuous_kernel (by fun_prop) continuous_snd)
  have e₂ := integral_swap_of_continuous (continuous_kernel continuous_fst continuous_snd)
  simp only [h₂] at e₁
  simp only [h₁]
  exact e₁.trans e₂.symm

/-- The integral over the difference of the two parameters. -/
theorem integral_kernel_right (w : ℝ) :
    ∫ v in (0 : ℝ)..2 * π, kernel w v = cos w / (25 * base w * √(size w 0)) := by
  have hB := base_pos w
  have hderiv (v : ℝ) : HasDerivAt (fun v => -cos w / (50 * base w) * (cos (v / 2) / √(size w v)))
      (cos w * sin (v / 2) / (100 * √(size w v) ^ 3)) v := by
    have hs := size_pos w v
    have hq := sqrt_pos.2 hs
    have hc : HasDerivAt (fun v : ℝ => cos (v / 2)) (-sin (v / 2) * (1 / 2)) v :=
      ((hasDerivAt_id v).div_const 2).cos
    have hS : HasDerivAt (size w)
        (4 * cos w ^ 2 * (2 * cos (v / 2) * (-sin (v / 2) * (1 / 2)))) v :=
      (((hc.pow 2).const_mul (4 * cos w ^ 2)).add_const (base w)).congr_deriv (by simp)
    refine ((hc.div (hS.sqrt hs.ne') hq.ne').const_mul (-cos w / (50 * base w))).congr_deriv ?_
    have h₂ : √(size w v) ^ 2 = 4 * cos w ^ 2 * cos (v / 2) ^ 2 + base w := sq_sqrt hs.le
    field_simp
    rw [h₂]
    ring
  have hcongr : ∫ v in (0 : ℝ)..2 * π, kernel w v =
      ∫ v in (0 : ℝ)..2 * π, cos w * sin (v / 2) / (100 * √(size w v) ^ 3) := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le (by positivity)] at hv
    simp only [kernel, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (x := v / 2)
      (by linarith [hv.1]) (by linarith [hv.2]))]
  have hcont : Continuous fun v => cos w * sin (v / 2) / (100 * √(size w v) ^ 3) := by
    have hS : Continuous (size w) := by
      unfold size
      fun_prop
    refine Continuous.div (by fun_prop) (by fun_prop) fun v => ?_
    have := sqrt_pos.2 (size_pos w v)
    positivity
  have hend : size w (2 * π) = size w 0 := by simp [size]
  have hq := sqrt_pos.2 (size_pos w 0)
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hderiv v)
    (hcont.intervalIntegrable _ _), hend, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), zero_div, cos_pi,
    cos_zero]
  field_simp
  ring

/-- An upper bound for the integral over the difference of the two parameters, of which the second
term is large where the two points pass over each other at the crossing of the shadow. -/
theorem cos_div_le (x : ℝ) : cos (x + π) / (25 * base (x + π) * √(size (x + π) 0)) ≤
    37 / 125 - 160 * (1 + (50 * x) ^ 2)⁻¹ := by
  have hB := base_pos (x + π)
  have hq := sqrt_pos.2 (size_pos (x + π) 0)
  have h₁ := cos_le_one x
  have hbase : base (x + π) = (1 - cos x) / 2 + (1 + cos x) / 20000 := by
    rw [base, cos_add_pi]
    ring
  have hsize : size (x + π) 0 = 4 * cos x ^ 2 + base (x + π) := by
    simp [size]
  rcases le_or_gt |x| (1 / 2) with hx | hx
  · have hx2 : x ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg x]
    have hc := one_sub_sq_div_two_le_cos (x := x)
    have hB' : base (x + π) ≤ (1 + (50 * x) ^ 2) / 10000 := by
      rw [hbase]
      linarith
    have hq' : √(size (x + π) 0) ≤ 35 / 16 := by
      rw [sqrt_le_left (by norm_num), hsize]
      nlinarith
    have h : 160 * (1 + (50 * x) ^ 2)⁻¹ ≤ cos x / (25 * base (x + π) * √(size (x + π) 0)) := by
      rw [le_div_iff₀ (by positivity), ← div_eq_mul_inv, div_mul_eq_mul_div,
        div_le_iff₀ (by positivity)]
      have h' := mul_le_mul hB' hq' hq.le (by positivity)
      nlinarith
    rw [cos_add_pi, neg_div]
    linarith
  · have h : 160 * (1 + (50 * x) ^ 2)⁻¹ ≤ 32 / 125 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have : (1 / 2) ^ 2 < x ^ 2 := by
        rw [← sq_abs x]
        gcongr
      linarith
    have h' : cos (x + π) / (25 * base (x + π) * √(size (x + π) 0)) ≤ 1 / 25 := by
      rcases le_or_gt (cos (x + π)) 0 with hc | hc
      · exact (div_nonpos_of_nonpos_of_nonneg hc (by positivity)).trans (by norm_num)
      · have e₁ : 1 / 2 ≤ base (x + π) := by
          rw [cos_add_pi] at hc
          rw [hbase]
          linarith
        have e₂ : 2 * cos (x + π) ≤ √(size (x + π) 0) := by
          apply le_sqrt_of_sq_le
          rw [hsize, cos_add_pi]
          linarith
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul e₁ e₂ (by positivity) hB.le]
    linarith

/-- The Gauss integral of the curve with itself is less than `-2π`. -/
theorem linkingIntegral_curve_lt : linkingIntegral curve curve < -(2 * π) := by
  have h₁ : linkingIntegral curve curve =
      ∫ x in -π..π, cos (x + π) / (25 * base (x + π) * √(size (x + π) 0)) := by
    rw [linkingIntegral, gaussLinking]
    simp only [gaussIntegrand_curve]
    rw [integral_kernel]
    simp only [integral_kernel_right]
    rw [intervalIntegral.integral_comp_add_right
      (fun w => cos w / (25 * base w * √(size w 0))), neg_add_cancel, two_mul]
  have hf : Continuous fun x : ℝ => 160 * (1 + (50 * x) ^ 2)⁻¹ := by
    refine continuous_const.mul (Continuous.inv₀ (by fun_prop) fun x => ?_)
    positivity
  have hJ : Continuous fun x => cos (x + π) / (25 * base (x + π) * √(size (x + π) 0)) := by
    have hB : Continuous fun x => base (x + π) := by
      unfold base
      fun_prop
    have hS : Continuous fun x => size (x + π) 0 := by
      unfold size
      fun_prop
    refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
    have := base_pos (x + π)
    have := sqrt_pos.2 (size_pos (x + π) 0)
    positivity
  have h₂ : ∫ x in -π..π, (37 / 125 - 160 * (1 + (50 * x) ^ 2)⁻¹) =
      2 * π * (37 / 125) - 32 / 5 * arctan (50 * π) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (hf.intervalIntegrable _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun y => (1 + y ^ 2)⁻¹) (by norm_num),
      integral_inv_one_add_sq, mul_neg, arctan_neg, smul_eq_mul, smul_eq_mul]
    ring
  have h₃ : π / 2 - 1 / 150 ≤ arctan (50 * π) := by
    have h : arctan (50 * π)⁻¹ ≤ (50 * π)⁻¹ := by
      have h := le_tan (arctan_nonneg.2 (inv_nonneg.2 (by positivity : 0 ≤ 50 * π)))
        (arctan_lt_pi_div_two _)
      rwa [tan_arctan] at h
    have h' : (50 * π)⁻¹ ≤ 1 / 150 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith [pi_gt_three]
    rw [arctan_inv_of_pos (by positivity)] at h
    linarith
  have hg : Continuous fun x : ℝ => 37 / 125 - 160 * (1 + (50 * x) ^ 2)⁻¹ := continuous_const.sub hf
  have h₄ := intervalIntegral.integral_mono_on (μ := volume) (a := -π) (b := π)
    (by linarith [pi_pos]) (hJ.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
    fun x _ => cos_div_le x
  rw [h₁]
  linarith [pi_gt_three]

/-- There is a knot whose Gauss integral with itself, divided by `4π`, has a nearest integer that is
not `0`. -/
theorem exists_round_linkingIntegral_ne_zero :
    ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      round (linkingIntegral (L 0) (L 0) / (4 * π)) ≠ 0 := by
  refine ⟨Link.ofContDiff (fun _ => curve) (fun _ => ?_) (fun _ t => ?_) (fun _ t h => ?_)
    (fun i j s t h => ⟨Subsingleton.elim i j, ?_⟩), ?_⟩
  · rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_sin.comp (contDiff_const.mul contDiff_id)
    · exact contDiff_sin
    · exact contDiff_cos.div_const 100
  · have e : 2 * (t + 2 * π) = 2 * t + 2 * π + 2 * π := by ring
    simp only [curve, e, sin_add_two_pi, cos_add_two_pi]
  · rw [(hasDerivAt_curve t).deriv] at h
    have h₁ : cos t = 0 := congrFun (congrArg WithLp.ofLp h) 1
    have h₂ : -sin t / 100 = 0 := congrFun (congrArg WithLp.ofLp h) 2
    have h₃ : sin t = 0 := by linarith
    simpa [h₁, h₃] using sin_sq_add_cos_sq t
  · have h₁ : sin s = sin t := congrFun (congrArg WithLp.ofLp h) 1
    have h₂ : cos s / 100 = cos t / 100 := congrFun (congrArg WithLp.ofLp h) 2
    exact exists_int_sub_eq_of_cos_eq_of_sin_eq (by linarith) h₁
  · have h : linkingIntegral curve curve / (4 * π) < -(1 / 2) := by
      rw [div_lt_iff₀ (by positivity)]
      linarith [linkingIntegral_curve_lt]
    change round (linkingIntegral curve curve / (4 * π)) ≠ 0
    rw [round_eq]
    exact (Int.floor_lt.2 (by push_cast; linarith)).ne

end Knot.GaussSelfIntegral
