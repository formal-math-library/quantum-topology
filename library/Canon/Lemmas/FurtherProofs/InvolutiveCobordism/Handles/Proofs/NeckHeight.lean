/-
The height on the neck of a one-handle.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Germ

/-!
# The height on a neck

A neck is a shell about the unit sphere of Euclidean space.  The height on it is the first
coordinate of the direction times the distance from the unit sphere, rounded near zero.  It has two
critical points, on the first axis; the second derivative has two positive directions at the lower
one and one at the upper one.

## Main results

* `FurtherProofs.InvolutiveCobordism.exists_neckHeight`: the height.
-/

open Set Metric Function Filter
open scoped ContDiff Topology

namespace FurtherProofs.InvolutiveCobordism

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The slope of the function `exp (-1 / x)` is less than one. -/
private theorem slope_expNegInvGlue_lt_one (x : ℝ) : x⁻¹ ^ 2 * expNegInvGlue x < 1 := by
  rcases le_or_gt x 0 with h | h
  · rw [expNegInvGlue.zero_of_nonpos h, mul_zero]
    exact one_pos
  · have hu : 0 < x⁻¹ := inv_pos.2 h
    have h1 : x⁻¹ < Real.exp (x⁻¹ / 2) := by
      nlinarith [Real.quadratic_le_exp_of_nonneg (half_pos hu).le, sq_nonneg (x⁻¹ - 2)]
    have h2 : x⁻¹ ^ 2 < Real.exp x⁻¹ := by
      rw [show Real.exp x⁻¹ = Real.exp (x⁻¹ / 2) ^ 2 by rw [← Real.exp_nat_mul]; congr 1; ring]
      exact pow_lt_pow_left₀ h1 hu.le two_ne_zero
    rw [expNegInvGlue, if_neg h.not_ge, Real.exp_neg, ← div_eq_mul_inv]
    exact (div_lt_one (Real.exp_pos _)).2 h2

/-- The absolute value, rounded near zero: it is smooth and positive, and its slope is a positive
multiple of the argument. -/
private theorem exists_roundedAbs : ∃ η m : ℝ → ℝ, ContDiff ℝ ∞ η ∧ ContDiff ℝ ∞ m ∧
    (∀ s, HasDerivAt η (s * m s) s) ∧ (∀ s, 0 < m s) ∧ (∀ s, 0 < η s) ∧
      ∀ s, 1 / 2 ≤ |s| → η s = |s| := by
  have hd : ∀ x, HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := fun x => by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x
  have hs : ContDiff ℝ ∞ fun x => x⁻¹ ^ 2 * expNegInvGlue x := by
    have := expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := ⊤) (.X ^ 2)
    simpa only [Polynomial.eval_pow, Polynomial.eval_X] using this
  have hq : ContDiff ℝ ∞ fun s : ℝ => 1 / 4 - s ^ 2 := by fun_prop
  have hg : ContDiff ℝ ∞ fun s : ℝ => s ^ 2 + expNegInvGlue (1 / 4 - s ^ 2) :=
    (contDiff_id.pow 2).add (expNegInvGlue.contDiff.comp hq)
  have hpos : ∀ s : ℝ, 0 < s ^ 2 + expNegInvGlue (1 / 4 - s ^ 2) := fun s => by
    rcases eq_or_ne s 0 with rfl | h
    · simpa using expNegInvGlue.pos_of_pos (x := 4⁻¹) (by norm_num)
    · exact add_pos_of_pos_of_nonneg (by positivity) (expNegInvGlue.nonneg _)
  have hη := hg.sqrt fun s => (hpos s).ne'
  refine ⟨fun s => √(s ^ 2 + expNegInvGlue (1 / 4 - s ^ 2)),
    fun s => (1 - (1 / 4 - s ^ 2)⁻¹ ^ 2 * expNegInvGlue (1 / 4 - s ^ 2)) /
      √(s ^ 2 + expNegInvGlue (1 / 4 - s ^ 2)), hη,
    (contDiff_const.sub (hs.comp hq)).div hη fun s => (Real.sqrt_pos.2 (hpos s)).ne', fun s => ?_,
    fun s => div_pos (sub_pos.2 (slope_expNegInvGlue_lt_one _)) (Real.sqrt_pos.2 (hpos s)),
    fun s => Real.sqrt_pos.2 (hpos s), fun s h => ?_⟩
  · have h1 := (hasDerivAt_pow 2 s).const_sub (1 / 4)
    refine (((hasDerivAt_pow 2 s).add ((hd _).comp s h1)).sqrt (hpos s).ne').congr_deriv ?_
    have := (Real.sqrt_pos.2 (hpos s)).ne'
    simp only [comp_apply, Pi.add_apply]
    field_simp
    push_cast
    ring
  · beta_reduce
    rw [expNegInvGlue.zero_of_nonpos, add_zero, Real.sqrt_sq_eq_abs]
    nlinarith [sq_abs s, abs_nonneg s]

/-- **The height on a neck**: off `1 / 2` of the unit sphere it is the first coordinate of the
direction times the distance from the sphere.  It has the sign of the first coordinate, rises along
the first axis where it vanishes, and has one critical point where it is negative.  Where it is
critical its second derivative is diagonal without zero entries; one of them is negative, and two
are positive exactly if the height is negative. -/
theorem exists_neckHeight : ∃ F : E3 → ℝ, ContDiffOn ℝ ∞ F {0}ᶜ ∧
    (∀ s > -1, 1 / 2 ≤ |s| → ∀ v : sphere (0 : E3) 1, F ((s + 1) • (v : E3)) = |s| * v.1 0) ∧
    fderiv ℝ F (EuclideanSpace.single 0 (-1)) = 0 ∧
    ∀ y ≠ 0, (F y < 0 ↔ y 0 < 0) ∧ (F y = 0 → 0 < fderiv ℝ F y (EuclideanSpace.single 0 1)) ∧
      (fderiv ℝ F y = 0 → (F y < 0 → y = EuclideanSpace.single 0 (-1)) ∧
        ∃ d : Fin 3 → ℝ, (∀ l, d l ≠ 0) ∧ (∃ l, d l < 0) ∧
          (∀ u v, fderiv ℝ (fderiv ℝ F) y u v = ∑ l, d l * u l * v l) ∧
            (F y < 0 ↔ ∃ i j, i ≠ j ∧ 0 < d i ∧ 0 < d j)) := by
  obtain ⟨η, m, hη, hm, hd, hm0, hη0, habs⟩ := exists_roundedAbs
  -- the factor of the first coordinate, as a function of the square of the distance from zero
  set n : ℝ → ℝ := fun t => η (√t - 1) / √t with hn
  set n' : ℝ → ℝ := fun t => ((√t - 1) * m (√t - 1) - n t) / (2 * t) with hn'
  have hsqrt : ∀ t : ℝ, 0 < t → HasDerivAt (fun t => √t - 1) (1 / (2 * √t)) t := fun t ht =>
    (Real.hasDerivAt_sqrt ht.ne').sub_const 1
  have hnd : ∀ t : ℝ, 0 < t → HasDerivAt n (n' t) t := fun t ht => by
    have hs := (Real.sqrt_pos.2 ht).ne'
    refine (((hd _).comp t (hsqrt t ht)).div (Real.hasDerivAt_sqrt ht.ne') hs).congr_deriv ?_
    simp only [hn', hn, comp_apply]
    rw [Real.sq_sqrt ht.le]
    field_simp
  have hn1 : HasDerivAt n' (m 0 / 4 + 3 / 4 * η 0) 1 := by
    have h1 : HasDerivAt (fun t => √t - 1) (1 / 2) 1 := by simpa using hsqrt 1 one_pos
    have h2 := (h1.mul (((hm.differentiable (by simp)).differentiableAt.hasDerivAt).comp 1 h1)).sub
      (hnd 1 one_pos)
    refine (h2.div ((hasDerivAt_id 1).const_mul 2) (by norm_num)).congr_deriv ?_
    simp [hn', hn]
    ring
  -- the height and its partial derivatives
  set F : E3 → ℝ := fun z => n (‖z‖ ^ 2) * z 0
  set g : Fin 3 → E3 → ℝ := fun l z =>
    (if l = 0 then n (‖z‖ ^ 2) else 0) + 2 * n' (‖z‖ ^ 2) * z 0 * z l
  have hsq : ∀ {y : E3}, y ≠ 0 → 0 < ‖y‖ ^ 2 := fun h => by positivity
  have hco : ∀ (l : Fin 3) (y : E3), HasFDerivAt (fun z : E3 => z l)
      (EuclideanSpace.proj l : E3 →L[ℝ] ℝ) y := fun l y =>
    (EuclideanSpace.proj l : E3 →L[ℝ] ℝ).hasFDerivAt
  have hq : ∀ y : E3, HasFDerivAt (fun z : E3 => ‖z‖ ^ 2) (2 • innerSL ℝ y) y := fun y =>
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have hF : ∀ y ≠ 0, HasFDerivAt F (∑ l, g l y • (EuclideanSpace.proj l : E3 →L[ℝ] ℝ)) y :=
    fun y hy => by
      refine (((hnd _ (hsq hy)).comp_hasFDerivAt y (hq y)).mul (hco 0 y)).congr_fderiv ?_
      ext v
      simp [g, Fin.sum_univ_three, PiLp.inner_apply]
      ring
  have hFg : ∀ y ≠ 0, ∀ l, fderiv ℝ F y (EuclideanSpace.single l 1) = g l y := fun y hy l => by
    rw [(hF y hy).fderiv]
    fin_cases l <;> simp [Fin.sum_univ_three]
  have hnpos : ∀ {y : E3}, y ≠ 0 → 0 < n (‖y‖ ^ 2) := fun h =>
    div_pos (hη0 _) (Real.sqrt_pos.2 (hsq h))
  have hN : n 1 = η 0 := by simp [hn]
  have hN' : n' 1 = -(η 0 / 2) := by
    simp [hn', hN]
    ring
  refine ⟨F, fun y hy => ?_, fun s hs h v => ?_, ?_, fun y hy => ⟨?_, fun h => ?_, fun h => ?_⟩⟩
  · have hs : ContDiffAt ℝ ∞ (fun z : E3 => √(‖z‖ ^ 2)) y :=
      (contDiff_norm_sq ℝ).contDiffAt.sqrt (hsq hy).ne'
    exact (((hη.contDiffAt.comp y (hs.sub contDiffAt_const)).div hs
      (Real.sqrt_pos.2 (hsq hy)).ne').mul
        (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).contDiff.contDiffAt).contDiffWithinAt
  · have hs' : 0 < s + 1 := by linarith
    have hn : ‖(s + 1) • (v : E3)‖ = s + 1 := by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hs'.le]
    simp only [F, n, hn, Real.sqrt_sq hs'.le, add_sub_cancel_right, habs s h, PiLp.smul_apply,
      smul_eq_mul]
    field_simp
  · rw [(hF _ (by simp)).fderiv]
    refine Finset.sum_eq_zero fun l _ => smul_eq_zero_of_left ?_ _
    fin_cases l <;> simp [g, hN, hN', mul_div_cancel₀]
  · simp only [F, mul_neg_iff, hnpos hy, (hnpos hy).not_gt, true_and, false_and, or_false]
  · have h0 : y 0 = 0 := (mul_eq_zero.1 h).resolve_left (hnpos hy).ne'
    rw [hFg y hy]
    simpa [g, h0] using hnpos hy
  · -- a critical point is a unit vector on the first axis
    have hg : ∀ l, g l y = 0 := fun l => by rw [← hFg y hy, h]; rfl
    have hg0 : n (‖y‖ ^ 2) + 2 * n' (‖y‖ ^ 2) * y 0 * y 0 = 0 := by simpa [g] using hg 0
    have hne : 2 * n' (‖y‖ ^ 2) * y 0 ≠ 0 := fun h0 => (hnpos hy).ne' (by simpa [h0] using hg0)
    have h1 : y 1 = 0 := (mul_eq_zero.1 (by simpa [g] using hg 1)).resolve_left hne
    have h2 : y 2 = 0 := (mul_eq_zero.1 (by simpa [g] using hg 2)).resolve_left hne
    have hy2 : ‖y‖ ^ 2 = y 0 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, h1, h2]
      ring
    have hnorm : ‖y‖ = 1 := by
      have ht : 2 * ‖y‖ ^ 2 * n' (‖y‖ ^ 2) =
          (√(‖y‖ ^ 2) - 1) * m (√(‖y‖ ^ 2) - 1) - n (‖y‖ ^ 2) :=
        mul_div_cancel₀ _ (mul_pos two_pos (hsq hy)).ne'
      have : (√(‖y‖ ^ 2) - 1) * m (√(‖y‖ ^ 2) - 1) = 0 := by
        linear_combination hg0 - ht + 2 * n' (‖y‖ ^ 2) * hy2
      rw [Real.sqrt_sq (norm_nonneg y)] at this
      linarith [(mul_eq_zero.1 this).resolve_right (hm0 _).ne']
    have hy0 : y 0 ^ 2 = 1 := by rw [← hy2, hnorm, one_pow]
    have hFy : F y = η 0 * y 0 := by simp [F, hnorm, hN]
    refine ⟨fun hneg => ?_, ![y 0 * m 0, -(y 0 * η 0), -(y 0 * η 0)], fun l => ?_, ?_,
      fun u v => ?_, ?_⟩
    · have h0 : y 0 = -1 := (sq_eq_one_iff.1 hy0).resolve_left fun h0 => by
        rw [hFy, h0, mul_one] at hneg
        exact hneg.not_gt (hη0 0)
      ext l
      fin_cases l <;> simp [h0, h1, h2]
    · have : y 0 ≠ 0 := fun h => by simp [h] at hy0
      fin_cases l <;> simp [this, (hm0 0).ne', (hη0 0).ne']
    · rcases sq_eq_one_iff.1 hy0 with h | h
      · exact ⟨1, by simp [h, hη0 0]⟩
      · exact ⟨0, by simp [h, hm0 0]⟩
    · have hn2 : ∀ {k : ℝ → ℝ} {c : ℝ}, HasDerivAt k c 1 →
          HasFDerivAt (fun z : E3 => k (‖z‖ ^ 2)) (c • 2 • innerSL ℝ y) y := fun h =>
        HasDerivAt.comp_hasFDerivAt (f := fun z : E3 => ‖z‖ ^ 2) y (by rwa [hnorm, one_pow]) (hq y)
      have hG : ∀ l, HasFDerivAt (g l) ((if l = 0 then n' 1 • 2 • innerSL ℝ y else 0) + _) y :=
        fun l => HasFDerivAt.add (by
          split_ifs
          · exact hn2 (hnd 1 one_pos)
          · exact hasFDerivAt_const _ _) ((((hn2 hn1).const_mul 2).mul (hco 0 y)).mul (hco l y))
      rw [HandleCalculus.fderiv_fderiv_eq_of_coordinates
        ((isOpen_ne.eventually_mem hy).mono fun z hz => hF z hz) hG]
      simp [Fin.sum_univ_three, PiLp.inner_apply, h1, h2, hnorm, hN']
      linear_combination (2 * u 0 * v 0 * y 0 * (m 0 / 4 + 3 / 4 * η 0) * 2) * hy0
    · rw [hFy]
      rcases sq_eq_one_iff.1 hy0 with h | h
      · refine iff_of_false (by simp [h, (hη0 0).le]) ?_
        rintro ⟨i, j, hij, hi, hj⟩
        fin_cases i <;> fin_cases j <;> simp [h] at hij hi hj <;> linarith [hη0 0]
      · exact iff_of_true (by simp [h, hη0 0])
          ⟨1, 2, by decide, by simp [h, hη0 0], by simp [h, hη0 0]⟩

end FurtherProofs.InvolutiveCobordism
