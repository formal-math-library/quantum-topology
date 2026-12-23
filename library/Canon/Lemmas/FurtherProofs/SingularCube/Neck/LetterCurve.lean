/-
Two nested circles in the plane which continue the strands of a crossing.
-/
import Canon.Lemmas.InstantonFloer.CubeExample.Arc
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Circles

/-!
# The strands of a crossing as parts of nested circles

The two strands of a picture of a crossing are the graphs of a positive function `A` and of `-A`.
For a smooth function `s`, the zeros of `(y - s x) ^ 2 + x ^ 2 - X ^ 2` are a circle.  Near zero
one half of it is the graph of `A` for a suitable `s`, and the other half lies far above.  So the
upper strand is part of a circle, and the lower strand of a larger one around it.

## Main result

* `FurtherProofs.SingularCube.exists_letterCurve`
-/

open scoped ContDiff
open Function Jordan Set

noncomputable section

namespace FurtherProofs.SingularCube

open InstantonFloer.CubeExample

/-- The strands are the graphs of a function and of its negative. -/
private theorem exists_strand : ∃ A : ℝ → ℝ, ContDiff ℝ ∞ A ∧ (∀ x, 0 < A x) ∧
    (∀ x, A x ^ 2 ≤ x ^ 2 + 1 / 3) ∧ (∀ x, 7 / 24 ≤ x ^ 2 → A x = |x|) ∧
      ∀ x y, 3 * (y ^ 2 - x ^ 2) = bend (2 - 3 * (x ^ 2 + y ^ 2)) ↔ y = A x ∨ y = -A x := by
  have hd (u : ℝ) : HasDerivAt (fun u => u + bend u) (1 + deriv bend u) u :=
    (hasDerivAt_id u).add (contDiff_bend.differentiable (by simp) u).hasDerivAt
  have hm : StrictMono fun u => u + bend u := strictMono_id.add_monotone monotone_bend
  have hc : ContDiff ℝ ∞ fun u => u + bend u := contDiff_id.add contDiff_bend
  have hs : Surjective fun u => u + bend u := by
    intro c
    have h1 : min c 0 + bend (min c 0) ≤ c := by
      rw [bend_of_le ((min_le_right _ _).trans (by norm_num)), add_zero]
      exact min_le_left _ _
    obtain ⟨u, -, hu⟩ := intermediate_value_Icc (min_le_left c 0) hc.continuous.continuousOn
      ⟨h1, le_add_of_nonneg_right (bend_nonneg c)⟩
    exact ⟨u, hu⟩
  let e := (hm.orderIsoOfSurjective _ hs).toHomeomorph
  have he : ContDiff ℝ ∞ e.symm := e.contDiff_symm_deriv
    (fun u => (add_pos_of_pos_of_nonneg one_pos monotone_bend.deriv_nonneg).ne') hd hc
  let v (x : ℝ) : ℝ := e.symm (2 - 6 * x ^ 2)
  have hv (x : ℝ) : v x + bend (v x) = 2 - 6 * x ^ 2 := e.apply_symm_apply _
  have hp (x : ℝ) : 0 < (2 - 3 * x ^ 2 - v x) / 3 := by
    have h1 := bend_nonneg (v x)
    rcases eq_or_ne x 0 with rfl | hx
    · by_contra! h
      have h2 := bend_of_ge (u := v 0) (by linarith)
      linarith [hv 0]
    · linarith [hv x, sq_pos_of_ne_zero hx]
  refine ⟨fun x => √((2 - 3 * x ^ 2 - v x) / 3), ?_, fun x => Real.sqrt_pos.2 (hp x), fun x => ?_,
    fun x hx => ?_, fun x y => ?_⟩
  · refine ContDiff.sqrt (((contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))).sub
      (he.comp ?_)).div_const 3) fun x => (hp x).ne'
    fun_prop
  · rw [Real.sq_sqrt (hp x).le]
    have h1 : bend (v x) ≤ 1 := by
      by_contra! h
      have h2 := bend_le (v x)
      rcases le_total (v x) 0 with h3 | h3
      · rw [max_eq_right h3] at h2
        linarith
      · rw [max_eq_left h3] at h2
        linarith [hv x, sq_nonneg x]
    linarith [hv x]
  · have h1 := bend_of_le (u := v x) (by linarith [hv x, bend_nonneg (v x)])
    rw [← Real.sqrt_sq_eq_abs]
    exact congrArg _ (by linarith [hv x])
  · rw [← sq_eq_sq_iff_eq_or_eq_neg, Real.sq_sqrt (hp x).le]
    constructor
    · intro h
      have h1 : 2 - 3 * (x ^ 2 + y ^ 2) = v x :=
        hm.injective ((by linarith : _ = _).trans (hv x).symm)
      linarith
    · intro h
      have h1 : 2 - 3 * (x ^ 2 + y ^ 2) = v x := by linarith
      rw [h1]
      linarith [hv x]

/-- The height of a circle of radius `X` near zero. -/
private theorem exists_height {X : ℝ} (hX : 0 < X) : ∃ r : ℝ → ℝ, ContDiff ℝ ∞ r ∧ (∀ x, 0 < r x) ∧
    (∀ x, X ^ 2 - x ^ 2 ≤ r x ^ 2) ∧ (∀ x, r x ≤ X) ∧
      ∀ x, 4 * x ^ 2 ≤ 3 * X ^ 2 → r x ^ 2 = X ^ 2 - x ^ 2 := by
  have hX2 : 0 < X ^ 2 := by positivity
  let σ (x : ℝ) : ℝ := Real.smoothTransition (8 * (X ^ 2 - x ^ 2) / X ^ 2 - 1)
  have hσ (x : ℝ) (hx : 4 * x ^ 2 ≤ 3 * X ^ 2) : σ x = 1 :=
    Real.smoothTransition.one_of_one_le (by rw [le_sub_iff_add_le, le_div_iff₀ hX2]; linarith)
  have h0 (x : ℝ) : 0 ≤ σ x := Real.smoothTransition.nonneg _
  have h1 (x : ℝ) : σ x ≤ 1 := Real.smoothTransition.le_one _
  have hq (x : ℝ) : 0 < X ^ 2 / 4 * (1 - σ x) + (X ^ 2 - x ^ 2) * σ x := by
    rcases le_or_gt (8 * (X ^ 2 - x ^ 2)) (X ^ 2) with h | h
    · have h2 : σ x = 0 := Real.smoothTransition.zero_of_nonpos
        (by rw [sub_nonpos, div_le_one hX2]; exact h)
      rw [h2]
      linarith
    · rcases (h0 x).eq_or_lt with h2 | h2
      · rw [← h2]
        linarith
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (sub_nonneg.2 (h1 x)))
          (mul_pos (by linarith) h2)
  refine ⟨fun x => √(X ^ 2 / 4 * (1 - σ x) + (X ^ 2 - x ^ 2) * σ x),
    ContDiff.sqrt ?_ fun x => (hq x).ne', fun x => Real.sqrt_pos.2 (hq x),
    fun x => ?_, fun x => Real.sqrt_le_iff.2 ⟨hX.le, ?_⟩, fun x hx => ?_⟩
  · have h2 : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp (by fun_prop)
    fun_prop
  · rw [Real.sq_sqrt (hq x).le]
    rcases le_total (4 * x ^ 2) (3 * X ^ 2) with h | h
    · simp [hσ x h]
    · nlinarith [h1 x]
  · nlinarith [h0 x, h1 x, mul_nonneg (h0 x) (sq_nonneg x)]
  · rw [Real.sq_sqrt (hq x).le]
    simp [hσ x hx]

/-- The equation of a circle round the graph of `s`. -/
private def circleEquation (s : ℝ → ℝ) (X : ℝ) (z : ℂ) : ℝ :=
  (z.im - s z.re) ^ 2 + z.re ^ 2 - X ^ 2

private theorem contDiff_circleEquation {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) (X : ℝ) :
    ContDiff ℝ ∞ (circleEquation s X) := by
  have h1 : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have h2 : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  have h3 := hs.comp h1
  exact (((h2.sub h3).pow 2).add (h1.pow 2)).sub contDiff_const

private theorem fderiv_circleEquation_ne_zero {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) {X : ℝ}
    (hX : 0 < X) {z : ℂ} (hz : circleEquation s X z = 0) :
    fderiv ℝ (circleEquation s X) z ≠ 0 := by
  intro h0
  have h1 := ((contDiff_circleEquation hs X).differentiable (by simp) z).hasFDerivAt
  rw [h0] at h1
  have h2 : z.im - s z.re = 0 := by
    have h3 : HasDerivAt (fun t : ℝ => circleEquation s X (z + t • Complex.I))
        (2 * (z.im - s z.re)) 0 := by
      have h4 := (((((hasDerivAt_id (0 : ℝ)).const_add z.im).sub_const (s z.re)).pow 2).add_const
        (z.re ^ 2)).sub_const (X ^ 2)
      simpa [circleEquation] using h4
    have h4 := h3.unique (h1.hasLineDerivAt Complex.I)
    simpa using h4
  have h3 : z.re = 0 := by
    have h4 : HasDerivAt (fun t : ℝ => circleEquation s X (z + t • 1)) (2 * z.re) 0 := by
      have h5 := (hasDerivAt_id (0 : ℝ)).const_add z.re
      have h6 := (hs.differentiable (by simp) _).hasDerivAt.comp _ h5
      have h7 := (((h6.const_sub z.im).pow 2).add (h5.pow 2)).sub_const (X ^ 2)
      simpa [circleEquation, h2] using h7
    have h5 := h4.unique (h1.hasLineDerivAt 1)
    simpa using h5
  rw [circleEquation, h2, h3] at hz
  nlinarith

private theorem isJordanCurve_circleEquation {s : ℝ → ℝ} (hs : Continuous s) {X : ℝ}
    (hX : 0 < X) : IsJordanCurve (circleEquation s X ⁻¹' {0}) := by
  have h1 : Continuous fun z : ℂ => (s z.re : ℂ) * Complex.I :=
    (Complex.continuous_ofReal.comp (hs.comp Complex.continuous_re)).mul continuous_const
  let e : ℂ ≃ₜ ℂ :=
    { toFun z := z + s z.re * Complex.I
      invFun z := z - s z.re * Complex.I
      left_inv z := by simp
      right_inv z := by simp
      continuous_toFun := continuous_id.add h1
      continuous_invFun := continuous_id.sub h1 }
  convert (isJordanCurve_sphere hX).image e using 1
  ext z
  rw [e.image_eq_preimage_symm, mem_preimage, mem_preimage, mem_singleton_iff, circleEquation,
    mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) hX.le, Complex.sq_norm,
    Complex.normSq_apply, sub_eq_zero]
  change _ ↔ (z - s z.re * Complex.I).re * (z - s z.re * Complex.I).re +
    (z - s z.re * Complex.I).im * (z - s z.re * Complex.I).im = X ^ 2
  simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero]
  exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- **The strands** of a picture are parts of two circles, one of them inside the other one.
Outside of the unit disc, the lower half of the circles lies beside the diagonals. -/
theorem exists_letterCurve {m : ℝ} (hm : 1 ≤ m) : ∃ (R : ℝ) (f : ℂ → ℝ) (C : Bool → Set ℂ),
    m ≤ R ∧ ContDiff ℝ ∞ f ∧ (∀ z, f z = 0 → fderiv ℝ f z ≠ 0) ∧ Injective C ∧
      (∀ D, IsCircleOf (f ⁻¹' {0}) D ↔ D ∈ range C) ∧
      (∀ z, f z = 0 → |z.re| < R ∧ |z.im| < R) ∧
      (∀ z : ℂ, |z.re| ≤ m → |z.im| ≤ m → (f z = 0 ↔
        3 * (z.im ^ 2 - z.re ^ 2) = bend (2 - 3 * (z.re ^ 2 + z.im ^ 2)))) ∧
      (∀ z, f z = 0 → z.im ≤ 0 → 1 ≤ ‖z‖ → |z.im| ≤ |z.re|) ∧
      ∀ i, (⟨0, (bif i then 1 else -1) / √3⟩ : ℂ) ∈ C i := by
  obtain ⟨A, hA, hA0, hA1, hA2, hA3⟩ := exists_strand
  have hm0 : 0 < m := by linarith
  obtain ⟨r, hr, hr0, hr1, hr2, hr3⟩ := exists_height (X := 2 * m) (by positivity)
  obtain ⟨q, hq, hq0, hq1, hq2, hq3⟩ := exists_height (X := 8 * m) (by positivity)
  let g := circleEquation (fun x => A x + r x) (2 * m)
  let h := circleEquation (fun x => q x - A x) (8 * m)
  -- the inner circle lies above the upper strand, the outer one above the lower strand
  have hg (z : ℂ) (hz : g z = 0) : z.re ^ 2 ≤ (2 * m) ^ 2 ∧ A z.re ≤ z.im ∧
      z.im ≤ A z.re + 2 * r z.re := by
    change (z.im - (A z.re + r z.re)) ^ 2 + z.re ^ 2 - (2 * m) ^ 2 = 0 at hz
    have h1 := abs_le_of_sq_le_sq' (a := z.im - (A z.re + r z.re)) (b := r z.re)
      (by linarith [hr1 z.re]) (hr0 _).le
    exact ⟨by linarith [sq_nonneg (z.im - (A z.re + r z.re))], by linarith [h1.1],
      by linarith [h1.2]⟩
  have hh (z : ℂ) (hz : h z = 0) : z.re ^ 2 ≤ (8 * m) ^ 2 ∧ -A z.re ≤ z.im ∧
      z.im ≤ 2 * q z.re - A z.re := by
    change (z.im - (q z.re - A z.re)) ^ 2 + z.re ^ 2 - (8 * m) ^ 2 = 0 at hz
    have h1 := abs_le_of_sq_le_sq' (a := z.im - (q z.re - A z.re)) (b := q z.re)
      (by linarith [hq1 z.re]) (hq0 _).le
    exact ⟨by linarith [sq_nonneg (z.im - (q z.re - A z.re))], by linarith [h1.1],
      by linarith [h1.2]⟩
  have hAle {x : ℝ} {k : ℝ} (hk : 1 ≤ k) (hx : x ^ 2 ≤ (k * m) ^ 2) : A x ≤ (k + 1) * m := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    nlinarith [hA1 x, mul_le_mul hk hm one_pos.le (by linarith)]
  have hgh (z : ℂ) (hz : g z = 0) : h z ≠ 0 := by
    obtain ⟨h1, h2, h3⟩ := hg z hz
    have h4 := hq3 z.re (by nlinarith)
    have h5 : 7 * m ≤ q z.re := (abs_le_of_sq_le_sq' (by nlinarith) (hq0 _).le).2
    have h6 := mul_neg_of_pos_of_neg (a := z.im + A z.re) (b := z.im + A z.re - 2 * q z.re)
      (by linarith [hA0 z.re]) (by linarith [hAle one_le_two h1, hr2 z.re])
    refine ne_of_lt ?_
    change (z.im - (q z.re - A z.re)) ^ 2 + z.re ^ 2 - (8 * m) ^ 2 < 0
    linarith
  have hdisj : Disjoint (g ⁻¹' {0}) (h ⁻¹' {0}) := disjoint_left.2 fun z hz hz' => hgh z hz hz'
  have hcg : ContDiff ℝ ∞ g := contDiff_circleEquation (hA.add hr) _
  have hch : ContDiff ℝ ∞ h := contDiff_circleEquation (hq.sub hA) _
  have hJg : IsJordanCurve (g ⁻¹' {0}) :=
    isJordanCurve_circleEquation (hA.add hr).continuous (by positivity)
  have hJh : IsJordanCurve (h ⁻¹' {0}) :=
    isJordanCurve_circleEquation (hq.sub hA).continuous (by positivity)
  have hgh0 : (fun z => g z * h z) ⁻¹' {0} = g ⁻¹' {0} ∪ h ⁻¹' {0} := by
    ext z
    simp
  refine ⟨20 * m, fun z => g z * h z, fun i => bif i then g ⁻¹' {0} else h ⁻¹' {0}, by linarith,
    hcg.mul hch, fun z hz => ?_, ?_, fun D => ?_, fun z hz => ?_, fun z hx hy => ?_,
    fun z hz hy hn => ?_, fun i => ?_⟩
  · have h1 := fderiv_fun_mul (hcg.differentiable (by simp) z) (hch.differentiable (by simp) z)
    rw [h1]
    rcases mul_eq_zero.1 hz with h2 | h2
    · rw [h2, zero_smul, zero_add]
      exact smul_ne_zero (hgh z h2) (fderiv_circleEquation_ne_zero (hA.add hr) (by positivity) h2)
    · rw [h2, zero_smul, add_zero]
      exact smul_ne_zero (fun h3 => hgh z h3 h2)
        (fderiv_circleEquation_ne_zero (hq.sub hA) (by positivity) h2)
  · refine Bool.injective_iff.2 fun h1 => ?_
    obtain ⟨z, hz⟩ := hJg.nonempty
    exact hgh z hz (h1.symm.subset hz)
  · have h1 : IsCircleOf (g ⁻¹' {0} ∪ h ⁻¹' {0}) (g ⁻¹' {0}) := ⟨hJg, subset_union_left, by
      rw [union_sdiff_cancel_left hdisj.le_bot]
      exact hJh.isCompact.isClosed⟩
    have h2 : IsCircleOf (g ⁻¹' {0} ∪ h ⁻¹' {0}) (h ⁻¹' {0}) := ⟨hJh, subset_union_right, by
      rw [union_sdiff_cancel_right hdisj.le_bot]
      exact hJg.isCompact.isClosed⟩
    rw [hgh0]
    refine ⟨fun hD => ?_, ?_⟩
    · obtain ⟨z, hz⟩ := hD.isJordanCurve.nonempty
      rcases hD.subset hz with h3 | h3
      · exact ⟨true, ((h1.eq_or_disjoint hD).resolve_right fun h4 => h4.le_bot ⟨h3, hz⟩)⟩
      · exact ⟨false, ((h2.eq_or_disjoint hD).resolve_right fun h4 => h4.le_bot ⟨h3, hz⟩)⟩
    · rintro ⟨_ | _, rfl⟩
      exacts [h2, h1]
  · have h1 : z.re ^ 2 ≤ (8 * m) ^ 2 ∧ |z.im| < 20 * m := by
      rcases mul_eq_zero.1 hz with h2 | h2
      · obtain ⟨h3, h4, h5⟩ := hg z h2
        exact ⟨by nlinarith, abs_lt.2 ⟨by linarith [hA0 z.re], by
          linarith [hAle one_le_two h3, hr2 z.re]⟩⟩
      · obtain ⟨h3, h4, h5⟩ := hh z h2
        exact ⟨h3, abs_lt.2 ⟨by linarith [hAle (k := 8) (by norm_num) h3], by
          linarith [hA0 z.re, hq2 z.re]⟩⟩
    exact ⟨(abs_le_of_sq_le_sq h1.1 (by positivity)).trans_lt (by linarith), h1.2⟩
  · have hx2 : z.re ^ 2 ≤ m ^ 2 := sq_le_sq.2 (hx.trans (le_abs_self m))
    have h1 : g z = (z.im - A z.re) * (z.im - A z.re - 2 * r z.re) := by
      have h2 := hr3 z.re (by nlinarith)
      change (z.im - (A z.re + r z.re)) ^ 2 + z.re ^ 2 - (2 * m) ^ 2 = _
      linear_combination h2
    have h2 : h z = (z.im + A z.re) * (z.im + A z.re - 2 * q z.re) := by
      have h2 := hq3 z.re (by nlinarith)
      change (z.im - (q z.re - A z.re)) ^ 2 + z.re ^ 2 - (8 * m) ^ 2 = _
      linear_combination h2
    have h3 : m ≤ r z.re := (abs_le_of_sq_le_sq' (by nlinarith [hr1 z.re]) (hr0 _).le).2
    have h4 : 7 * m ≤ q z.re := (abs_le_of_sq_le_sq' (by nlinarith [hq1 z.re]) (hq0 _).le).2
    have h5 := hAle (x := z.re) le_rfl (by rwa [one_mul])
    have h6 := abs_le.1 hy
    change g z * h z = 0 ↔ _
    rw [hA3, h1, h2, mul_eq_zero, mul_eq_zero, mul_eq_zero, sub_eq_zero, ← eq_neg_iff_add_eq_zero,
      or_iff_left (ne_of_lt (by linarith [hA0 z.re])), or_iff_left (ne_of_lt (by linarith))]
  · rcases mul_eq_zero.1 hz with h1 | h1
    · linarith [(hg z h1).2.1, hA0 z.re]
    · have h2 := (hh z h1).2.1
      have h3 : |z.im| ≤ A z.re := abs_le.2 ⟨h2, by linarith [hA0 z.re]⟩
      have h4 := sq_le_sq.2 (h3.trans (le_abs_self _))
      have h5 : 1 ≤ z.re * z.re + z.im * z.im := by
        rw [← Complex.normSq_apply, ← Complex.sq_norm]
        exact one_le_pow₀ hn
      exact h3.trans_eq (hA2 _ (by linarith [hA1 z.re]))
  · have h1 : (1 / √3 : ℝ) ^ 2 = 1 / 3 := by rw [div_pow, Real.sq_sqrt (by norm_num), one_pow]
    have h2 : 1 / √3 = A 0 := ((hA3 0 (1 / √3)).1 (by
      rw [h1, bend_of_ge (by norm_num)]
      norm_num)).resolve_right fun h2 => by linarith [hA0 0, show 0 < 1 / √3 by positivity]
    have h3 := hr3 0 (by nlinarith)
    have h4 := hq3 0 (by nlinarith)
    cases i
    · change ((-1 : ℝ) / √3 - (q 0 - A 0)) ^ 2 + 0 ^ 2 - (8 * m) ^ 2 = 0
      rw [← h2]
      linear_combination h4
    · change ((1 : ℝ) / √3 - (A 0 + r 0)) ^ 2 + 0 ^ 2 - (2 * m) ^ 2 = 0
      rw [h2]
      linear_combination h3

end FurtherProofs.SingularCube
