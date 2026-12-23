/-
The directions across a triple line, read in the plane from the direction of the first sheet.
-/
import Canon.Lemmas.HandleCalculus.LineField.SideGerm
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Directions across a triple line

The stereographic projection from the direction of the first sheet reads the directions across a
triple line in the plane; the other two sheets go to two real points `± a`.  For `σ = ± 1` the
coordinate about the graph of the first sheet and one side is then `w + σ a` up to a factor off the
closed negative axis, and positive at the two points and on the real axis far out.

## Main definitions

* `HandleCalculus.LineField.axisSideCoord`: the side coordinates at a triple line.
* `HandleCalculus.LineField.axisStereo`, `HandleCalculus.LineField.axisStereoInv`: the projection.
-/

noncomputable section

open Set

namespace HandleCalculus.LineField

/-- The side coordinate of sign `σ` at a triple line along the second axis. -/
def axisSideCoord (σ : ℝ) (q : Fin 4 → ℝ) : ℂ :=
  ⟨q 2 - σ * (2 * min 0 (q 0)), q 3⟩

/-- The point of the projection of the other sheets. -/
def wingRoot : ℝ :=
  (Real.sqrt 5 - 1) / 2

/-- The distance from the axis less the first coordinate. -/
def axisDen (q : Fin 4 → ℝ) : ℝ :=
  Real.sqrt (q 0 ^ 2 + q 2 ^ 2 + q 3 ^ 2) - q 0

/-- The projection of the directions across the line from that of the first sheet. -/
def axisStereo (q : Fin 4 → ℝ) : ℂ :=
  (axisDen q)⁻¹ • ⟨q 2, q 3⟩

/-- The direction over a point of the plane. -/
def axisStereoInv (w : ℂ) : Fin 4 → ℝ :=
  (Complex.normSq w + 1)⁻¹ • ![Complex.normSq w - 1, 0, 2 * w.re, 2 * w.im]

/-- The equation of the point of the other sheets. -/
theorem wingRoot_spec : 0 < wingRoot ∧ wingRoot < 1 ∧ wingRoot * (1 + wingRoot) = 1 := by
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have h1 : 1 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have h2 : Real.sqrt 5 < 3 := by nlinarith [Real.sqrt_nonneg 5]
  unfold wingRoot
  exact ⟨by linarith, by linarith, by nlinarith⟩

/-- The side coordinates are continuous. -/
theorem continuous_axisSideCoord (σ : ℝ) : Continuous (axisSideCoord σ) :=
  (Complex.equivRealProdCLM.symm.continuous.comp
    ((show Continuous fun q : Fin 4 → ℝ => q 2 - σ * (2 * min 0 (q 0)) by fun_prop).prodMk
      (continuous_apply (3 : Fin 4)))).congr fun q => by apply Complex.ext <;> simp [axisSideCoord]

/-- The side coordinates see a positive multiple of the part across the line as that multiple. -/
theorem axisSideCoord_of_crossPart {p q : Fin 4 → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : crossPart p = t • crossPart q) (σ : ℝ) : axisSideCoord σ p = t • axisSideCoord σ q := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [crossPart] at h0 h1 h2
  apply Complex.ext <;> simp [axisSideCoord, h0, h1, h2]
  rw [show min 0 (t * q 0) = t * min 0 (q 0) by rw [mul_min_of_nonneg _ _ ht, mul_zero]]
  ring

/-- Over the first sheet's half space the side coordinates agree. -/
theorem axisSideCoord_of_nonneg {q : Fin 4 → ℝ} (hq : 0 ≤ q 0) (σ : ℝ) :
    axisSideCoord σ q = ⟨q 2, q 3⟩ := by
  simp [axisSideCoord, min_eq_left hq]

/-- The projection is defined off the direction of the first sheet. -/
theorem axisDen_pos_iff {q : Fin 4 → ℝ} :
    0 < axisDen q ↔ ¬(axisSideCoord 1 q = 0 ∧ axisSideCoord (-1) q = 0) := by
  set N := Real.sqrt (q 0 ^ 2 + q 2 ^ 2 + q 3 ^ 2)
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hN : N * N = q 0 ^ 2 + q 2 ^ 2 + q 3 ^ 2 := Real.mul_self_sqrt (by positivity)
  have hd : axisDen q = N - q 0 := rfl
  constructor
  · rintro h ⟨e1, e2⟩
    simp [axisSideCoord, Complex.ext_iff] at e1 e2
    have h2 : q 2 = 0 := by linarith
    have h0 : 0 ≤ q 0 := by
      by_contra hlt
      rw [min_eq_right (not_le.1 hlt).le] at e1
      linarith
    have : N = q 0 := by nlinarith [e1.2, h2]
    linarith
  · intro h
    by_contra hle
    rw [hd] at hle
    have h0 : N ≤ q 0 := by linarith
    have hsq : q 2 ^ 2 + q 3 ^ 2 ≤ 0 := by nlinarith
    have h2 : q 2 = 0 := by nlinarith
    have h3 : q 3 = 0 := by nlinarith
    exact h ⟨by simp [axisSideCoord, h2, h3, hN0.trans h0, Complex.ext_iff],
      by simp [axisSideCoord, h2, h3, hN0.trans h0, Complex.ext_iff]⟩

/-- The projection is continuous where it is defined. -/
theorem continuousOn_axisStereo : ContinuousOn axisStereo {q | 0 < axisDen q} := by
  have hd : Continuous axisDen := by unfold axisDen; fun_prop
  exact (hd.continuousOn.inv₀ fun q hq => ne_of_gt hq).smul
    ((Complex.equivRealProdCLM.symm.continuous.comp ((continuous_apply (2 : Fin 4)).prodMk
      (continuous_apply (3 : Fin 4)))).congr fun q => by apply Complex.ext <;> simp).continuousOn

/-- The directions over the plane depend continuously on the point. -/
theorem continuous_axisStereoInv : Continuous axisStereoInv := by
  refine ((Complex.continuous_normSq.add continuous_const).inv₀ fun w => ?_).smul
    (continuous_pi fun i => ?_)
  · exact (show (0 : ℝ) < Complex.normSq w + 1 by linarith [Complex.normSq_nonneg w]).ne'
  · fin_cases i <;> simp <;> fun_prop

/-- The directions over the plane are bounded. -/
theorem norm_axisStereoInv_le (w : ℂ) : ‖axisStereoInv w‖ ≤ 1 := by
  have hn := Complex.normSq_apply w
  have h1 : 0 < Complex.normSq w + 1 := by linarith [Complex.normSq_nonneg w]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  rw [axisStereoInv, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (inv_pos.2 h1), inv_mul_le_iff₀ h1, mul_one]
  fin_cases i <;> simp <;> first
    | positivity
    | exact abs_le.2 ⟨by nlinarith [Complex.normSq_nonneg w], by linarith⟩
    | nlinarith [sq_abs w.re, sq_abs w.im, sq_nonneg (|w.re| - 1), sq_nonneg (|w.im| - 1)]

/-- The projection inverts the directions, up to positive multiples. -/
theorem axisStereo_of_crossPart {p : Fin 4 → ℝ} {w : ℂ} {t : ℝ} (ht : 0 < t)
    (h : crossPart p = t • crossPart (axisStereoInv w)) : axisStereo p = w := by
  set n := Complex.normSq w
  have hn : n = w.re * w.re + w.im * w.im := Complex.normSq_apply w
  have hpos : 0 < n + 1 := by linarith [Complex.normSq_nonneg w]
  set r := t * (n + 1)⁻¹
  have hr : 0 < r := mul_pos ht (inv_pos.2 hpos)
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [crossPart, axisStereoInv] at h0 h1 h2
  have e0 : p 0 = r * (n - 1) := by rw [h0]; ring
  have e2 : p 2 = r * (2 * w.re) := by rw [h1]; ring
  have e3 : p 3 = r * (2 * w.im) := by rw [h2]; ring
  have hden : axisDen p = 2 * r := by
    rw [axisDen, e0, e2, e3, show (r * (n - 1)) ^ 2 + (r * (2 * w.re)) ^ 2 + (r * (2 * w.im)) ^ 2 =
      (r * (n + 1)) ^ 2 by rw [hn]; ring, Real.sqrt_sq (mul_pos hr hpos).le]
    ring
  rw [axisStereo, hden, e2, e3]
  apply Complex.ext <;> simp <;> field_simp

/-- A point off the first sheet's direction is a positive multiple, across the line, of the
direction over its projection. -/
theorem exists_crossPart_eq {q : Fin 4 → ℝ} (hq : 0 < axisDen q) :
    ∃ t > (0 : ℝ), crossPart q = t • crossPart (axisStereoInv (axisStereo q)) := by
  set N := Real.sqrt (q 0 ^ 2 + q 2 ^ 2 + q 3 ^ 2)
  have hN : N * N = q 0 ^ 2 + q 2 ^ 2 + q 3 ^ 2 := Real.mul_self_sqrt (by positivity)
  have hD : axisDen q = N - q 0 := rfl
  set D := axisDen q
  have hn : Complex.normSq (axisStereo q) = (N + q 0) / D := by
    rw [axisStereo, Complex.normSq_apply]
    simp
    rw [show axisDen q = D from rfl]
    field_simp
    rw [hD]
    nlinarith [hN]
  refine ⟨N, ?_, ?_⟩
  · rcases (Real.sqrt_nonneg (q 0 ^ 2 + q 2 ^ 2 + q 3 ^ 2)).eq_or_lt with e | e
    · exfalso
      have h0 : q 0 = 0 := by
        have : N = 0 := e.symm
        nlinarith [hN, sq_nonneg (q 2), sq_nonneg (q 3)]
      rw [hD, h0, show N = 0 from e.symm] at hq
      simp at hq
    · exact e
  · have hs : (N + q 0) / D + 1 = 2 * N / D := by
      rw [div_add_one hq.ne', hD]; ring
    have hN' : N ≠ 0 := fun e => by
      have h0 : q 0 = 0 := by nlinarith [hN, sq_nonneg (q 2), sq_nonneg (q 3)]
      rw [hD, h0, e] at hq
      simp at hq
    ext i
    simp only [crossPart, axisStereoInv, hn, hs]
    fin_cases i <;> simp [axisStereo, show axisDen q = D from rfl] <;> field_simp
    rw [hD]; ring

variable {σ : ℝ} {w : ℂ}

/-- The side coordinate over a point of the plane. -/
theorem axisSideCoord_axisStereoInv (σ : ℝ) (w : ℂ) :
    axisSideCoord σ (axisStereoInv w) = ((Complex.normSq w + 1)⁻¹ : ℝ) •
      (⟨2 * w.re + σ * (2 * max 0 (1 - Complex.normSq w)), 2 * w.im⟩ : ℂ) := by
  have hi : 0 ≤ (Complex.normSq w + 1)⁻¹ := inv_nonneg.2 (by linarith [Complex.normSq_nonneg w])
  apply Complex.ext <;>
    simp [axisSideCoord, axisStereoInv, Complex.smul_re, Complex.smul_im, -Complex.real_smul]
  rw [show min 0 ((Complex.normSq w + 1)⁻¹ * (Complex.normSq w - 1)) =
    (Complex.normSq w + 1)⁻¹ * min 0 (Complex.normSq w - 1) by
      rw [mul_min_of_nonneg _ _ hi, mul_zero],
    show min 0 (Complex.normSq w - 1) = -max 0 (1 - Complex.normSq w) by
      rw [← min_neg_neg]; simp]
  ring

/-- The side coordinate of sign `σ` vanishes over `- σ a` alone, and is elsewhere `w + σ a` up to
a factor off the closed negative axis. -/
theorem axisSideCoord_div_mem_slitPlane (hσ : σ = 1 ∨ σ = -1) :
    axisSideCoord σ (axisStereoInv (-σ * wingRoot : ℝ)) = 0 ∧
      (w ≠ (-σ * wingRoot : ℝ) →
        axisSideCoord σ (axisStereoInv w) / (w + σ * wingRoot) ∈ Complex.slitPlane) := by
  obtain ⟨ha0, ha1, ha⟩ := wingRoot_spec
  set a := wingRoot
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  constructor
  · rw [axisSideCoord_axisStereoInv]
    have hn : Complex.normSq ((-σ * a : ℝ) : ℂ) = a * a := by
      rw [Complex.normSq_ofReal]
      linear_combination a * a * hσσ
    rw [hn, max_eq_right (by nlinarith)]
    apply Complex.ext <;> simp
    refine Or.inr ?_
    linear_combination (-2 * σ) * ha
  · intro hw
    rw [axisSideCoord_axisStereoInv]
    set n := Complex.normSq w
    have hn : n = w.re * w.re + w.im * w.im := Complex.normSq_apply w
    set M := max 0 (1 - n)
    have hn1 : 0 < n + 1 := by linarith [Complex.normSq_nonneg w]
    set d : ℂ := w + σ * a
    have hd : d ≠ 0 := fun e => hw (by
      have e' : w = -((σ : ℂ) * a) := by linear_combination e
      rw [e']; push_cast; ring)
    have hd2 : 0 < Complex.normSq d := Complex.normSq_pos.2 hd
    rw [Complex.mem_slitPlane_iff]
    simp only [Complex.div_re, Complex.div_im, Complex.smul_re, Complex.smul_im, smul_eq_mul, d,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    by_cases him : w.im = 0
    · left
      rw [him]
      simp only [mul_zero, zero_div, add_zero]
      refine div_pos ?_ hd2
      rw [mul_assoc]
      refine mul_pos (inv_pos.2 hn1) ?_
      obtain ⟨t, ht⟩ : ∃ t, t = σ * w.re := ⟨_, rfl⟩
      have hre : w.re = σ * t := by rw [ht, ← mul_assoc, hσσ, one_mul]
      have hnt : n = t * t := by rw [hn, him, hre]; linear_combination t * t * hσσ
      have hta : t + a ≠ 0 := fun e => hw (by
        apply Complex.ext
        · simp [hre]; linear_combination σ * e
        · simp [him])
      rw [hre, show (2 * (σ * t) + σ * (2 * M)) * (σ * t + σ * a) = 2 * ((t + M) * (t + a)) by
        linear_combination 2 * (t + M) * (t + a) * hσσ]
      refine mul_pos two_pos ?_
      rcases le_total 1 n with h1 | h1
      · rw [show M = 0 from max_eq_left (by linarith), add_zero]
        rcases le_total 0 t with h2 | h2
        · have : 1 ≤ t := by nlinarith
          nlinarith
        · have : t ≤ -1 := by nlinarith
          nlinarith
      · rw [show M = 1 - n from max_eq_right (by linarith), hnt,
          show (t + (1 - t * t)) * (t + a) = (t + a) ^ 2 * (1 + a - t) by
            linear_combination -(t + a) * ha]
        refine mul_pos (by positivity) ?_
        nlinarith
    · by_cases hM : M = a
      · left
        rw [hM, ← add_div]
        refine div_pos ?_ hd2
        have h2 : 0 < 2 * (w.re + σ * a) ^ 2 + 2 * w.im ^ 2 := by positivity
        nlinarith [mul_pos (inv_pos.2 hn1) h2]
      · right
        rw [← sub_div]
        refine div_ne_zero ?_ hd2.ne'
        intro e
        have : (n + 1)⁻¹ * (2 * w.im * σ) * (a - M) = 0 := by linear_combination e
        simp [hn1.ne', him, show σ ≠ 0 by rintro rfl; norm_num at hσσ, sub_eq_zero,
          Ne.symm hM] at this

/-- Far out the factor has positive real part. -/
theorem axisSideCoord_div_re_pos (hσ : σ = 1 ∨ σ = -1) (hw : 1 < ‖w‖) :
    0 < (axisSideCoord σ (axisStereoInv w) / (w + σ * wingRoot)).re := by
  obtain ⟨ha0, ha1, -⟩ := wingRoot_spec
  have hn : Complex.normSq w = ‖w‖ ^ 2 := Complex.normSq_eq_norm_sq w
  have hn1 : 1 < Complex.normSq w := by rw [hn]; nlinarith
  rw [axisSideCoord_axisStereoInv, max_eq_left (by linarith)]
  set n := Complex.normSq w
  simp only [Complex.div_re, Complex.smul_re, Complex.smul_im, smul_eq_mul, mul_zero, add_zero,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, ← add_div]
  have hd : w + σ * wingRoot ≠ 0 := fun e => by
    have e' : w = -((σ : ℂ) * wingRoot) := by linear_combination e
    rcases hσ with rfl | rfl <;> simp [e', abs_of_pos ha0] at hw <;> linarith
  refine div_pos ?_ (Complex.normSq_pos.2 hd)
  have hs : -‖w‖ ≤ σ * w.re := by
    rcases hσ with rfl | rfl <;>
      linarith [(abs_le.1 (Complex.abs_re_le_norm w)).1, (abs_le.1 (Complex.abs_re_le_norm w)).2]
  have e : n = w.re * w.re + w.im * w.im := Complex.normSq_apply w
  have h : 0 < n + σ * w.re * wingRoot := by
    nlinarith [mul_le_mul_of_nonneg_left hs ha0.le]
  nlinarith [mul_pos (inv_pos.2 (show (0 : ℝ) < n + 1 by linarith)) h]

/-- The directions over nonzero real points, in coordinates. -/
theorem axisStereoInv_ofReal (R : ℝ) :
    axisStereoInv (R : ℂ) = ![(R * R - 1) / (R * R + 1), 0, 2 * R / (R * R + 1), 0] := by
  ext i
  fin_cases i <;> simp [axisStereoInv, div_eq_inv_mul]

/-- Far out on the real axis the directions approach that of the first sheet. -/
theorem tendsto_axisStereoInv_atTop :
    Filter.Tendsto (fun R : ℝ => axisStereoInv (R : ℂ)) Filter.atTop (nhds ![1, 0, 0, 0]) := by
  have h : Continuous fun u : ℝ =>
      (![(1 - u * u) / (1 + u * u), 0, 2 * u / (1 + u * u), 0] : Fin 4 → ℝ) := by
    refine continuous_pi fun i => ?_
    have hne : ∀ u : ℝ, 1 + u * u ≠ 0 := fun u => (by nlinarith : (0 : ℝ) < 1 + u * u).ne'
    fin_cases i <;> simp <;> first
      | exact continuous_const
      | exact (by fun_prop : Continuous _).div (by fun_prop) hne
  have h0 := (h.tendsto' 0 ![1, 0, 0, 0] (by simp)).comp tendsto_inv_atTop_zero
  refine h0.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
  rw [Function.comp_apply, axisStereoInv_ofReal]
  ext i
  fin_cases i <;> simp <;> field_simp

end HandleCalculus.LineField

end
