/-
A map of the plane which makes the three holes of a cut cylinder equidistant.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.HoleRoots
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Three equidistant holes

The cut cylinder has holes at the heights `-2 δ`, `0` and `2 π - 2 δ`.  A fractional linear map of
the plane of the heights and times puts them at `-1 / 4`, `0` and `1 / 4` in the unit disc.

## Main definitions

* `FurtherProofs.PropertyP.cutDisc`, `FurtherProofs.PropertyP.cutDiscInverse`: the map and its
  inverse.

## Main results

* `FurtherProofs.PropertyP.norm_cutDisc_lt`: its values are in the disc.
* `FurtherProofs.PropertyP.isSquareTimes_cutDisc`: the functions which vanish at the holes.
-/

open Set
open scoped ComplexConjugate

noncomputable section

namespace FurtherProofs.PropertyP

variable {δ : ℝ} {z : ℂ}

/-- The denominator of the map. -/
def cutDenominator (δ : ℝ) (z : ℂ) : ℂ := 4 * δ * (Real.pi - δ) + (Real.pi - 2 * δ) * z

/-- The fractional linear map which maps the points `-2 δ`, `0` and `2 π - 2 δ` to `-1 / 4`, `0` and
`1 / 4`. -/
def cutDisc (δ : ℝ) (z : ℂ) : ℂ := Real.pi / 4 * z / cutDenominator δ z

theorem re_cutDenominator (δ : ℝ) (z : ℂ) :
    (cutDenominator δ z).re = 4 * δ * (Real.pi - δ) + (Real.pi - 2 * δ) * z.re := by
  simp [cutDenominator]

theorem im_cutDenominator (δ : ℝ) (z : ℂ) :
    (cutDenominator δ z).im = (Real.pi - 2 * δ) * z.im := by
  simp [cutDenominator]

theorem conj_cutDisc (δ : ℝ) (z : ℂ) : conj (cutDisc δ z) = cutDisc δ (conj z) := by
  simp [cutDisc, cutDenominator, map_ofNat]

theorem hasDerivAt_cutDisc (h0 : cutDenominator δ z ≠ 0) :
    HasDerivAt (cutDisc δ) (Real.pi * δ * (Real.pi - δ) / cutDenominator δ z ^ 2) z := by
  have h1 : HasDerivAt (cutDenominator δ) (Real.pi - 2 * δ) z :=
    (((hasDerivAt_id z).const_mul (Real.pi - 2 * δ : ℂ)).const_add
      (4 * δ * (Real.pi - δ) : ℂ)).congr_deriv (mul_one _)
  refine (((hasDerivAt_id z).const_mul (Real.pi / 4 : ℂ)).div h1 h0).congr_deriv ?_
  rw [cutDenominator]
  simp only [id]
  ring

/-- The inverse of `cutDisc`. -/
def cutDiscInverse (δ : ℝ) (u : ℂ) : ℂ :=
  4 * δ * (Real.pi - δ) * u / (Real.pi / 4 - (Real.pi - 2 * δ) * u)

theorem sub_cutDisc (h0 : cutDenominator δ z ≠ 0) : Real.pi / 4 - (Real.pi - 2 * δ) * cutDisc δ z =
    Real.pi * δ * (Real.pi - δ) / cutDenominator δ z := by
  rw [cutDisc, eq_div_iff h0, sub_mul, mul_assoc, div_mul_cancel₀ _ h0, cutDenominator]
  ring

section Inverse

variable (hδ : δ ∈ Ioo (0 : ℝ) 1)

include hδ

theorem pi_sub_ne_zero : (Real.pi - δ : ℂ) ≠ 0 := by
  exact_mod_cast (show (Real.pi - δ : ℝ) ≠ 0 by linarith [hδ.2, Real.pi_gt_three])

theorem cutDiscInverse_cutDisc (h0 : cutDenominator δ z ≠ 0) :
    cutDiscInverse δ (cutDisc δ z) = z := by
  have h1 : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.1.ne'
  have h2 := pi_sub_ne_zero hδ
  have h3 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [cutDiscInverse, sub_cutDisc h0, cutDisc]
  field_simp

theorem exists_hasStrictDerivAt_cutDiscInverse (h0 : cutDenominator δ z ≠ 0) :
    ∃ w, w ≠ 0 ∧ HasStrictDerivAt (cutDiscInverse δ) w (cutDisc δ z) := by
  have h1 : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.1.ne'
  have h2 := pi_sub_ne_zero hδ
  have h3 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h4 : Real.pi / 4 - (Real.pi - 2 * δ) * cutDisc δ z ≠ 0 := by
    rw [sub_cutDisc h0]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero h3 h1) h2) h0
  have h5 := ((hasStrictDerivAt_id (cutDisc δ z)).const_mul (4 * δ * (Real.pi - δ) : ℂ)).div
    (((hasStrictDerivAt_id (cutDisc δ z)).const_mul (Real.pi - 2 * δ : ℂ)).const_sub
      (Real.pi / 4 : ℂ)) h4
  refine ⟨_, div_ne_zero (fun h6 => mul_ne_zero (mul_ne_zero h3 h1) h2 ?_) (pow_ne_zero 2 h4), h5⟩
  rw [← h6, id]
  ring

end Inverse

/-- The map preserves the sides of the real line. -/
theorem im_cutDisc (δ : ℝ) (z : ℂ) : (cutDisc δ z).im =
    Real.pi * δ * (Real.pi - δ) * z.im / Complex.normSq (cutDenominator δ z) := by
  have h1 : (Real.pi / 4 * z : ℂ) = (Real.pi / 4 : ℝ) * z := by push_cast; rfl
  rw [cutDisc, h1, Complex.div_im, Complex.im_ofReal_mul, Complex.re_ofReal_mul, re_cutDenominator,
    im_cutDenominator]
  ring

variable (hδ : δ ∈ Ioo (0 : ℝ) 1) (hz : -(3 * δ) < z.re)

include hδ hz

theorem abs_re_lt_cutDenominator : Real.pi / 4 * |z.re| < (cutDenominator δ z).re := by
  have hπ := Real.pi_gt_three
  have h1 := hδ.1
  have h2 := hδ.2
  rw [re_cutDenominator]
  rcases le_total 0 z.re with h3 | h3
  · rw [abs_of_nonneg h3]
    have h4 := mul_pos h1 (show 0 < Real.pi - δ by linarith)
    nlinarith
  · rw [abs_of_nonpos h3]
    nlinarith

theorem cutDenominator_ne_zero : cutDenominator δ z ≠ 0 := fun h => by
  have h1 := abs_re_lt_cutDenominator hδ hz
  rw [h, Complex.zero_re] at h1
  exact h1.not_ge (by positivity)

/-- The values are in the unit disc. -/
theorem norm_cutDisc_lt : ‖cutDisc δ z‖ < 1 := by
  have hπ := Real.pi_gt_three
  have h1 := abs_re_lt_cutDenominator hδ hz
  have h2 : Real.pi / 4 * |z.im| ≤ |(cutDenominator δ z).im| := by
    rw [im_cutDenominator, abs_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_abs_self _)) (abs_nonneg _)
    linarith [hδ.2]
  rw [cutDisc, norm_div, div_lt_one (norm_pos_iff.2 (cutDenominator_ne_zero hδ hz))]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, map_mul, Complex.normSq_apply z,
    Complex.normSq_apply (cutDenominator δ z)]
  have h3 : Complex.normSq (Real.pi / 4) = (Real.pi / 4) ^ 2 := by
    rw [show (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.normSq_ofReal,
      sq]
  have h4 := mul_self_lt_mul_self (by positivity) h1
  have h5 := mul_self_le_mul_self (by positivity) h2
  rw [abs_mul_abs_self, mul_mul_mul_comm, abs_mul_abs_self] at h5
  rw [mul_mul_mul_comm, abs_mul_abs_self] at h4
  rw [h3]
  nlinarith

omit hδ hz in
/-- The values at the holes. -/
theorem prod_cutDisc_sub (h0 : cutDenominator δ z ≠ 0) :
    ∏ i, (cutDisc δ z - (![-1 / 4, 0, 1 / 4] i : ℝ)) = Real.pi * δ * (Real.pi - δ) / 16 *
      (z * ((z + 2 * δ) * (z + 2 * δ - 2 * Real.pi))) / cutDenominator δ z ^ 3 := by
  rw [Fin.prod_univ_three, cutDisc]
  simp only [Matrix.cons_val]
  push_cast
  field_simp
  rw [cutDenominator]
  ring

omit hδ hz in
/-- **The functions which vanish at the holes** of the cut cylinder and in the disc. -/
theorem isSquareTimes_cutDisc {W : Type*} [TopologicalSpace W] {U : Set W} {t x : W → ℝ}
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (ht : ContinuousOn t U) (hx : ContinuousOn x U)
    (hxδ : ∀ w ∈ U, x w ∈ Ioo (-(3 * δ)) (2 * Real.pi - δ))
    (h0 : ∀ w ∈ U, t w = 0 → x w ≠ -(2 * δ) ∧ x w ≠ 0 ∧ x w ≠ 2 * Real.pi - 2 * δ) :
    IsSquareTimes U (fun w => ((1 - t w) - (1 + t w) * Complex.exp (x w * Complex.I)) *
      ((1 - t w) - (1 + t w) * Complex.exp ((x w + 2 * δ : ℝ) * Complex.I)))
      fun w => ∏ i, (cutDisc δ (x w - t w * Complex.I) - (![-1 / 4, 0, 1 / 4] i : ℝ)) := by
  have hπ := Real.pi_gt_three
  have hδ1 := hδ.1
  have hδ2 := hδ.2
  let z : W → ℂ := fun w => x w - t w * Complex.I
  have hz : ∀ w ∈ U, -(3 * δ) < (z w).re := fun w hw => by simpa [z] using (hxδ w hw).1
  have hzc : ContinuousOn z U := (Complex.continuous_ofReal.comp_continuousOn hx).sub
    ((Complex.continuous_ofReal.comp_continuousOn ht).mul continuousOn_const)
  have hu : ContinuousOn (fun w => cutDenominator δ (z w)) U :=
    continuousOn_const.add (continuousOn_const.mul hzc)
  have hu0 : ∀ w ∈ U, cutDenominator δ (z w) ≠ 0 := fun w hw =>
    cutDenominator_ne_zero hδ (hz w hw)
  have h1 : IsSquareTimes U (fun w => (1 - t w) - (1 + t w) * Complex.exp (x w * Complex.I))
      fun w => (⟨t w, x w⟩ : ℂ) := by
    refine (isSquareTimes_line ht hx ht hx (fun w hw => abs_lt.2 ⟨?_, ?_⟩) fun w hw => ?_).symm
    · linarith [(hxδ w hw).1]
    · linarith [(hxδ w hw).2]
    · rcases eq_or_ne (x w) 0 with h1 | h1
      · exact Or.inr ⟨h1, h1, mul_self_pos.2 fun h2 => (h0 w hw h2).2.1 h1⟩
      · exact Or.inl (mul_self_pos.2 h1)
  have hx₀ : ContinuousOn (fun w => x w + 2 * δ) U := hx.add continuousOn_const
  have h2 := isSquareTimes_two_lines ht hx₀ (fun w hw => ⟨by linarith [(hxδ w hw).1],
    by linarith [(hxδ w hw).2]⟩) fun w hw h2 => ⟨fun h3 => (h0 w hw h2).1 (by linarith),
      fun h3 => (h0 w hw h2).2.2 (by linarith)⟩
  have h3 : IsSquareTimes U (fun _ => 1) fun w => cutDenominator δ (z w) := by
    refine .of_slitPlane continuousOn_const hu fun w hw => ?_
    rw [div_one, Complex.mem_slitPlane_iff]
    exact Or.inl ((show 0 ≤ Real.pi / 4 * |(z w).re| by positivity).trans_lt
      (abs_re_lt_cutDenominator hδ (hz w hw)))
  let F : W → ℂ := fun w => ⟨t w, x w⟩ * (⟨t w, x w + 2 * δ⟩ * ⟨t w, x w + 2 * δ - 2 * Real.pi⟩) *
    cutDenominator δ (z w)
  let k : ℂ := Real.pi * δ * (Real.pi - δ) / 16 * Complex.I
  have hk : k ≠ 0 := by
    have h4 : (Real.pi - δ : ℂ) ≠ 0 := by exact_mod_cast (show (Real.pi - δ : ℝ) ≠ 0 by linarith)
    have h5 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h6 : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ1.ne'
    simp [k, h4, h5, h6]
  have h4 : IsSquareTimes U (fun w => k * F w)
      fun w => ∏ i, (cutDisc δ (z w) - (![-1 / 4, 0, 1 / 4] i : ℝ)) := by
    have hu2 : ∀ w ∈ U, cutDenominator δ (z w) ^ 2 ≠ 0 := fun w hw => pow_ne_zero 2 (hu0 w hw)
    have hu3 : ContinuousOn (fun w => cutDenominator δ (z w) ^ 2) U := hu.pow 2
    refine ⟨fun w => (cutDenominator δ (z w) ^ 2)⁻¹, hu3.inv₀ hu2, fun w hw =>
      ⟨inv_ne_zero (hu2 w hw), ?_⟩⟩
    have h5 : ∀ y : ℝ, (⟨t w, y⟩ : ℂ) = Complex.I * (y - t w * Complex.I) := fun y => by
      apply Complex.ext <;> simp
    have h6 : F w = -Complex.I * (z w * ((z w + 2 * δ) * (z w + 2 * δ - 2 * Real.pi))) *
        cutDenominator δ (z w) := by
      have h7 : (x w : ℂ) + 2 * δ - t w * Complex.I = z w + 2 * δ := by simp only [z]; ring
      have h8 : (x w : ℂ) + 2 * δ - 2 * Real.pi - t w * Complex.I =
          z w + 2 * δ - 2 * Real.pi := by simp only [z]; ring
      simp only [F, h5]
      push_cast
      rw [h7, h8, show (x w : ℂ) - t w * Complex.I = z w from rfl]
      linear_combination Complex.I * z w * (z w + 2 * δ) * (z w + 2 * δ - 2 * Real.pi) *
        cutDenominator δ (z w) * Complex.I_sq
    have h7 := hu0 w hw
    beta_reduce
    rw [prod_cutDisc_sub h7, h6]
    have h8 : ∀ p q u : ℂ, u ≠ 0 →
        p * q / u ^ 3 = (u ^ 2)⁻¹ ^ 2 * (p * Complex.I * (-Complex.I * q * u)) := fun p q u hu => by
      field_simp
      linear_combination p * q * Complex.I_sq
    exact h8 _ _ _ h7
  obtain ⟨r, hr, h⟩ := ((h1.mul h2).mul h3).trans ((IsSquareTimes.const_mul U F hk).trans h4)
  refine ⟨r, hr, fun w hw => ⟨(h w hw).1, (h w hw).2.trans ?_⟩⟩
  simp only [mul_one]

end FurtherProofs.PropertyP
