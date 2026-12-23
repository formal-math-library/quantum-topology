/-
The charts at the points of the picture of the diagonal piece.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Picture.Crossings
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Charts of the picture

The chart at a point meets the curves of the picture in the real and the imaginary axis, it is
injective on the torus, and a homotopy through such charts joins it to the chart at the crossing of
the axes.  In the coordinates along a curve through the point it is, up to a shear, a scaling.

## Main results

* `FloerTheory.BorderedUniqueness.chartMap_mem_curveLine_iff`: the curves in a chart.
* `FloerTheory.BorderedUniqueness.exists_chartFamily`: all charts turn alike.
* `FloerTheory.BorderedUniqueness.exists_curveCoord_chartMap`: the chart along a curve.
-/

open Set Metric BorderedFloer BorderedFloer.CurvePairing FloerTheory.DiagonalPiece

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The displacement in a chart before the shears. -/
def chartVector (P : PicturePoint) (z : ℂ) : ℝ × ℝ :=
  pointScale P • (z.re • pointVector P false + z.im • pointVector P true)

theorem chartMap_of_ne {P : PicturePoint} (hP : P ≠ Sum.inr 0) (z : ℂ) :
    chartMap P z = chartMap P 0 + chartVector P z := by
  simp [chartMap, chartVector, hP]

theorem chartMap_inr_zero (z : ℂ) :
    chartMap (Sum.inr 0) z = shears 0 (chartVector (Sum.inr 0) z) := by
  simp [chartMap, chartVector]

/-- The centre and the displacement of a chart at a crossing of the piece. -/
theorem chartMap_inl (i : Fin 8) (z : ℂ) :
    chartMap (Sum.inl (pathIndex.symm i)) z =
      (((![(0, 27 / 50), (25 / 56, 0), (0, 61 / 100), (7 / 20, 0), (0, 9 / 20), (0, 133 / 200),
        (219 / 700, 0), (0, 13721 / 20600)] : Fin 8 → ℝ × ℝ) i) +
      (1 / 100000 : ℝ) • (z.re • ((![(-5 / 4, 1), (-1, -42 / 5), (-1, 0), (0, -1), (1, 0), (-5, -1),
        (1, -21 / 2), (-103 / 2, -21 / 2)] : Fin 8 → ℝ × ℝ) i) +
        z.im • ((![(0, 1), (-1, 0), (0, 1), (-1, 0), (0, -1), (0, 1), (-1, 0), (0, 1)] :
          Fin 8 → ℝ × ℝ) i))) := by
  rw [chartMap_of_ne (by simp), chartMap_zero]
  fin_cases i <;>
    simp [chartVector, pointPosition, pointScale, pointVector]

theorem chartMap_inr_zero_eq (z : ℂ) : chartMap (Sum.inr 0) z =
    shears 0 (-(z.im / 100000), -(z.re / 100000)) := by
  rw [chartMap_inr_zero]
  simp [chartVector, pointScale, pointVector, div_eq_inv_mul]

theorem chartMap_inr_one (z : ℂ) : chartMap (Sum.inr 1) z = (-(z.im / 4), -(z.re / 4)) := by
  rw [chartMap_of_ne (by simp), chartMap_zero]
  simp [chartVector, pointPosition, pointScale, pointVector, div_eq_inv_mul]

theorem shears_zero_apply (x : ℝ × ℝ) :
    shears 0 x = (x.1 + sideways (x.2 + upright x.1), x.2 + upright x.1) := by
  simp [shears, shearSnd, shearFst]

theorem curveCoord_zero (x : ℝ × ℝ) : curveCoord 0 x = (x.2 + sideways x.1, x.1) :=
  rfl

theorem curveCoord_one (x : ℝ × ℝ) :
    curveCoord 1 x = (x.1 + sideways (x.2 + upright x.1), x.2 + upright x.1) :=
  shears_zero_apply x

theorem abs_re_im_lt_one {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    -1 < z.re ∧ z.re < 1 ∧ -1 < z.im ∧ z.im < 1 := by
  rw [mem_ball_zero_iff] at hz
  have h1 := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hz)
  have h2 := abs_lt.1 ((Complex.abs_im_le_norm z).trans_lt hz)
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- The chart is continuous. -/
theorem continuous_chartMap (P : PicturePoint) : Continuous (chartMap P) := by
  have hw : Continuous (chartVector P) := by
    unfold chartVector
    fun_prop
  by_cases hP : P = Sum.inr 0
  · subst hP
    exact ((shears 0).continuous.comp hw).congr fun z => (chartMap_inr_zero z).symm
  · exact (continuous_const.add hw).congr fun z => (chartMap_of_ne hP z).symm

theorem exists_int_iff_eq {x : ℝ} (c : ℤ) (h1 : c - 1 < x) (h2 : x < c + 1) :
    (∃ n : ℤ, x = n) ↔ x = c := by
  refine ⟨fun ⟨n, hn⟩ => ?_, fun h => ⟨c, h⟩⟩
  subst hn
  have : c - 1 < n ∧ n < c + 1 := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  exact_mod_cast (by omega : n = c)

theorem not_exists_int {x : ℝ} (c : ℤ) (h1 : c < x) (h2 : x < c + 1) : ¬∃ n : ℤ, x = n := by
  rintro ⟨n, rfl⟩
  have : c < n ∧ n < c + 1 := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  omega

theorem chartMap_inl_0_mem_curveLine_iff {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (κ : Fin 4) :
    chartMap (Sum.inl (pathIndex.symm 0)) z ∈ curveLine κ ↔
      (κ = 0 ∧ z.im = 0) ∨ (κ = 2 ∧ z.re = 0) := by
  obtain ⟨r1, r2, i1, i2⟩ := abs_re_im_lt_one hz
  rw [chartMap_inl]
  generalize hx : (_ : ℝ × ℝ) + (1 / 100000 : ℝ) • (_ : ℝ × ℝ) = x
  obtain ⟨hx1, hx2⟩ := Prod.ext_iff.1 hx
  simp at hx1 hx2
  have e1 : x.1 = -(5 / 4) * ((1 / 100000) * z.re) := by linarith
  have e2 : x.2 = 27 / 50 + (1 / 100000) * (z.re + z.im) := by linarith
  have hg : sideways x.2 = -(5 / 4) * ((1 / 100000) * (z.re + z.im)) := by
    rw [sideways_descending ⟨by linarith, by linarith⟩, e2]
    ring
  have hf := abs_le.1 (abs_upright_add_le (t := x.1 - (-(5 / 4) * ((1 / 100000) * (z.re + z.im))))
      (abs_le.2 ⟨by linarith, by linarith⟩))
  have hu : |x.1 - (-(5 / 4) * ((1 / 100000) * (z.re + z.im)))| ≤ 1 / 10000 :=
      abs_le.2 ⟨by linarith, by linarith⟩
  have h0 : x ∈ curveLine 0 ↔ z.im = 0 := by
    rw [mem_curveLine_zero, hg, exists_int_iff_eq 0 (by push_cast; linarith)
        (by push_cast; linarith)]
    push_cast
    constructor <;> intro h <;> linarith
  have h1 : x ∉ curveLine 1 := by
    rw [mem_curveLine_one, hg]
    exact not_exists_int (0) (by push_cast; linarith) (by push_cast; linarith)
  have h2 : x ∈ curveLine 2 ↔ z.re = 0 := by
    rw [mem_curveLine_two, exists_int_iff_eq 0 (by push_cast; linarith) (by push_cast; linarith)]
    push_cast
    constructor <;> intro h <;> linarith
  have h3 : x ∉ curveLine 3 := by
    rw [mem_curveLine_three]
    exact not_exists_int (0) (by push_cast; linarith) (by push_cast; linarith)
  fin_cases κ <;> simp [h0, h1, h2, h3]

theorem chartMap_inl_1_mem_curveLine_iff {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (κ : Fin 4) :
    chartMap (Sum.inl (pathIndex.symm 1)) z ∈ curveLine κ ↔
      (κ = 1 ∧ z.im = 0) ∨ (κ = 3 ∧ z.re = 0) := by
  obtain ⟨r1, r2, i1, i2⟩ := abs_re_im_lt_one hz
  rw [chartMap_inl]
  generalize hx : (_ : ℝ × ℝ) + (1 / 100000 : ℝ) • (_ : ℝ × ℝ) = x
  obtain ⟨hx1, hx2⟩ := Prod.ext_iff.1 hx
  simp at hx1 hx2
  have e1 : x.1 = 25 / 56 - (1 / 100000) * (z.re + z.im) := by linarith
  have e2 : x.2 = -(42 / 5) * ((1 / 100000) * z.re) := by linarith
  have hg : sideways x.2 = 7 / 20 := sideways_middle ⟨by linarith, by linarith⟩
  have hf : upright (x.1 - (7 / 20)) = 42 / 5 * (x.1 - (7 / 20) - 1 / 20) - 39 / 100 := by
    exact upright_rising ⟨by linarith, by linarith⟩
  have h0 : x ∉ curveLine 0 := by
    rw [mem_curveLine_zero, hg]
    exact not_exists_int (0) (by push_cast; linarith) (by push_cast; linarith)
  have h1 : x ∈ curveLine 1 ↔ z.im = 0 := by
    rw [mem_curveLine_one, hg, exists_int_iff_eq 0 (by push_cast; linarith)
        (by push_cast; linarith)]
    push_cast
    constructor <;> intro h <;> linarith
  have h2 : x ∉ curveLine 2 := by
    rw [mem_curveLine_two]
    exact not_exists_int (0) (by push_cast; linarith) (by push_cast; linarith)
  have h3 : x ∈ curveLine 3 ↔ z.re = 0 := by
    rw [mem_curveLine_three, exists_int_iff_eq 0 (by push_cast; linarith) (by push_cast; linarith)]
    push_cast
    constructor <;> intro h <;> linarith
  fin_cases κ <;> simp [h0, h1, h2, h3]

theorem chartMap_inl_2_mem_curveLine_iff {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (κ : Fin 4) :
    chartMap (Sum.inl (pathIndex.symm 2)) z ∈ curveLine κ ↔
      (κ = 1 ∧ z.im = 0) ∨ (κ = 2 ∧ z.re = 0) := by
  obtain ⟨r1, r2, i1, i2⟩ := abs_re_im_lt_one hz
  rw [chartMap_inl]
  generalize hx : (_ : ℝ × ℝ) + (1 / 100000 : ℝ) • (_ : ℝ × ℝ) = x
  obtain ⟨hx1, hx2⟩ := Prod.ext_iff.1 hx
  simp at hx1 hx2
  have e1 : x.1 = -((1 / 100000) * z.re) := by linarith
  have e2 : x.2 = 61 / 100 + (1 / 100000) * z.im := by linarith
  have hg : sideways x.2 = -(1 / 40) := by
    rw [← sideways_sub_int x.2 1]
    exact sideways_low ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hf : upright (x.1 - (-(1 / 40))) = -(39 / 100) := by
    exact upright_low ⟨by linarith, by linarith⟩
  have h0 : x ∉ curveLine 0 := by
    rw [mem_curveLine_zero, hg]
    exact not_exists_int (0) (by push_cast; linarith) (by push_cast; linarith)
  have h1 : x ∈ curveLine 1 ↔ z.im = 0 := by
    rw [mem_curveLine_one, hg, exists_int_iff_eq 1 (by push_cast; linarith)
        (by push_cast; linarith)]
    push_cast
    constructor <;> intro h <;> linarith
  have h2 : x ∈ curveLine 2 ↔ z.re = 0 := by
    rw [mem_curveLine_two, exists_int_iff_eq 0 (by push_cast; linarith) (by push_cast; linarith)]
    push_cast
    constructor <;> intro h <;> linarith
  have h3 : x ∉ curveLine 3 := by
    rw [mem_curveLine_three]
    exact not_exists_int (0) (by push_cast; linarith) (by push_cast; linarith)
  fin_cases κ <;> simp [h0, h1, h2, h3]

theorem chartMap_inl_3_mem_curveLine_iff {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (κ : Fin 4) :
    chartMap (Sum.inl (pathIndex.symm 3)) z ∈ curveLine κ ↔
      (κ = 0 ∧ z.im = 0) ∨ (κ = 3 ∧ z.re = 0) := by
  obtain ⟨r1, r2, i1, i2⟩ := abs_re_im_lt_one hz
  rw [chartMap_inl]
  generalize hx : (_ : ℝ × ℝ) + (1 / 100000 : ℝ) • (_ : ℝ × ℝ) = x
  obtain ⟨hx1, hx2⟩ := Prod.ext_iff.1 hx
  simp at hx1 hx2
  have e1 : x.1 = 7 / 20 - (1 / 100000) * z.im := by linarith
  have e2 : x.2 = -((1 / 100000) * z.re) := by linarith
  have hg : sideways x.2 = 7 / 20 := sideways_middle ⟨by linarith, by linarith⟩
  have hf := abs_le.1 (abs_upright_add_le (t := x.1 - (7 / 20)) (abs_le.2 ⟨by linarith,
      by linarith⟩))
  have hu : |x.1 - (7 / 20)| ≤ 1 / 10000 := abs_le.2 ⟨by linarith, by linarith⟩
  have h0 : x ∈ curveLine 0 ↔ z.im = 0 := by
    rw [mem_curveLine_zero, hg, exists_int_iff_eq 0 (by push_cast; linarith)
        (by push_cast; linarith)]
    push_cast
    constructor <;> intro h <;> linarith
  have h1 : x ∉ curveLine 1 := by
    rw [mem_curveLine_one, hg]
    exact not_exists_int (0) (by push_cast; linarith) (by push_cast; linarith)
  have h2 : x ∉ curveLine 2 := by
    rw [mem_curveLine_two]
    exact not_exists_int (0) (by push_cast; linarith) (by push_cast; linarith)
  have h3 : x ∈ curveLine 3 ↔ z.re = 0 := by
    rw [mem_curveLine_three, exists_int_iff_eq 0 (by push_cast; linarith) (by push_cast; linarith)]
    push_cast
    constructor <;> intro h <;> linarith
  fin_cases κ <;> simp [h0, h1, h2, h3]

theorem chartMap_inl_4_mem_curveLine_iff {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (κ : Fin 4) :
    chartMap (Sum.inl (pathIndex.symm 4)) z ∈ curveLine κ ↔
      (κ = 1 ∧ z.im = 0) ∨ (κ = 2 ∧ z.re = 0) := by
  obtain ⟨r1, r2, i1, i2⟩ := abs_re_im_lt_one hz
  rw [chartMap_inl]
  generalize hx : (_ : ℝ × ℝ) + (1 / 100000 : ℝ) • (_ : ℝ × ℝ) = x
  obtain ⟨hx1, hx2⟩ := Prod.ext_iff.1 hx
  simp at hx1 hx2
  have e1 : x.1 = (1 / 100000) * z.re := by linarith
  have e2 : x.2 = 9 / 20 - (1 / 100000) * z.im := by linarith
  have hg : sideways x.2 = -(5 / 4) * (-(9 / 100) - (1 / 100000) * z.im) := by
    rw [sideways_descending ⟨by linarith, by linarith⟩, e2]
    ring
  have hf : upright (x.1 - (-(5 / 4) * (-(9 / 100) - (1 / 100000) * z.im))) = 9 / 20 := by
    rw [← upright_add_int _ 1, upright_middle ⟨by push_cast; linarith, by push_cast; linarith⟩]
  have h0 : x ∉ curveLine 0 := by
    rw [mem_curveLine_zero, hg]
    exact not_exists_int (-1) (by push_cast; linarith) (by push_cast; linarith)
  have h1 : x ∈ curveLine 1 ↔ z.im = 0 := by
    rw [mem_curveLine_one, hg, exists_int_iff_eq 0 (by push_cast; linarith)
        (by push_cast; linarith)]
    push_cast
    constructor <;> intro h <;> linarith
  have h2 : x ∈ curveLine 2 ↔ z.re = 0 := by
    rw [mem_curveLine_two, exists_int_iff_eq 0 (by push_cast; linarith) (by push_cast; linarith)]
    push_cast
    constructor <;> intro h <;> linarith
  have h3 : x ∉ curveLine 3 := by
    rw [mem_curveLine_three]
    exact not_exists_int (0) (by push_cast; linarith) (by push_cast; linarith)
  fin_cases κ <;> simp [h0, h1, h2, h3]

theorem chartMap_inl_5_mem_curveLine_iff {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (κ : Fin 4) :
    chartMap (Sum.inl (pathIndex.symm 5)) z ∈ curveLine κ ↔
      (κ = 0 ∧ z.im = 0) ∨ (κ = 2 ∧ z.re = 0) := by
  obtain ⟨r1, r2, i1, i2⟩ := abs_re_im_lt_one hz
  rw [chartMap_inl]
  generalize hx : (_ : ℝ × ℝ) + (1 / 100000 : ℝ) • (_ : ℝ × ℝ) = x
  obtain ⟨hx1, hx2⟩ := Prod.ext_iff.1 hx
  simp at hx1 hx2
  have e1 : x.1 = -5 * ((1 / 100000) * z.re) := by linarith
  have e2 : x.2 = 133 / 200 + (1 / 100000) * (z.im - z.re) := by linarith
  have hg : sideways x.2 = 5 * ((1 / 100000) * (z.im - z.re)) := by
    rw [← sideways_sub_int x.2 1,
      sideways_ascending ⟨by push_cast; linarith, by push_cast; linarith⟩, e2]
    push_cast
    ring
  have hf := abs_le.1 (abs_upright_add_le (t := x.1 - (5 * ((1 / 100000) * (z.im - z.re))))
      (abs_le.2 ⟨by linarith, by linarith⟩))
  have hu : |x.1 - (5 * ((1 / 100000) * (z.im - z.re)))| ≤ 1 / 10000 := abs_le.2 ⟨by linarith,
      by linarith⟩
  have h0 : x ∈ curveLine 0 ↔ z.im = 0 := by
    rw [mem_curveLine_zero, hg, exists_int_iff_eq 0 (by push_cast; linarith)
        (by push_cast; linarith)]
    push_cast
    constructor <;> intro h <;> linarith
  have h1 : x ∉ curveLine 1 := by
    rw [mem_curveLine_one, hg]
    exact not_exists_int (1) (by push_cast; linarith) (by push_cast; linarith)
  have h2 : x ∈ curveLine 2 ↔ z.re = 0 := by
    rw [mem_curveLine_two, exists_int_iff_eq 0 (by push_cast; linarith) (by push_cast; linarith)]
    push_cast
    constructor <;> intro h <;> linarith
  have h3 : x ∉ curveLine 3 := by
    rw [mem_curveLine_three]
    exact not_exists_int (0) (by push_cast; linarith) (by push_cast; linarith)
  fin_cases κ <;> simp [h0, h1, h2, h3]

theorem chartMap_inl_6_mem_curveLine_iff {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (κ : Fin 4) :
    chartMap (Sum.inl (pathIndex.symm 6)) z ∈ curveLine κ ↔
      (κ = 1 ∧ z.im = 0) ∨ (κ = 3 ∧ z.re = 0) := by
  obtain ⟨r1, r2, i1, i2⟩ := abs_re_im_lt_one hz
  rw [chartMap_inl]
  generalize hx : (_ : ℝ × ℝ) + (1 / 100000 : ℝ) • (_ : ℝ × ℝ) = x
  obtain ⟨hx1, hx2⟩ := Prod.ext_iff.1 hx
  simp at hx1 hx2
  have e1 : x.1 = 219 / 700 + (1 / 100000) * (z.re - z.im) := by linarith
  have e2 : x.2 = -(21 / 2) * ((1 / 100000) * z.re) := by linarith
  have hg : sideways x.2 = 7 / 20 := sideways_middle ⟨by linarith, by linarith⟩
  have hf : upright (x.1 - (7 / 20)) = 21 / 2 * (1 - (x.1 - (7 / 20) + 1)) - 39 / 100 := by
    rw [← upright_add_int _ 1, upright_falling ⟨by push_cast; linarith, by push_cast; linarith⟩]
    push_cast
    ring
  have h0 : x ∉ curveLine 0 := by
    rw [mem_curveLine_zero, hg]
    exact not_exists_int (-1) (by push_cast; linarith) (by push_cast; linarith)
  have h1 : x ∈ curveLine 1 ↔ z.im = 0 := by
    rw [mem_curveLine_one, hg, exists_int_iff_eq 0 (by push_cast; linarith)
        (by push_cast; linarith)]
    push_cast
    constructor <;> intro h <;> linarith
  have h2 : x ∉ curveLine 2 := by
    rw [mem_curveLine_two]
    exact not_exists_int (0) (by push_cast; linarith) (by push_cast; linarith)
  have h3 : x ∈ curveLine 3 ↔ z.re = 0 := by
    rw [mem_curveLine_three, exists_int_iff_eq 0 (by push_cast; linarith) (by push_cast; linarith)]
    push_cast
    constructor <;> intro h <;> linarith
  fin_cases κ <;> simp [h0, h1, h2, h3]

theorem chartMap_inl_7_mem_curveLine_iff {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (κ : Fin 4) :
    chartMap (Sum.inl (pathIndex.symm 7)) z ∈ curveLine κ ↔
      (κ = 1 ∧ z.im = 0) ∨ (κ = 2 ∧ z.re = 0) := by
  obtain ⟨r1, r2, i1, i2⟩ := abs_re_im_lt_one hz
  rw [chartMap_inl]
  generalize hx : (_ : ℝ × ℝ) + (1 / 100000 : ℝ) • (_ : ℝ × ℝ) = x
  obtain ⟨hx1, hx2⟩ := Prod.ext_iff.1 hx
  simp at hx1 hx2
  have e1 : x.1 = -(103 / 2) * ((1 / 100000) * z.re) := by linarith
  have e2 : x.2 = 13721 / 20600 + (1 / 100000) * (z.im - 21 / 2 * z.re) := by linarith
  have hg : sideways x.2 = 11 / 2060 + 5 * ((1 / 100000) * (z.im - 21 / 2 * z.re)) := by
    rw [← sideways_sub_int x.2 1,
      sideways_ascending ⟨by push_cast; linarith, by push_cast; linarith⟩, e2]
    push_cast
    ring
  have hf : upright (x.1 - (11 / 2060 + 5 * ((1 / 100000) * (z.im - 21 / 2 * z.re)))) =
      21 / 2 * (1 - (x.1 - (11 / 2060 + 5 * ((1 / 100000) * (z.im - 21 / 2 * z.re))) + 1)) -
      39 / 100 := by
    rw [← upright_add_int _ 1, upright_falling ⟨by push_cast; linarith, by push_cast; linarith⟩]
    push_cast
    ring
  have h0 : x ∉ curveLine 0 := by
    rw [mem_curveLine_zero, hg]
    exact not_exists_int (-1) (by push_cast; linarith) (by push_cast; linarith)
  have h1 : x ∈ curveLine 1 ↔ z.im = 0 := by
    rw [mem_curveLine_one, hg, exists_int_iff_eq 1 (by push_cast; linarith)
        (by push_cast; linarith)]
    push_cast
    constructor <;> intro h <;> linarith
  have h2 : x ∈ curveLine 2 ↔ z.re = 0 := by
    rw [mem_curveLine_two, exists_int_iff_eq 0 (by push_cast; linarith) (by push_cast; linarith)]
    push_cast
    constructor <;> intro h <;> linarith
  have h3 : x ∉ curveLine 3 := by
    rw [mem_curveLine_three]
    exact not_exists_int (0) (by push_cast; linarith) (by push_cast; linarith)
  fin_cases κ <;> simp [h0, h1, h2, h3]

/-- The curves in a chart: the two through the point are the axes and the others stay away. -/
theorem chartMap_mem_curveLine_iff {P : PicturePoint} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (κ : Fin 4) : chartMap P z ∈ curveLine κ ↔
      (κ = curveOf P false ∧ z.im = 0) ∨ (κ = curveOf P true ∧ z.re = 0) := by
  rcases P with q | o
  · obtain ⟨i, rfl⟩ := pathIndex.symm.surjective q
    obtain ⟨hc, hc'⟩ := Prod.ext_iff.1 (curveOf_pathIndex i)
    dsimp only at hc hc'
    rw [hc, hc']
    fin_cases i
    exacts [chartMap_inl_0_mem_curveLine_iff hz κ, chartMap_inl_1_mem_curveLine_iff hz κ,
      chartMap_inl_2_mem_curveLine_iff hz κ, chartMap_inl_3_mem_curveLine_iff hz κ,
      chartMap_inl_4_mem_curveLine_iff hz κ, chartMap_inl_5_mem_curveLine_iff hz κ,
      chartMap_inl_6_mem_curveLine_iff hz κ, chartMap_inl_7_mem_curveLine_iff hz κ]
  obtain ⟨r1, r2, i1, i2⟩ := abs_re_im_lt_one hz
  fin_cases o <;> simp [curveOf]
  · rw [chartMap_inr_zero_eq, shears_zero_apply]
    set w : ℝ := -(z.re / 100000) + upright (-(z.im / 100000))
    have hf := abs_le.1 (abs_upright_add_le (t := -(z.im / 100000))
      (abs_le.2 ⟨by linarith, by linarith⟩))
    have ha : |-(z.im / 100000)| ≤ 1 / 10000 := abs_le.2 ⟨by linarith, by linarith⟩
    have hw : w = -(z.re / 100000) + upright (-(z.im / 100000)) := rfl
    have hg : sideways w = -(1 / 40) := sideways_low ⟨by linarith, by linarith⟩
    set x : ℝ × ℝ := (-(z.im / 100000) + sideways w, w) with hx
    have h0 : x ∈ curveLine 0 ↔ z.im = 0 := by
      rw [mem_curveLine_zero, show x.1 - sideways x.2 = -(z.im / 100000) by simp [hx],
        exists_int_iff_eq 0 (by push_cast; linarith) (by push_cast; linarith)]
      push_cast
      constructor <;> intro h <;> linarith
    have h1 : x ∈ curveLine 1 ↔ z.re = 0 := by
      rw [mem_curveLine_one, show x.1 - sideways x.2 = -(z.im / 100000) by simp [hx],
        show x.2 - upright (-(z.im / 100000)) = -(z.re / 100000) by simp [hx, hw],
        exists_int_iff_eq 0 (by push_cast; linarith) (by push_cast; linarith)]
      push_cast
      constructor <;> intro h <;> linarith
    have h2 : x ∉ curveLine 2 := by
      rw [mem_curveLine_two, show x.1 = -(z.im / 100000) + -(1 / 40) by simp [hx, hg]]
      exact not_exists_int (-1) (by push_cast; linarith) (by push_cast; linarith)
    have h3 : x ∉ curveLine 3 := by
      rw [mem_curveLine_three, show x.2 = w from rfl]
      exact not_exists_int (-1) (by push_cast; linarith) (by push_cast; linarith)
    fin_cases κ <;> simp [h0, h1, h2, h3]
  · rw [chartMap_inr_one]
    set x : ℝ × ℝ := (-(z.im / 4), -(z.re / 4)) with hx
    have e1 : x.1 = -(z.im / 4) := rfl
    have e2 : x.2 = -(z.re / 4) := rfl
    have hg : sideways x.2 = 7 / 20 := sideways_middle ⟨by linarith, by linarith⟩
    have h0 : x ∉ curveLine 0 := by
      rw [mem_curveLine_zero, hg]
      exact not_exists_int (-1) (by push_cast; linarith) (by push_cast; linarith)
    have h1 : x ∉ curveLine 1 := by
      rw [mem_curveLine_one, hg, ← upright_add_int _ 1,
        upright_middle ⟨by push_cast; linarith, by push_cast; linarith⟩]
      exact not_exists_int (-1) (by push_cast; linarith) (by push_cast; linarith)
    have h2 : x ∈ curveLine 2 ↔ z.im = 0 := by
      rw [mem_curveLine_two,
        exists_int_iff_eq 0 (by push_cast; linarith) (by push_cast; linarith)]
      push_cast
      constructor <;> intro h <;> linarith
    have h3 : x ∈ curveLine 3 ↔ z.re = 0 := by
      rw [mem_curveLine_three,
        exists_int_iff_eq 0 (by push_cast; linarith) (by push_cast; linarith)]
      push_cast
      constructor <;> intro h <;> linarith
    fin_cases κ <;> simp [h0, h1, h2, h3]

/-- The chart at the crossing of the axes, with no bound on its argument. -/
def axesChart (z : ℂ) : ℝ × ℝ :=
  (-(z.im / 4), -(z.re / 4))

/-- The images of `1` and `I` under a chart, read in the chart at the crossing of the axes. -/
def axesVector (P : PicturePoint) (b : Bool) : ℂ :=
  ⟨-4 * (pointScale P * (pointVector P b).2), -4 * (pointScale P * (pointVector P b).1)⟩

theorem chartVector_eq (P : PicturePoint) (z : ℂ) :
    chartVector P z = axesChart (z.re * axesVector P false + z.im * axesVector P true) := by
  ext <;> simp [chartVector, axesChart, axesVector] <;> ring

theorem axesVector_bounds (P : PicturePoint) :
    0 < (axesVector P false).re * (axesVector P true).im -
        (axesVector P false).im * (axesVector P true).re ∧
      Complex.normSq (axesVector P true) ≤ Complex.normSq (axesVector P false) ∧
      Complex.normSq (axesVector P false) ≤ 1 := by
  rcases P with q | o
  · obtain ⟨i, rfl⟩ := pathIndex.symm.surjective q
    simp only [axesVector, pointScale, reduceCtorEq, if_false, Complex.normSq_apply]
    fin_cases i <;> norm_num [pointVector]
  · fin_cases o <;>
      norm_num [axesVector, pointScale, pointVector, Complex.normSq_apply]

/-- A family of charts from that at `P` to that at the crossing of the axes, before centring. -/
theorem exists_axesFamily {p q : ℂ} (hpq : 0 < p.re * q.im - p.im * q.re)
    (hqp : Complex.normSq q ≤ Complex.normSq p) (hp : Complex.normSq p ≤ 1) :
    ∃ M : ℝ → ℂ → ℂ, Continuous (Function.uncurry M) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) 1, ‖M t z‖ < 2) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (M t)) ∧
      ∀ z : ℂ, M 0 z = z.re * p + z.im * q ∧ M 1 z = z := by
  have hp0 : p ≠ 0 := fun h => by simp [h] at hpq
  set r : ℂ := q / p with hr
  have him : 0 < r.im := by
    rw [hr, Complex.div_im, ← sub_div]
    exact div_pos (by linarith) (Complex.normSq_pos.2 hp0)
  have hr1 : ‖r‖ ≤ 1 := by
    rw [hr, norm_div, div_le_one (norm_pos_iff.2 hp0), Complex.norm_def, Complex.norm_def]
    exact Real.sqrt_le_sqrt hqp
  have hlog : Real.log ‖p‖ ≤ 0 := Real.log_nonpos (norm_nonneg p) (by
    rw [Complex.norm_def]
    exact Real.sqrt_le_one.2 hp)
  refine ⟨fun t z => Complex.exp ((1 - t : ℝ) * Complex.log p) *
    (z.re + z.im * ((1 - t : ℝ) * r + t * Complex.I)), by fun_prop, ?_, ?_, ?_⟩
  · intro t ht z hz
    obtain ⟨r1, r2, i1, i2⟩ := abs_re_im_lt_one hz
    have he : ‖Complex.exp ((1 - t : ℝ) * Complex.log p)‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simp [Complex.log_re]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.2]) hlog
    have hc : ‖((1 - t : ℝ) : ℂ) * r + t * Complex.I‖ ≤ 1 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1]
      nlinarith [ht.2, norm_nonneg r]
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) he).trans_lt ((norm_add_le _ _).trans_lt ?_)
    rw [norm_mul, Complex.norm_real, Complex.norm_real]
    have h2 := mul_le_of_le_one_right (norm_nonneg z.im) hc
    have h3 : ‖z.re‖ < 1 := abs_lt.2 ⟨r1, r2⟩
    have h4 : ‖z.im‖ < 1 := abs_lt.2 ⟨i1, i2⟩
    linarith
  · intro t ht z w h
    have h := mul_left_cancel₀ (Complex.exp_ne_zero _) h
    have e1 := congrArg Complex.re h
    have e2 := congrArg Complex.im h
    simp at e1 e2
    have hpos : 0 < (1 - t) * r.im + t := by
      rcases ht.2.eq_or_lt with rfl | h1
      · simp
      · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) him) ht.1
    have hi : z.im = w.im := e2.resolve_right hpos.ne'
    refine Complex.ext ?_ hi
    rw [hi] at e1
    linarith
  · intro z
    constructor
    · simp only [sub_zero, Complex.ofReal_one, one_mul, Complex.exp_log hp0, Complex.ofReal_zero,
        zero_mul, add_zero, hr]
      field_simp
    · simp

theorem axesChart_eq_of_isTranslate {z w : ℂ} (hz : ‖z‖ < 2) (hw : ‖w‖ < 2)
    (h : IsTranslate (axesChart z) (axesChart w)) : z = w := by
  obtain ⟨⟨i, hi⟩, j, hj⟩ := isTranslate_iff.1 h
  simp [axesChart] at hi hj
  have a1 := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hz)
  have a2 := abs_lt.1 ((Complex.abs_im_le_norm z).trans_lt hz)
  have b1 := abs_lt.1 ((Complex.abs_re_le_norm w).trans_lt hw)
  have b2 := abs_lt.1 ((Complex.abs_im_le_norm w).trans_lt hw)
  have hi0 : i = 0 := by
    have h1 : (-1 : ℤ) < i := by rify; linarith
    have h2 : i < (1 : ℤ) := by rify; linarith
    omega
  have hj0 : j = 0 := by
    have h1 : (-1 : ℤ) < j := by rify; linarith
    have h2 : j < (1 : ℤ) := by rify; linarith
    omega
  subst hi0 hj0
  push_cast at hi hj
  exact Complex.ext (by linarith) (by linarith)

/-- All charts turn as that at the crossing of the axes does. -/
theorem exists_chartFamily (P : PicturePoint) :
    ∃ f : ℝ → ℂ → ℝ × ℝ, ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ ball (0 : ℂ) 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
        IsTranslate (f t z) (f t w) → z = w) ∧
      ∀ z ∈ ball (0 : ℂ) 1, f 0 z = chartMap P z ∧ f 1 z = chartMap (Sum.inr 1) z := by
  obtain ⟨hpq, hqp, hp⟩ := axesVector_bounds P
  obtain ⟨M, hM, hbound, hinj, hends⟩ := exists_axesFamily hpq hqp hp
  have hA : Continuous fun q : ℝ × ℂ => axesChart (M q.1 q.2) := by
    unfold axesChart
    fun_prop
  have h1 : ∀ z : ℂ, axesChart z = chartMap (Sum.inr 1) z := fun z => (chartMap_inr_one z).symm
  have h0 : ∀ z : ℂ, axesChart (M 0 z) = chartVector P z := fun z => by
    rw [(hends z).1, chartVector_eq]
  by_cases hP : P = Sum.inr 0
  · subst hP
    refine ⟨fun t z => shears t (axesChart (M t z)),
      (continuous_shears.comp (continuous_fst.prodMk hA)).continuousOn, ?_, fun z _ => ⟨?_, ?_⟩⟩
    · intro t ht z hz w hw h
      obtain ⟨i, j, h⟩ := h
      rw [← shears_add_int] at h
      exact hinj t ht (axesChart_eq_of_isTranslate (hbound t ht z hz) (hbound t ht w hw)
        ⟨i, j, (shears t).injective h⟩)
    · simp only [chartMap_inr_zero, h0]
    · simp only [shears_one, (hends z).2, h1]
  · refine ⟨fun t z => (1 - t) • chartMap P 0 + axesChart (M t z),
      (((continuous_const.sub continuous_fst).smul continuous_const).add hA).continuousOn, ?_,
      fun z _ => ⟨?_, ?_⟩⟩
    · intro t ht z hz w hw h
      obtain ⟨i, j, h⟩ := h
      rw [add_assoc] at h
      exact hinj t ht (axesChart_eq_of_isTranslate (hbound t ht z hz) (hbound t ht w hw)
        ⟨i, j, add_left_cancel h⟩)
    · simp only [chartMap_of_ne hP z, h0, sub_zero, one_smul]
    · simp only [sub_self, zero_smul, zero_add, (hends z).2, h1]

/-- A chart is injective on the torus. -/
theorem chartMap_injective {P : PicturePoint} {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) (h : IsTranslate (chartMap P z) (chartMap P w)) : z = w := by
  obtain ⟨f, -, hinj, hends⟩ := exists_chartFamily P
  refine hinj 0 ⟨le_rfl, zero_le_one⟩ z hz w hw ?_
  rwa [(hends z hz).1, (hends w hw).1]

/-- The sign of a chart along a curve: whether the coordinates along the curve turn clockwise. -/
def curveSide (κ : Fin 4) : ℝ :=
  if κ = 0 ∨ κ = 2 then 1 else -1

/-- The chart at `P` along the curve of parity `b`: near the parameter of `P` it scales the
parameter by the inverse of the size and the offset by a positive factor, up to a shear. -/
def HasCurveChart (P : PicturePoint) (b : Bool) : Prop :=
  ∃ B > (0 : ℝ), ∀ dt dy : ℝ, |dt| ≤ 1 / 100000000 → |dy| ≤ 1 / 100000000 →
    ∃ z ∈ ball (0 : ℂ) 1,
      IsTranslate (curveCoord (curveOf P b) ((pointParam P b : ℝ) + dt, dy)) (chartMap P z) ∧
        |(z * (-Complex.I) ^ (forwardEnd P b).val).re - dt / pointScale P| ≤ 2000000 * |dy| ∧
        (z * (-Complex.I) ^ (forwardEnd P b).val).im = curveSide (curveOf P b) * (B * dy)

theorem mk_mem_ball {x y : ℝ} (hx : |x| < 1 / 2) (hy : |y| < 1 / 2) :
    (⟨x, y⟩ : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by simp only; linarith)

theorem hasCurveChart_inl_0_false :
    HasCurveChart (Sum.inl (pathIndex.symm 0)) false := by
  rw [HasCurveChart, show curveOf (Sum.inl (pathIndex.symm 0)) false = 0 by decide,
    show forwardEnd (Sum.inl (pathIndex.symm 0)) false = 0 by decide,
    show (pointParam (Sum.inl (pathIndex.symm 0)) false : ℝ) = 27 / 50 by
      rw [show pointParam (Sum.inl (pathIndex.symm 0)) false = 27 / 50 by decide +kernel]
      norm_num,
    show (0 : ZMod 4).val = 0 from rfl]
  refine ⟨80000, by norm_num, fun dt dy ht hy => ?_⟩
  have := abs_le.1 ht
  have := abs_le.1 hy
  have he : curveCoord 0 ((27 / 50 : ℝ) + dt, dy) = (dy - 5 / 4 * dt, 27 / 50 + dt) := by
    rw [curveCoord_zero, sideways_descending ⟨by linarith, by linarith⟩]
    ext <;> simp; ring
  refine ⟨⟨100000 * (dt - 4 / 5 * dy), 100000 * (4 / 5 * dy)⟩,
    mk_mem_ball (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩),
    isTranslate_iff.2 ⟨⟨0, ?_⟩, 0, ?_⟩, abs_le.2 ⟨?_, ?_⟩, ?_⟩
  · rw [he]
    simp [chartMap_inl]
    linarith
  · rw [he]
    simp [chartMap_inl]
    linarith
  all_goals simp [curveSide, pointScale]
  all_goals linarith [neg_abs_le dy, le_abs_self dy]

theorem hasCurveChart_inl_0_true :
    HasCurveChart (Sum.inl (pathIndex.symm 0)) true := by
  rw [HasCurveChart, show curveOf (Sum.inl (pathIndex.symm 0)) true = 2 by decide,
    show forwardEnd (Sum.inl (pathIndex.symm 0)) true = 1 by decide,
    show (pointParam (Sum.inl (pathIndex.symm 0)) true : ℝ) = 27 / 50 by
      rw [show pointParam (Sum.inl (pathIndex.symm 0)) true = 27 / 50 by decide +kernel]
      norm_num,
    show (1 : ZMod 4).val = 1 from rfl]
  refine ⟨80000, by norm_num, fun dt dy ht hy => ?_⟩
  have := abs_le.1 ht
  have := abs_le.1 hy
  have he : curveCoord 2 ((27 / 50 : ℝ) + dt, dy) = (dy, 27 / 50 + dt) := by
    simp [curveCoord]
  refine ⟨⟨100000 * (-(4 / 5) * dy), 100000 * (dt + 4 / 5 * dy)⟩,
    mk_mem_ball (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩),
    isTranslate_iff.2 ⟨⟨0, ?_⟩, 0, ?_⟩, abs_le.2 ⟨?_, ?_⟩, ?_⟩
  · rw [he]
    simp [chartMap_inl]
    linarith
  · rw [he]
    simp [chartMap_inl]
    linarith
  all_goals simp [curveSide, pointScale]
  all_goals linarith [neg_abs_le dy, le_abs_self dy]

theorem hasCurveChart_inl_1_false :
    HasCurveChart (Sum.inl (pathIndex.symm 1)) false := by
  rw [HasCurveChart, show curveOf (Sum.inl (pathIndex.symm 1)) false = 1 by decide,
    show forwardEnd (Sum.inl (pathIndex.symm 1)) false = 2 by decide,
    show (pointParam (Sum.inl (pathIndex.symm 1)) false : ℝ) = 27 / 280 by
      rw [show pointParam (Sum.inl (pathIndex.symm 1)) false = 27 / 280 by decide +kernel]
      norm_num,
    show (2 : ZMod 4).val = 2 from rfl]
  refine ⟨(250000 / 21), by norm_num, fun dt dy ht hy => ?_⟩
  have := abs_le.1 ht
  have := abs_le.1 hy
  have he : curveCoord 1 ((27 / 280 : ℝ) + dt, dy) = (25 / 56 + dt, dy + 42 / 5 * dt) := by
    rw [curveCoord_one, upright_rising ⟨by linarith, by linarith⟩,
      sideways_middle ⟨by linarith, by linarith⟩]
    ext <;> simp <;> ring
  refine ⟨⟨100000 * -(dt + 5 / 42 * dy), 100000 * (5 / 42 * dy)⟩,
    mk_mem_ball (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩),
    isTranslate_iff.2 ⟨⟨0, ?_⟩, 0, ?_⟩, abs_le.2 ⟨?_, ?_⟩, ?_⟩
  · rw [he]
    simp [chartMap_inl]
    linarith
  · rw [he]
    simp [chartMap_inl]
    linarith
  all_goals simp [curveSide, pointScale, pow_succ]
  all_goals linarith [neg_abs_le dy, le_abs_self dy]

theorem hasCurveChart_inl_1_true :
    HasCurveChart (Sum.inl (pathIndex.symm 1)) true := by
  rw [HasCurveChart, show curveOf (Sum.inl (pathIndex.symm 1)) true = 3 by decide,
    show forwardEnd (Sum.inl (pathIndex.symm 1)) true = 3 by decide,
    show (pointParam (Sum.inl (pathIndex.symm 1)) true : ℝ) = 25 / 56 by
      rw [show pointParam (Sum.inl (pathIndex.symm 1)) true = 25 / 56 by decide +kernel]
      norm_num,
    show (3 : ZMod 4).val = 3 from rfl]
  refine ⟨(250000 / 21), by norm_num, fun dt dy ht hy => ?_⟩
  have := abs_le.1 ht
  have := abs_le.1 hy
  have he : curveCoord 3 ((25 / 56 : ℝ) + dt, dy) = (25 / 56 + dt, dy) := by
    simp [curveCoord]
  refine ⟨⟨100000 * -(5 / 42 * dy), 100000 * (5 / 42 * dy - dt)⟩,
    mk_mem_ball (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩),
    isTranslate_iff.2 ⟨⟨0, ?_⟩, 0, ?_⟩, abs_le.2 ⟨?_, ?_⟩, ?_⟩
  · rw [he]
    simp [chartMap_inl]
    linarith
  · rw [he]
    simp [chartMap_inl]
    linarith
  all_goals simp [curveSide, pointScale, pow_succ]
  all_goals linarith [neg_abs_le dy, le_abs_self dy]

theorem hasCurveChart_inl_2_false :
    HasCurveChart (Sum.inl (pathIndex.symm 2)) false := by
  rw [HasCurveChart, show curveOf (Sum.inl (pathIndex.symm 2)) false = 1 by decide,
    show forwardEnd (Sum.inl (pathIndex.symm 2)) false = 2 by decide,
    show (pointParam (Sum.inl (pathIndex.symm 2)) false : ℝ) = 1 / 40 by
      rw [show pointParam (Sum.inl (pathIndex.symm 2)) false = 1 / 40 by decide +kernel]
      norm_num,
    show (2 : ZMod 4).val = 2 from rfl]
  refine ⟨100000, by norm_num, fun dt dy ht hy => ?_⟩
  have := abs_le.1 ht
  have := abs_le.1 hy
  have he : curveCoord 1 ((1 / 40 : ℝ) + dt, dy) = (dt, dy - 39 / 100) := by
    rw [curveCoord_one, upright_low ⟨by linarith, by linarith⟩,
      sideways_low ⟨by linarith, by linarith⟩]
    ext <;> simp
    ring
  refine ⟨⟨100000 * -dt, 100000 * dy⟩,
    mk_mem_ball (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩),
    isTranslate_iff.2 ⟨⟨0, ?_⟩, -1, ?_⟩, abs_le.2 ⟨?_, ?_⟩, ?_⟩
  · rw [he]
    simp [chartMap_inl]
  · rw [he]
    simp [chartMap_inl]
    linarith
  all_goals simp [curveSide, pointScale, pow_succ]
  all_goals linarith [neg_abs_le dy, le_abs_self dy]

theorem hasCurveChart_inl_2_true :
    HasCurveChart (Sum.inl (pathIndex.symm 2)) true := by
  rw [HasCurveChart, show curveOf (Sum.inl (pathIndex.symm 2)) true = 2 by decide,
    show forwardEnd (Sum.inl (pathIndex.symm 2)) true = 1 by decide,
    show (pointParam (Sum.inl (pathIndex.symm 2)) true : ℝ) = 61 / 100 by
      rw [show pointParam (Sum.inl (pathIndex.symm 2)) true = 61 / 100 by decide +kernel]
      norm_num,
    show (1 : ZMod 4).val = 1 from rfl]
  refine ⟨100000, by norm_num, fun dt dy ht hy => ?_⟩
  have := abs_le.1 ht
  have := abs_le.1 hy
  have he : curveCoord 2 ((61 / 100 : ℝ) + dt, dy) = (dy, 61 / 100 + dt) := by
    simp [curveCoord]
  refine ⟨⟨100000 * -dy, 100000 * dt⟩,
    mk_mem_ball (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩),
    isTranslate_iff.2 ⟨⟨0, ?_⟩, 0, ?_⟩, abs_le.2 ⟨?_, ?_⟩, ?_⟩
  · rw [he]
    simp [chartMap_inl]
  · rw [he]
    simp [chartMap_inl]
  all_goals simp [curveSide, pointScale]
  all_goals linarith [neg_abs_le dy, le_abs_self dy]

theorem hasCurveChart_inl_3_false :
    HasCurveChart (Sum.inl (pathIndex.symm 3)) false := by
  rw [HasCurveChart, show curveOf (Sum.inl (pathIndex.symm 3)) false = 0 by decide,
    show forwardEnd (Sum.inl (pathIndex.symm 3)) false = 2 by decide,
    show (pointParam (Sum.inl (pathIndex.symm 3)) false : ℝ) = 0 by
      rw [show pointParam (Sum.inl (pathIndex.symm 3)) false = 0 by decide +kernel]
      norm_num,
    show (2 : ZMod 4).val = 2 from rfl]
  refine ⟨100000, by norm_num, fun dt dy ht hy => ?_⟩
  have := abs_le.1 ht
  have := abs_le.1 hy
  have he : curveCoord 0 ((0 : ℝ) + dt, dy) = (dy + 7 / 20, 0 + dt) := by
    rw [curveCoord_zero, sideways_middle ⟨by linarith, by linarith⟩]
  refine ⟨⟨100000 * -dt, 100000 * -dy⟩,
    mk_mem_ball (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩),
    isTranslate_iff.2 ⟨⟨0, ?_⟩, 0, ?_⟩, abs_le.2 ⟨?_, ?_⟩, ?_⟩
  · rw [he]
    simp [chartMap_inl]
    linarith
  · rw [he]
    simp [chartMap_inl]
  all_goals simp [curveSide, pointScale, pow_succ]
  all_goals linarith [neg_abs_le dy, le_abs_self dy]

theorem hasCurveChart_inl_3_true :
    HasCurveChart (Sum.inl (pathIndex.symm 3)) true := by
  rw [HasCurveChart, show curveOf (Sum.inl (pathIndex.symm 3)) true = 3 by decide,
    show forwardEnd (Sum.inl (pathIndex.symm 3)) true = 3 by decide,
    show (pointParam (Sum.inl (pathIndex.symm 3)) true : ℝ) = 7 / 20 by
      rw [show pointParam (Sum.inl (pathIndex.symm 3)) true = 7 / 20 by decide +kernel]
      norm_num,
    show (3 : ZMod 4).val = 3 from rfl]
  refine ⟨100000, by norm_num, fun dt dy ht hy => ?_⟩
  have := abs_le.1 ht
  have := abs_le.1 hy
  have he : curveCoord 3 ((7 / 20 : ℝ) + dt, dy) = (7 / 20 + dt, dy) := by
    simp [curveCoord]
  refine ⟨⟨100000 * -dy, 100000 * -dt⟩,
    mk_mem_ball (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩),
    isTranslate_iff.2 ⟨⟨0, ?_⟩, 0, ?_⟩, abs_le.2 ⟨?_, ?_⟩, ?_⟩
  · rw [he]
    simp [chartMap_inl]
  · rw [he]
    simp [chartMap_inl]
  all_goals simp [curveSide, pointScale, pow_succ]
  all_goals linarith [neg_abs_le dy, le_abs_self dy]

theorem hasCurveChart_inl_4_false :
    HasCurveChart (Sum.inl (pathIndex.symm 4)) false := by
  rw [HasCurveChart, show curveOf (Sum.inl (pathIndex.symm 4)) false = 1 by decide,
    show forwardEnd (Sum.inl (pathIndex.symm 4)) false = 0 by decide,
    show (pointParam (Sum.inl (pathIndex.symm 4)) false : ℝ) = 71 / 80 by
      rw [show pointParam (Sum.inl (pathIndex.symm 4)) false = 71 / 80 by decide +kernel]
      norm_num,
    show (0 : ZMod 4).val = 0 from rfl]
  refine ⟨100000, by norm_num, fun dt dy ht hy => ?_⟩
  have := abs_le.1 ht
  have := abs_le.1 hy
  have he : curveCoord 1 ((71 / 80 : ℝ) + dt, dy) = (1 + dt - 5 / 4 * dy, 9 / 20 + dy) := by
    rw [curveCoord_one, upright_middle ⟨by linarith, by linarith⟩,
      sideways_descending ⟨by linarith, by linarith⟩]
    ext <;> simp <;> ring
  refine ⟨⟨100000 * (dt - 5 / 4 * dy), 100000 * -dy⟩,
    mk_mem_ball (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩),
    isTranslate_iff.2 ⟨⟨1, ?_⟩, 0, ?_⟩, abs_le.2 ⟨?_, ?_⟩, ?_⟩
  · rw [he]
    simp [chartMap_inl]
    linarith
  · rw [he]
    simp [chartMap_inl]
  all_goals simp [curveSide, pointScale]
  all_goals linarith [neg_abs_le dy, le_abs_self dy]

theorem hasCurveChart_inl_4_true :
    HasCurveChart (Sum.inl (pathIndex.symm 4)) true := by
  rw [HasCurveChart, show curveOf (Sum.inl (pathIndex.symm 4)) true = 2 by decide,
    show forwardEnd (Sum.inl (pathIndex.symm 4)) true = 3 by decide,
    show (pointParam (Sum.inl (pathIndex.symm 4)) true : ℝ) = 9 / 20 by
      rw [show pointParam (Sum.inl (pathIndex.symm 4)) true = 9 / 20 by decide +kernel]
      norm_num,
    show (3 : ZMod 4).val = 3 from rfl]
  refine ⟨100000, by norm_num, fun dt dy ht hy => ?_⟩
  have := abs_le.1 ht
  have := abs_le.1 hy
  have he : curveCoord 2 ((9 / 20 : ℝ) + dt, dy) = (dy, 9 / 20 + dt) := by
    simp [curveCoord]
  refine ⟨⟨100000 * dy, 100000 * -dt⟩,
    mk_mem_ball (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩),
    isTranslate_iff.2 ⟨⟨0, ?_⟩, 0, ?_⟩, abs_le.2 ⟨?_, ?_⟩, ?_⟩
  · rw [he]
    simp [chartMap_inl]
  · rw [he]
    simp [chartMap_inl]
  all_goals simp [curveSide, pointScale, pow_succ]
  all_goals linarith [neg_abs_le dy, le_abs_self dy]

theorem hasCurveChart_inl_5_false :
    HasCurveChart (Sum.inl (pathIndex.symm 5)) false := by
  rw [HasCurveChart, show curveOf (Sum.inl (pathIndex.symm 5)) false = 0 by decide,
    show forwardEnd (Sum.inl (pathIndex.symm 5)) false = 2 by decide,
    show (pointParam (Sum.inl (pathIndex.symm 5)) false : ℝ) = 133 / 200 by
      rw [show pointParam (Sum.inl (pathIndex.symm 5)) false = 133 / 200 by decide +kernel]
      norm_num,
    show (2 : ZMod 4).val = 2 from rfl]
  refine ⟨20000, by norm_num, fun dt dy ht hy => ?_⟩
  have := abs_le.1 ht
  have := abs_le.1 hy
  have he : curveCoord 0 ((133 / 200 : ℝ) + dt, dy) = (dy + 5 * dt, 133 / 200 + dt) := by
    rw [curveCoord_zero, ← sideways_sub_int _ 1,
      sideways_ascending ⟨by push_cast; linarith, by push_cast; linarith⟩]
    ext <;> simp; ring
  refine ⟨⟨100000 * -(dt + dy / 5), 100000 * -(dy / 5)⟩,
    mk_mem_ball (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩),
    isTranslate_iff.2 ⟨⟨0, ?_⟩, 0, ?_⟩, abs_le.2 ⟨?_, ?_⟩, ?_⟩
  · rw [he]
    simp [chartMap_inl]
    linarith
  · rw [he]
    simp [chartMap_inl]
    linarith
  all_goals simp [curveSide, pointScale, pow_succ]
  all_goals linarith [neg_abs_le dy, le_abs_self dy]

theorem hasCurveChart_inl_5_true :
    HasCurveChart (Sum.inl (pathIndex.symm 5)) true := by
  rw [HasCurveChart, show curveOf (Sum.inl (pathIndex.symm 5)) true = 2 by decide,
    show forwardEnd (Sum.inl (pathIndex.symm 5)) true = 1 by decide,
    show (pointParam (Sum.inl (pathIndex.symm 5)) true : ℝ) = 133 / 200 by
      rw [show pointParam (Sum.inl (pathIndex.symm 5)) true = 133 / 200 by decide +kernel]
      norm_num,
    show (1 : ZMod 4).val = 1 from rfl]
  refine ⟨20000, by norm_num, fun dt dy ht hy => ?_⟩
  have := abs_le.1 ht
  have := abs_le.1 hy
  have he : curveCoord 2 ((133 / 200 : ℝ) + dt, dy) = (dy, 133 / 200 + dt) := by
    simp [curveCoord]
  refine ⟨⟨100000 * -(dy / 5), 100000 * (dt - dy / 5)⟩,
    mk_mem_ball (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩),
    isTranslate_iff.2 ⟨⟨0, ?_⟩, 0, ?_⟩, abs_le.2 ⟨?_, ?_⟩, ?_⟩
  · rw [he]
    simp [chartMap_inl]
    linarith
  · rw [he]
    simp [chartMap_inl]
    linarith
  all_goals simp [curveSide, pointScale]
  all_goals linarith [neg_abs_le dy, le_abs_self dy]

theorem hasCurveChart_inl_6_false :
    HasCurveChart (Sum.inl (pathIndex.symm 6)) false := by
  rw [HasCurveChart, show curveOf (Sum.inl (pathIndex.symm 6)) false = 1 by decide,
    show forwardEnd (Sum.inl (pathIndex.symm 6)) false = 0 by decide,
    show (pointParam (Sum.inl (pathIndex.symm 6)) false : ℝ) = 337 / 350 by
      rw [show pointParam (Sum.inl (pathIndex.symm 6)) false = 337 / 350 by decide +kernel]
      norm_num,
    show (0 : ZMod 4).val = 0 from rfl]
  refine ⟨(200000 / 21), by norm_num, fun dt dy ht hy => ?_⟩
  have := abs_le.1 ht
  have := abs_le.1 hy
  have he : curveCoord 1 ((337 / 350 : ℝ) + dt, dy) = (919 / 700 + dt, dy - 21 / 2 * dt) := by
    rw [curveCoord_one, upright_falling ⟨by linarith, by linarith⟩,
      sideways_middle ⟨by linarith, by linarith⟩]
    ext <;> simp <;> ring
  refine ⟨⟨100000 * (dt - 2 / 21 * dy), 100000 * -(2 / 21 * dy)⟩,
    mk_mem_ball (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩),
    isTranslate_iff.2 ⟨⟨1, ?_⟩, 0, ?_⟩, abs_le.2 ⟨?_, ?_⟩, ?_⟩
  · rw [he]
    simp [chartMap_inl]
    linarith
  · rw [he]
    simp [chartMap_inl]
    linarith
  all_goals simp [curveSide, pointScale]
  all_goals linarith [neg_abs_le dy, le_abs_self dy]

theorem hasCurveChart_inl_6_true :
    HasCurveChart (Sum.inl (pathIndex.symm 6)) true := by
  rw [HasCurveChart, show curveOf (Sum.inl (pathIndex.symm 6)) true = 3 by decide,
    show forwardEnd (Sum.inl (pathIndex.symm 6)) true = 3 by decide,
    show (pointParam (Sum.inl (pathIndex.symm 6)) true : ℝ) = 219 / 700 by
      rw [show pointParam (Sum.inl (pathIndex.symm 6)) true = 219 / 700 by decide +kernel]
      norm_num,
    show (3 : ZMod 4).val = 3 from rfl]
  refine ⟨(200000 / 21), by norm_num, fun dt dy ht hy => ?_⟩
  have := abs_le.1 ht
  have := abs_le.1 hy
  have he : curveCoord 3 ((219 / 700 : ℝ) + dt, dy) = (219 / 700 + dt, dy) := by
    simp [curveCoord]
  refine ⟨⟨100000 * -(2 / 21 * dy), 100000 * -(dt + 2 / 21 * dy)⟩,
    mk_mem_ball (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩),
    isTranslate_iff.2 ⟨⟨0, ?_⟩, 0, ?_⟩, abs_le.2 ⟨?_, ?_⟩, ?_⟩
  · rw [he]
    simp [chartMap_inl]
    linarith
  · rw [he]
    simp [chartMap_inl]
    linarith
  all_goals simp [curveSide, pointScale, pow_succ]
  all_goals linarith [neg_abs_le dy, le_abs_self dy]

theorem hasCurveChart_inl_7_false :
    HasCurveChart (Sum.inl (pathIndex.symm 7)) false := by
  rw [HasCurveChart, show curveOf (Sum.inl (pathIndex.symm 7)) false = 1 by decide,
    show forwardEnd (Sum.inl (pathIndex.symm 7)) false = 0 by decide,
    show (pointParam (Sum.inl (pathIndex.symm 7)) false : ℝ) = 2049 / 2060 by
      rw [show pointParam (Sum.inl (pathIndex.symm 7)) false = 2049 / 2060 by decide +kernel]
      norm_num,
    show (0 : ZMod 4).val = 0 from rfl]
  refine ⟨(200000 / 103), by norm_num, fun dt dy ht hy => ?_⟩
  have := abs_le.1 ht
  have := abs_le.1 hy
  have he : curveCoord 1 ((2049 / 2060 : ℝ) + dt, dy) = (1 - 103 / 2 * dt + 5 * dy, dy -
      21 / 2 * dt - 6879 / 20600) := by
    rw [curveCoord_one, upright_falling ⟨by linarith, by linarith⟩,
      sideways_ascending ⟨by linarith, by linarith⟩]
    ext <;> simp <;> ring
  refine ⟨⟨100000 * (dt - 10 / 103 * dy), 100000 * -(2 / 103 * dy)⟩,
    mk_mem_ball (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩),
    isTranslate_iff.2 ⟨⟨1, ?_⟩, -1, ?_⟩, abs_le.2 ⟨?_, ?_⟩, ?_⟩
  · rw [he]
    simp [chartMap_inl]
    linarith
  · rw [he]
    simp [chartMap_inl]
    linarith
  all_goals simp [curveSide, pointScale]
  all_goals linarith [neg_abs_le dy, le_abs_self dy]

theorem hasCurveChart_inl_7_true :
    HasCurveChart (Sum.inl (pathIndex.symm 7)) true := by
  rw [HasCurveChart, show curveOf (Sum.inl (pathIndex.symm 7)) true = 2 by decide,
    show forwardEnd (Sum.inl (pathIndex.symm 7)) true = 1 by decide,
    show (pointParam (Sum.inl (pathIndex.symm 7)) true : ℝ) = 13721 / 20600 by
      rw [show pointParam (Sum.inl (pathIndex.symm 7)) true = 13721 / 20600 by decide +kernel]
      norm_num,
    show (1 : ZMod 4).val = 1 from rfl]
  refine ⟨(200000 / 103), by norm_num, fun dt dy ht hy => ?_⟩
  have := abs_le.1 ht
  have := abs_le.1 hy
  have he : curveCoord 2 ((13721 / 20600 : ℝ) + dt, dy) = (dy, 13721 / 20600 + dt) := by
    simp [curveCoord]
  refine ⟨⟨100000 * -(2 / 103 * dy), 100000 * (dt - 21 / 103 * dy)⟩,
    mk_mem_ball (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩),
    isTranslate_iff.2 ⟨⟨0, ?_⟩, 0, ?_⟩, abs_le.2 ⟨?_, ?_⟩, ?_⟩
  · rw [he]
    simp [chartMap_inl]
    linarith
  · rw [he]
    simp [chartMap_inl]
    linarith
  all_goals simp [curveSide, pointScale]
  all_goals linarith [neg_abs_le dy, le_abs_self dy]

theorem hasCurveChart_inr_zero_false : HasCurveChart (Sum.inr 0) false := by
  rw [HasCurveChart, show curveOf (Sum.inr 0) false = 0 by decide,
    show forwardEnd (Sum.inr 0) false = 2 by decide,
    show (pointParam (Sum.inr 0) false : ℝ) = 61 / 100 by norm_num [pointParam],
    show (2 : ZMod 4).val = 2 from rfl]
  refine ⟨100000, by norm_num, fun dt dy ht hy => ?_⟩
  have := abs_le.1 ht
  have := abs_le.1 hy
  have hf := abs_le.1 (abs_upright_add_le (t := dy) (hy.trans (by norm_num)))
  set w := upright dy + 39 / 100 with hw
  have he : curveCoord 0 ((61 / 100 : ℝ) + dt, dy) = (dy - 1 / 40, 61 / 100 + dt) := by
    rw [curveCoord_zero, ← sideways_sub_int _ 1,
      sideways_low ⟨by push_cast; linarith, by push_cast; linarith⟩]
    ext <;> simp; ring
  have hc : chartMap (Sum.inr 0) ⟨100000 * -(dt - w), 100000 * -dy⟩ =
      (dy - 1 / 40, dt - 39 / 100) := by
    rw [chartMap_inr_zero_eq, show -(100000 * -dy / 100000) = dy by ring,
      show -(100000 * -(dt - w) / 100000) = dt - w by ring, shears_zero_apply,
      sideways_low ⟨by linarith, by linarith⟩]
    ext <;> simp [hw] <;> ring
  refine ⟨⟨100000 * -(dt - w), 100000 * -dy⟩,
    mk_mem_ball (abs_lt.2 ⟨by linarith [neg_abs_le dy, le_abs_self dy],
      by linarith [neg_abs_le dy, le_abs_self dy]⟩) (abs_lt.2 ⟨by linarith, by linarith⟩),
    isTranslate_iff.2 ⟨⟨0, ?_⟩, 1, ?_⟩, abs_le.2 ⟨?_, ?_⟩, ?_⟩
  · rw [he, hc]
    simp
  · rw [he, hc]
    push_cast
    ring
  all_goals simp [curveSide, pointScale, pow_succ]
  all_goals linarith [neg_abs_le dy, le_abs_self dy]

theorem hasCurveChart_inr_zero_true : HasCurveChart (Sum.inr 0) true := by
  rw [HasCurveChart, show curveOf (Sum.inr 0) true = 1 by decide,
    show forwardEnd (Sum.inr 0) true = 3 by decide,
    show (pointParam (Sum.inr 0) true : ℝ) = 0 by norm_num [pointParam],
    show (3 : ZMod 4).val = 3 from rfl]
  refine ⟨100000, by norm_num, fun dt dy ht hy => ?_⟩
  have := abs_le.1 ht
  have := abs_le.1 hy
  have hc : chartMap (Sum.inr 0) ⟨100000 * -dy, 100000 * -dt⟩ = shears 0 (dt, dy) := by
    rw [chartMap_inr_zero_eq, show -(100000 * -dy / 100000) = dy by ring,
      show -(100000 * -dt / 100000) = dt by ring]
  refine ⟨⟨100000 * -dy, 100000 * -dt⟩,
    mk_mem_ball (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩),
    ?_, abs_le.2 ⟨?_, ?_⟩, ?_⟩
  · rw [hc, zero_add]
    exact isTranslate_refl _
  all_goals simp [curveSide, pointScale, pow_succ]
  all_goals linarith [neg_abs_le dy, le_abs_self dy]

theorem hasCurveChart_inr_one (b : Bool) : HasCurveChart (Sum.inr 1) b := by
  refine ⟨4, by norm_num, fun dt dy ht hy => ?_⟩
  rw [show (forwardEnd (Sum.inr 1) b).val = if b then 3 else 2 by cases b <;> rfl]
  have := abs_le.1 ht
  have := abs_le.1 hy
  cases b
  · refine ⟨⟨-4 * dt, -4 * dy⟩,
      mk_mem_ball (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩),
      isTranslate_iff.2 ⟨⟨0, ?_⟩, 0, ?_⟩, abs_le.2 ⟨?_, ?_⟩, ?_⟩
    all_goals simp [chartMap_inr_one, curveOf, pointParam, curveCoord, curveSide,
      pointScale, pow_succ]
    all_goals linarith [neg_abs_le dy, le_abs_self dy]
  · refine ⟨⟨-4 * dy, -4 * dt⟩,
      mk_mem_ball (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩),
      isTranslate_iff.2 ⟨⟨0, ?_⟩, 0, ?_⟩, abs_le.2 ⟨?_, ?_⟩, ?_⟩
    all_goals simp [chartMap_inr_one, curveOf, pointParam, curveCoord, curveSide,
      pointScale, pow_succ]
    all_goals linarith [neg_abs_le dy, le_abs_self dy]

/-- The chart at every point along either curve. -/
theorem exists_curveCoord_chartMap (P : PicturePoint) (b : Bool) : HasCurveChart P b := by
  rcases P with q | o
  · obtain ⟨i, rfl⟩ := pathIndex.symm.surjective q
    fin_cases i <;> cases b
    exacts [hasCurveChart_inl_0_false, hasCurveChart_inl_0_true, hasCurveChart_inl_1_false,
      hasCurveChart_inl_1_true, hasCurveChart_inl_2_false, hasCurveChart_inl_2_true,
      hasCurveChart_inl_3_false, hasCurveChart_inl_3_true, hasCurveChart_inl_4_false,
      hasCurveChart_inl_4_true, hasCurveChart_inl_5_false, hasCurveChart_inl_5_true,
      hasCurveChart_inl_6_false, hasCurveChart_inl_6_true, hasCurveChart_inl_7_false,
      hasCurveChart_inl_7_true]
  · fin_cases o
    · cases b
      exacts [hasCurveChart_inr_zero_false, hasCurveChart_inr_zero_true]
    · exact hasCurveChart_inr_one b

end FloerTheory.BorderedUniqueness
