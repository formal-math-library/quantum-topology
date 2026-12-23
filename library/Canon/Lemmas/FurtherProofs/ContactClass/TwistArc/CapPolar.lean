/-
Polar coordinates beside the core of an annulus.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.CrossStrips

/-!
# Polar coordinates beside a circle

The map `capPolar σ` carries the plane without the origin onto the annulus of width one beside the
circle of radius `3 / 2`, outside it for `σ = 1` and inside it for `σ = -1`.

## Main results

* `FurtherProofs.ContactClass.norm_capPolar`: the radius.
* `FurtherProofs.ContactClass.exists_capPolar_eq`: the map is onto the annulus.
-/

open Set

noncomputable section

namespace FurtherProofs.ContactClass

/-- The width covered by a disc grows with its radius. -/
theorem strictMonoOn_capWidth : StrictMonoOn (fun s : ℝ => s / √(3 + s ^ 2)) (Ici 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) < 3 + a ^ 2 := by positivity
  have hb' : (0 : ℝ) < 3 + b ^ 2 := by positivity
  have ha0 : (0 : ℝ) ≤ a := ha
  rw [div_lt_div_iff₀ (Real.sqrt_pos.2 ha') (Real.sqrt_pos.2 hb')]
  refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (ha0.trans hab.le) (Real.sqrt_nonneg _)) ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt hb'.le, Real.sq_sqrt ha'.le]
  nlinarith

/-- The closed unit disc covers a width of one half. -/
theorem capWidth_one : (1 : ℝ) / √(3 + 1 ^ 2) = 1 / 2 := by
  rw [show (3 + 1 ^ 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

/-- A disc covers a width less than one. -/
theorem capWidth_lt_one (s : ℝ) : s / √(3 + s ^ 2) < 1 := by
  have h : (0 : ℝ) < 3 + s ^ 2 := by positivity
  rw [div_lt_one (Real.sqrt_pos.2 h)]
  exact Real.lt_sqrt_of_sq_lt (by linarith)

/-- The radius of the point with given polar coordinates. -/
theorem norm_capPolar {σ : ℝ} (hσ : |σ| ≤ 1) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    ‖capPolar σ v‖ = 3 / 2 + σ * (‖v‖ / √(3 + ‖v‖ ^ 2)) := by
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hn : ‖(⟨v 0, v 1⟩ : ℂ)‖ = ‖v‖ := by
    rw [Complex.norm_def, Complex.normSq_mk, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [sq]
  have h0 : 0 ≤ ‖v‖ / √(3 + ‖v‖ ^ 2) := by positivity
  have h1 := capWidth_lt_one ‖v‖
  have h2 : |σ * (‖v‖ / √(3 + ‖v‖ ^ 2))| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_one₀ hσ h0 h1.le
  rw [capPolar, norm_mul, hn, Complex.norm_real, Real.norm_of_nonneg, div_mul_cancel₀ _ hv'.ne']
  exact div_nonneg (by linarith [(abs_le.1 h2).1]) hv'.le

/-- Polar coordinates reach every point of the annulus of width one beside the circle. -/
theorem exists_capPolar_eq {σ : ℝ} (hσ : σ * σ = 1) {z : ℂ} (h : 0 < σ * (‖z‖ - 3 / 2))
    (h' : σ * (‖z‖ - 3 / 2) < 1) (hz : z ≠ 0) : ∃ v ≠ 0, capPolar σ v = z := by
  set r := σ * (‖z‖ - 3 / 2) with hr
  have hr2 : 0 < 1 - r ^ 2 := by nlinarith
  set t := √3 * r / √(1 - r ^ 2) with ht
  have ht0 : 0 < t := by positivity
  have htr : t / √(3 + t ^ 2) = r := by
    have : 3 + t ^ 2 = (√3 / √(1 - r ^ 2)) ^ 2 := by
      rw [ht, div_pow, div_pow, mul_pow, Real.sq_sqrt hr2.le, Real.sq_sqrt (by norm_num)]
      field_simp
      ring
    rw [this, Real.sqrt_sq (by positivity), ht]
    field_simp
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  let v : EuclideanSpace ℝ (Fin 2) := !₂[t / ‖z‖ * z.re, t / ‖z‖ * z.im]
  have hv : ‖v‖ = t := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have : ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = t ^ 2 := by
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
        Matrix.cons_val_fin_one]
      have h3 : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      rw [mul_pow, mul_pow, ← mul_add, h3, div_pow]
      field_simp
    rw [this, Real.sqrt_sq ht0.le]
  refine ⟨v, fun h0 => ht0.ne' (by rw [← hv, h0, norm_zero]), ?_⟩
  rw [capPolar, hv, htr, hr, ← mul_assoc, hσ, one_mul, add_sub_cancel]
  apply Complex.ext <;> simp [v] <;> field_simp

/-- The closed unit disc goes to the points within one half of the circle. -/
theorem norm_le_one_iff_capPolar {σ : ℝ} (hσ : σ * σ = 1) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ≠ 0) : ‖v‖ ≤ 1 ↔ σ * (‖capPolar σ v‖ - 3 / 2) ≤ 1 / 2 := by
  rw [norm_capPolar (abs_le_one_iff_mul_self_le_one.2 hσ.le) hv, add_sub_cancel_left, ← mul_assoc,
    hσ, one_mul, ← capWidth_one]
  exact (strictMonoOn_capWidth.le_iff_le (norm_nonneg v) (show (0 : ℝ) ≤ 1 from zero_le_one)).symm

/-- The points just beyond the closed unit disc go to those just beyond its ring. -/
theorem exists_capPolar_eq_of_lt {ε : ℝ} (hε : 0 < ε) : ∃ η, 0 < η ∧ η < 1 / 2 ∧
    ∀ σ : ℝ, σ * σ = 1 → ∀ z : ℂ, z ≠ 0 → 1 / 2 < σ * (‖z‖ - 3 / 2) →
      σ * (‖z‖ - 3 / 2) < 1 / 2 + η →
        ∃ v : EuclideanSpace ℝ (Fin 2), 1 < ‖v‖ ∧ ‖v‖ < 1 + ε ∧ capPolar σ v = z := by
  have h1 := strictMonoOn_capWidth (show (0 : ℝ) ≤ 1 from zero_le_one)
    (show (0 : ℝ) ≤ 1 + ε by linarith) (by linarith : 1 < 1 + ε)
  simp only [capWidth_one] at h1
  have h2 := capWidth_lt_one (1 + ε)
  refine ⟨(1 + ε) / √(3 + (1 + ε) ^ 2) - 1 / 2, by linarith, by linarith,
    fun σ hσ z hz h3 h4 => ?_⟩
  obtain ⟨v, hv, rfl⟩ := exists_capPolar_eq hσ (by linarith) (by linarith) hz
  refine ⟨v, ?_, ?_, rfl⟩
  · by_contra! h
    exact h3.not_ge ((norm_le_one_iff_capPolar hσ hv).1 h)
  · rw [norm_capPolar (abs_le_one_iff_mul_self_le_one.2 hσ.le) hv, add_sub_cancel_left,
      ← mul_assoc, hσ, one_mul, add_sub_cancel] at h4
    exact (strictMonoOn_capWidth.lt_iff_lt (norm_nonneg v) (show (0 : ℝ) ≤ 1 + ε by linarith)).1 h4

end FurtherProofs.ContactClass

end
