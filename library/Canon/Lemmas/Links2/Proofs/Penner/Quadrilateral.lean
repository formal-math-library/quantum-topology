/-
The cross-ratio of an ideal quadrilateral in terms of lambda lengths.
-/
import Canon.Hyperbolic.ShearBend
import Canon.Published2.Penner.Horocycle
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp

/-!
# The cross-ratio of an ideal quadrilateral in terms of lambda lengths

Four vectors of the real plane give four horocycles of the hyperbolic plane, whose centres are the
vertices of an ideal quadrilateral.  The lambda length of two horocycles is the absolute value of
the determinant of their vectors.

## Main definitions and results

* `Published2.Links.Penner.IsCounterclockwise v`: the centres of the horocycles of the vectors `v`
  are different and follow each other counterclockwise.
* `Published2.Links.Penner.shearParameter_eq`: the shear parameter of a diagonal is `ac / bd` for
  the lambda lengths `a`, `b`, `c`, `d` of the sides, one after the other.
* `Published2.Links.Penner.exists_isCounterclockwise_iff`: the sides and a diagonal may have any
  positive lambda lengths.
-/

namespace Published2.Links.Penner

open Matrix Published2.Penner Hyperbolic

/-- The centres of the horocycles of the four vectors are different and follow each other
counterclockwise. -/
def IsCounterclockwise (v : Fin 4 → Fin 2 → ℝ) : Prop :=
  ∀ i j k : Fin 4, i < j → j < k →
    0 < det (of ![v i, v j]) * det (of ![v j, v k]) * det (of ![v k, v i])

/-- The shear parameter of the side between the vertices `0` and `2` that two ideal triangles have
in common, for the ideal quadrilateral whose vertices are the centres of the horocycles of four
vectors: the official cross-ratio of the vertices. -/
noncomputable def shearParameter (v : Fin 4 → Fin 2 → ℝ) : ℂ :=
  let z i := (horocycleCentre (v i)).map (fun x : ℝ => (x : ℂ))
  shearBendRatio (z 2) (z 0) (z 1) (z 3)

variable {v : Fin 4 → Fin 2 → ℝ}

/-- Homogeneous coordinates of the centre of the horocycle of a vector. -/
private theorem exists_homogeneousCoord_eq (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ homogeneousCoord ((horocycleCentre v).map (fun x : ℝ => (x : ℂ))) =
      ((v 0 : ℂ) / c, (v 1 : ℂ) / c) := by
  by_cases h : v 1 = 0
  · have h0 : v 0 ≠ 0 := fun h0 => hv (funext fun i => by fin_cases i <;> assumption)
    refine ⟨v 0, h0, ?_⟩
    rw [horocycleCentre, if_pos h, OnePoint.map_infty, h, div_self (Complex.ofReal_ne_zero.2 h0)]
    simp [homogeneousCoord]
  · refine ⟨v 1, h, ?_⟩
    rw [horocycleCentre, if_neg h, OnePoint.map_some, div_self (Complex.ofReal_ne_zero.2 h)]
    simp [homogeneousCoord]

/-- The determinant of two vectors changes its sign with their order. -/
private theorem det_swap (v w : Fin 2 → ℝ) : det (of ![v, w]) = -det (of ![w, v]) := by
  simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one]
  ring

/-- **The shear parameter in terms of lambda lengths** is `ac / bd` for the sides `a`, `b`, `c`, `d`
of the quadrilateral, one after the other. -/
theorem shearParameter_eq (h : IsCounterclockwise v) : shearParameter v =
    ((|det (of ![v 0, v 1])| * |det (of ![v 2, v 3])| /
      (|det (of ![v 1, v 2])| * |det (of ![v 3, v 0])|) : ℝ) : ℂ) := by
  have h0 := h 0 1 2 (by decide) (by decide)
  have h1 := h 1 2 3 (by decide) (by decide)
  have h2 := h 0 2 3 (by decide) (by decide)
  have hz : ∀ w : Fin 2 → ℝ, det (of ![0, w]) = 0 ∧ det (of ![w, 0]) = 0 := fun w => by
    simp [det_fin_two]
  have hv (i : Fin 4) : v i ≠ 0 := fun e => by
    fin_cases i
    · simp [show v 0 = 0 from e, hz] at h0
    · simp [show v 1 = 0 from e, hz] at h0
    · simp [show v 2 = 0 from e, hz] at h0
    · simp [show v 3 = 0 from e, hz] at h1
  choose c hc hcv using fun i => exists_homogeneousCoord_eq (v i) (hv i)
  have hb (i j : Fin 4) : idealBracket ((horocycleCentre (v i)).map fun x : ℝ => (x : ℂ))
      ((horocycleCentre (v j)).map fun x : ℝ => (x : ℂ)) =
      (det (of ![v i, v j]) / (c i * c j) : ℝ) := by
    rw [idealBracket, hcv, hcv, det_fin_two]
    simp only [of_apply, cons_val_zero, cons_val_one]
    push_cast
    ring
  have hneg : det (of ![v 0, v 1]) * det (of ![v 2, v 3]) /
      (det (of ![v 1, v 2]) * det (of ![v 3, v 0])) < 0 := by
    rw [div_neg_iff, ← mul_neg_iff]
    rw [det_swap (v 2) (v 0)] at h0
    by_contra hn
    nlinarith [mul_pos h0 h2, mul_nonneg (sq_nonneg (det (of ![v 0, v 2]))) (not_lt.1 hn)]
  rw [← abs_mul, ← abs_mul, ← abs_div, abs_of_neg hneg]
  simp only [shearParameter, shearBendRatio]
  rw [hb, hb, hb, hb, det_swap (v 1) (v 0), det_swap (v 3) (v 2)]
  norm_cast
  have c0 := hc 0
  have c1 := hc 1
  have c2 := hc 2
  have c3 := hc 3
  field_simp

/-- **The lambda lengths of the sides and a diagonal** of an ideal quadrilateral with horocycles may
be any positive numbers. -/
theorem exists_isCounterclockwise_iff {a b c d e : ℝ} : (∃ v, IsCounterclockwise v ∧
      |det (of ![v 0, v 1])| = a ∧ |det (of ![v 1, v 2])| = b ∧ |det (of ![v 2, v 3])| = c ∧
      |det (of ![v 3, v 0])| = d ∧ |det (of ![v 0, v 2])| = e) ↔
        0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e := by
  constructor
  · rintro ⟨v, hv, rfl, rfl, rfl, rfl, rfl⟩
    have h := (hv 0 1 2 (by decide) (by decide)).ne'
    have h' := (hv 0 2 3 (by decide) (by decide)).ne'
    simp only [mul_ne_zero_iff] at h h'
    simp [h, h']
  rintro ⟨ha, hb, hc, hd, he⟩
  refine ⟨![![e, 0], ![-b, a / e], ![0, 1], ![c, d / e]], fun i j k hij hjk => ?_, ?_⟩
  · have key : 0 < e * (a / e) * (b * (d / e) + a / e * c) * (d / e * e) := by positivity
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first
      | exact absurd hij (by decide)
      | exact absurd hjk (by decide)
      | simp [det_fin_two]
    · positivity
    · linarith
    · positivity
    · positivity
  · simp [det_fin_two, abs_of_pos, ha, hb, hc, hd, he, mul_div_cancel₀, he.ne']

end Published2.Links.Penner
