import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Sums of products of sines for `su(3)`

The weights of the representation of dimension three have the Dynkin labels `(1, 0)`, `(-1, 1)` and
`(0, -1)` (`stepX`, `stepY`).  With the angles `p`, `r` of a label, the product
`sin p * sin r * sin (p + r)` is proportional to its quantum dimension.

* `sum_sineTriple`: the orthogonality relations between quotients of such products.
* `sineTriple_mul_sineTriple`: the relation between the dimensions of four labels around a square.
-/

open Real

namespace Published2.SuThree

/-- The first Dynkin labels of the weights of the representation of dimension three. -/
def stepX : Fin 3 → ℤ := ![1, -1, 0]

/-- The second Dynkin labels of these weights. -/
def stepY : Fin 3 → ℤ := ![0, 1, -1]

/-- The product of sines that is proportional to the quantum dimension. -/
noncomputable def sineTriple (p r : ℝ) : ℝ := sin p * sin r * sin (p + r)

/-- The angle between the weights `i` and `j` at a label with the angles `p`, `r`, shifted by `t`.
-/
noncomputable def axialAngle (p r t : ℝ) (i j : Fin 3) : ℝ :=
  ![p + r, r, 0] j - ![p + r, r, 0] i + t

variable {p r t : ℝ}

theorem sum_sineTriple (ht : sin t ≠ 0) {i i' : Fin 3}
    (hi : sineTriple (p - stepX i * t) (r - stepY i * t) ≠ 0)
    (hi' : sineTriple (p - stepX i' * t) (r - stepY i' * t) ≠ 0) :
    ∑ j, sineTriple (p + stepX j * t) (r + stepY j * t) /
        (sin (axialAngle p r t i j) * sin (axialAngle p r t i' j)) =
      if i = i' then sineTriple p r ^ 2 /
        (sineTriple (p - stepX i * t) (r - stepY i * t) * sin t ^ 2) else 0 := by
  have e1 : sin (p + t + r) = sin (p + r + t) := by ring_nf
  have e2 : sin (p + (r + t)) = sin (p + r + t) := by ring_nf
  have e3 : sin (p - t + r) = sin (p + r - t) := by ring_nf
  have e4 : sin (p + (r - t)) = sin (p + r - t) := by ring_nf
  have e6 : sin (-p + t) = -sin (p - t) := by rw [← sin_neg]; ring_nf
  have e7 : sin (-r + t) = -sin (r - t) := by rw [← sin_neg]; ring_nf
  have e8 : sin (-r - p + t) = -sin (p + r - t) := by rw [← sin_neg]; ring_nf
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases i' <;>
    simp [sineTriple, stepX, stepY, axialAngle, e1, e2, e3, e4, e6, e7, e8,
      ← sub_eq_add_neg] at hi hi' ⊢ <;>
    obtain ⟨⟨_, _⟩, _⟩ := hi <;> obtain ⟨⟨_, _⟩, _⟩ := hi' <;> field_simp <;>
    have hp := sin_sq_add_cos_sq p <;> have hr := sin_sq_add_cos_sq r <;>
    have ht := sin_sq_add_cos_sq t <;> clear * - hp hr ht <;>
    simp only [sin_add, sin_sub, cos_add] <;> generalize sin p = a at * <;>
    generalize cos p = b at * <;> generalize sin r = c at * <;> generalize cos r = d at * <;>
    generalize sin t = e at * <;> generalize cos t = f at * <;> grind

theorem sin_axialAngle_ne_zero (ht : sin t ≠ 0) {i : Fin 3} (j : Fin 3)
    (hi : sineTriple (p - stepX i * t) (r - stepY i * t) ≠ 0) : sin (axialAngle p r t i j) ≠ 0 := by
  have e2 : sin (p + (r + t)) = sin (p + r + t) := by ring_nf
  have e3 : sin (p - t + r) = sin (p + r - t) := by ring_nf
  have e6 : sin (-p + t) = -sin (p - t) := by rw [← sin_neg]; ring_nf
  have e7 : sin (-r + t) = -sin (r - t) := by rw [← sin_neg]; ring_nf
  have e8 : sin (-r - p + t) = -sin (p + r - t) := by rw [← sin_neg]; ring_nf
  fin_cases i <;> fin_cases j <;>
    simp [sineTriple, stepX, stepY, axialAngle, e2, e3, e6, e7, e8, ← sub_eq_add_neg] at hi ⊢ <;>
    tauto

theorem sineTriple_mul_sineTriple {i j : Fin 3} (hij : i ≠ j)
    (hi : sineTriple (p - stepX i * t) (r - stepY i * t) ≠ 0)
    (hj : sineTriple (p + stepX j * t) (r + stepY j * t) ≠ 0) :
    sineTriple (p + stepX j * t - stepX i * t) (r + stepY j * t - stepY i * t) * sineTriple p r /
        (sineTriple (p + stepX j * t) (r + stepY j * t) *
          sineTriple (p - stepX i * t) (r - stepY i * t)) =
      1 - sin t ^ 2 / sin (axialAngle p r t i j) ^ 2 := by
  have e1 : sin (p + t + r) = sin (p + r + t) := by ring_nf
  have e2 : sin (p + (r + t)) = sin (p + r + t) := by ring_nf
  have e3 : sin (p - t + r) = sin (p + r - t) := by ring_nf
  have e4 : sin (p + (r - t)) = sin (p + r - t) := by ring_nf
  have e5 : sin (p - t + (r - t)) = sin (p + r - t - t) := by ring_nf
  have e6 : sin (p + t + (r + t)) = sin (p + r + t + t) := by ring_nf
  have e7 : sin (-p + t) = -sin (p - t) := by rw [← sin_neg]; ring_nf
  have e8 : sin (-r + t) = -sin (r - t) := by rw [← sin_neg]; ring_nf
  have e9 : sin (-r - p + t) = -sin (p + r - t) := by rw [← sin_neg]; ring_nf
  fin_cases i <;> fin_cases j <;>
    simp [sineTriple, stepX, stepY, axialAngle, e1, e2, e3, e4, e5, e6, e7, e8, e9,
      ← sub_eq_add_neg] at hij hi hj ⊢ <;>
    obtain ⟨⟨_, _⟩, _⟩ := hi <;> obtain ⟨⟨_, _⟩, _⟩ := hj <;> field_simp <;>
    have hp := sin_sq_add_cos_sq p <;> have hr := sin_sq_add_cos_sq r <;>
    have ht := sin_sq_add_cos_sq t <;> clear * - hp hr ht <;>
    simp only [sin_add, sin_sub, cos_add, cos_sub] <;> generalize sin p = a at * <;>
    generalize cos p = b at * <;> generalize sin r = c at * <;> generalize cos r = d at * <;>
    generalize sin t = e at * <;> generalize cos t = f at * <;> grind

end Published2.SuThree
