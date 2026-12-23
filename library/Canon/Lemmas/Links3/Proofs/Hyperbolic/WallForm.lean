/-
Oriented planes of hyperbolic 3-space and the Minkowski form.
-/
import Canon.Geometry.Hyperbolic.ThickThin
import Canon.Lemmas.Hyperbolic.Reflection.Wall

/-!
# Oriented planes as unit vectors of Minkowski space

An oriented plane `Hyperbolic.Wall` of hyperbolic 3-space has two real coefficients and a complex
one. Linear coordinates turn it into a vector of length one for the official Minkowski form on `ℝ⁴`,
and the product `Hyperbolic.Wall.inner` of two planes into that form. With the points of the
half-space placed on the hyperboloid, the form also gives the function whose zero set is the plane.

## Main results

* `Published3.Links.Wall.inner_eq_minkowskiForm`: the two products agree.
* `Published3.Links.Wall.wallEquiv`: the oriented planes are the vectors of length one.
* `Published3.Links.Wall.value_eq_minkowskiForm`: the function of a plane.
-/

noncomputable section

namespace Published3.Links.Wall

open Hyperbolic Hyperboloid

/-- The vector of Minkowski space of an oriented plane. -/
def vector (u : Wall) : Fin (3 + 1) → ℝ := ![-(u.a + u.d) / 2, (u.a - u.d) / 2, u.b.re, u.b.im]

/-- **The product of two oriented planes** is the official Minkowski form of their vectors. -/
theorem inner_eq_minkowskiForm (u v : Wall) : u.inner v = minkowskiForm (vector u) (vector v) := by
  simp [Wall.inner, minkowskiForm, vector, Fin.sum_univ_succ]
  ring

/-- The length of a vector of Minkowski space in the coordinates of oriented planes. -/
private theorem minkowskiForm_self (v : Fin (3 + 1) → ℝ) :
    minkowskiForm v v = Complex.normSq ⟨v 2, v 3⟩ - (v 1 - v 0) * -(v 0 + v 1) := by
  simp [minkowskiForm, Fin.sum_univ_succ, Complex.normSq]
  ring

/-- **Oriented planes** of hyperbolic 3-space are the vectors of length one of Minkowski space. -/
def wallEquiv : Wall ≃ {v : Fin (3 + 1) → ℝ // minkowskiForm v v = 1} where
  toFun u := ⟨vector u, by
    rw [minkowskiForm_self, ← u.normal]
    simp only [vector, Matrix.cons_val]
    ring⟩
  invFun v := ⟨v.1 1 - v.1 0, ⟨v.1 2, v.1 3⟩, -(v.1 0 + v.1 1), by rw [← minkowskiForm_self, v.2]⟩
  left_inv u := by
    ext <;> simp only [vector, Matrix.cons_val] <;> ring
  right_inv v := by
    ext i
    fin_cases i <;> simp [vector]
    ring

/-- The point of the hyperboloid of a point of the upper half-space. -/
def pointVector (p : Hyperbolic.UpperHalfSpace) : Fin (3 + 1) → ℝ :=
  ![(Wall.coordN p + Wall.coordD p) / 2, (Wall.coordN p - Wall.coordD p) / 2, (Wall.coordW p).re,
    (Wall.coordW p).im]

/-- It lies on the official upper sheet. -/
theorem pointVector_mem_upperSheet (p : Hyperbolic.UpperHalfSpace) :
    pointVector p ∈ upperSheet 3 := by
  have ht := p.t_pos
  have hN : Wall.coordN p * Wall.coordD p = Complex.normSq (Wall.coordW p) + 1 := by
    rw [Wall.coordN, Wall.coordD, Wall.coordW, map_div₀, Complex.normSq_ofReal]
    field_simp
  refine ⟨?_, ?_⟩
  · rw [minkowskiForm_self]
    simp only [pointVector, Matrix.cons_val]
    linear_combination -hN
  · have h := Complex.normSq_nonneg p.z
    simp only [pointVector, Matrix.cons_val, Wall.coordN, Wall.coordD]
    positivity

/-- The function of an oriented plane, positive on its positive side, is twice the official
Minkowski form with the vector of the plane. -/
theorem value_eq_minkowskiForm (u : Wall) (p : Hyperbolic.UpperHalfSpace) :
    u.value p = 2 * minkowskiForm (vector u) (pointVector p) := by
  simp [Wall.value, minkowskiForm, vector, pointVector, Fin.sum_univ_succ]
  ring

end Published3.Links.Wall
