/-
The coordinates along an orbit from a zero of index one to a zero of index two.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Cancel.Proofs.Box

/-!
# Coordinates along an orbit from index one to index two

On the axis of a pair the speed is `-u (1 + u)`.  Then `(1 + u) / (-u)` grows and `-u / (1 + u)`
shrinks at unit rate, so that in terms of the first the coordinates `(u, x)` of a pair are linear
coordinates at a zero of index one and in terms of the second at one of index two.  The part of a
point across the flow is kept along the orbits.

## Main definitions

* `FloerTheory.NegativeDefinite.riseCoord`, `FloerTheory.NegativeDefinite.fallCoord`: the two linear
  coordinates of the axis.
* `FloerTheory.NegativeDefinite.acrossFlow`: the part of a point across the flow.
* `FloerTheory.NegativeDefinite.lowerCoords`, `FloerTheory.NegativeDefinite.upperCoords`: the
  coordinates at the two zeros.
-/

noncomputable section

open Set Filter Canon Canon.MorseDynamics
open scoped Manifold ContDiff Topology

namespace FloerTheory.NegativeDefinite

/-- The speed on the axis. -/
def axisSpeed (u : ℝ) : ℝ := -(u * (1 + u))

/-- The rates off the axis. -/
def pairRate : Fin 4 → ℝ := ![0, -1, 1, 1]

/-- The coordinate of the axis which grows at unit rate. -/
def riseCoord (u : ℝ) : ℝ := (1 + u) / -u

/-- The coordinate of the axis which shrinks at unit rate. -/
def fallCoord (u : ℝ) : ℝ := -u / (1 + u)

/-- A point near the axis flown to the middle of the orbit, without its coordinate along it. -/
def acrossFlow (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[riseCoord (y 0) * y 1, y 2 / riseCoord (y 0), y 3 / riseCoord (y 0)]

/-- The coordinates at index one of a point of the middle section. -/
def lowerSection (ρ : ℝ) (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[z 0, ρ, z 1, z 2]

/-- The coordinates at index two of a point of the section. -/
def upperSection (r a c : ℝ) (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[r, a * z 0, c * z 1, c * z 2]

/-- The coordinates at index one, delayed by `k`. -/
def lowerCoords (ρ k : ℝ) (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[Real.exp (-k) * y 1, Real.exp k * (ρ * riseCoord (y 0)), Real.exp k * y 2, Real.exp k * y 3]

/-- The coordinates at index two, `T` being the time of transit. -/
def upperCoords (r T a c : ℝ) (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[r * Real.exp T * fallCoord (y 0), a * Real.exp T * y 1, c * Real.exp (-T) * y 2,
    c * Real.exp (-T) * y 3]

variable {u ρ r T a c k t : ℝ} {y : EuclideanSpace ℝ (Fin 4)}

/-- The rates are signs. -/
theorem pairRate_sign : ∀ l, l ≠ 0 → pairRate l = 1 ∨ pairRate l = -1 := by
  intro l hl
  fin_cases l <;> simp [pairRate] at hl ⊢

/-- The squared shrinking part. -/
theorem part_neg_pairRate : part (-1) pairRate y = y 1 ^ 2 := by
  rw [part, Fin.sum_univ_four]
  simp [pairRate, show ¬(1 : ℝ) = -1 by norm_num]

/-- The squared growing part. -/
theorem part_one_pairRate : part 1 pairRate y = y 2 ^ 2 + y 3 ^ 2 := by
  rw [part, Fin.sum_univ_four]
  simp [pairRate, show ¬(-1 : ℝ) = 1 by norm_num]

/-- The linear flow of index one. -/
theorem linFlow_one (t x₀ x₁ x₂ x₃ : ℝ) : linFlow 1 t (!₂[x₀, x₁, x₂, x₃] : EuclideanSpace ℝ (Fin 4))
    = !₂[Real.exp (-t) * x₀, Real.exp t * x₁, Real.exp t * x₂, Real.exp t * x₃] := by
  ext l
  fin_cases l <;> simp [morseSign]

/-- The linear flow of index two. -/
theorem linFlow_two (t x₀ x₁ x₂ x₃ : ℝ) : linFlow 2 t (!₂[x₀, x₁, x₂, x₃] : EuclideanSpace ℝ (Fin 4))
    = !₂[Real.exp (-t) * x₀, Real.exp (-t) * x₁, Real.exp t * x₂, Real.exp t * x₃] := by
  ext l
  fin_cases l <;> simp [morseSign]

/-- The growing coordinate is positive between the zeros. -/
theorem riseCoord_pos (hu : u ∈ Ioo (-1) 0) : 0 < riseCoord u :=
  div_pos (by linarith [hu.1]) (by linarith [hu.2])

/-- The growing coordinate is not positive below the lower zero. -/
theorem riseCoord_nonpos (hu : u ≤ -1) : riseCoord u ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- The shrinking coordinate is not positive above the upper zero. -/
theorem fallCoord_nonpos (hu : 0 ≤ u) : fallCoord u ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- The coordinates of the axis determine the point below zero. -/
theorem eq_of_riseCoord_eq {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (h : riseCoord u = riseCoord v) :
    u = v := by
  simp only [riseCoord] at h
  field_simp at h
  linarith

/-- The coordinates of the axis determine the point above minus one. -/
theorem eq_of_fallCoord_eq {u v : ℝ} (hu : 1 + u ≠ 0) (hv : 1 + v ≠ 0)
    (h : fallCoord u = fallCoord v) : u = v := by
  simp only [fallCoord] at h
  field_simp at h
  linarith

/-- Between the zeros a point is the section flown for the time of its growing coordinate. -/
theorem lowerCoords_eq_linFlow (hu : y 0 ∈ Ioo (-1) 0) : lowerCoords ρ k y =
    linFlow 1 (Real.log (riseCoord (y 0)) + k) (lowerSection ρ (acrossFlow y)) := by
  have hg := riseCoord_pos hu
  rw [lowerSection, linFlow_one, lowerCoords, neg_add, Real.exp_add, Real.exp_add,
    Real.exp_neg (Real.log _), Real.exp_log hg]
  ext l
  fin_cases l <;> simp [acrossFlow] <;> field_simp

/-- The same at index two. -/
theorem upperCoords_eq_linFlow (hu : y 0 ∈ Ioo (-1) 0) : upperCoords r T a c y =
    linFlow 2 (Real.log (riseCoord (y 0)) - T) (upperSection r a c (acrossFlow y)) := by
  have hg := riseCoord_pos hu
  have e : fallCoord (y 0) = (riseCoord (y 0))⁻¹ := by rw [riseCoord, fallCoord, inv_div]
  rw [upperSection, linFlow_two, upperCoords, neg_sub, Real.exp_sub, Real.exp_sub,
    Real.exp_neg T, Real.exp_log hg, e]
  ext l
  fin_cases l <;> simp [acrossFlow] <;> field_simp

/-- The orbit in the coordinates of the pair, read by the growing coordinate. -/
def riseOrbit (y : EuclideanSpace ℝ (Fin 4)) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[-(1 + riseCoord (y 0) * Real.exp t)⁻¹, Real.exp (-t) * y 1, Real.exp t * y 2,
    Real.exp t * y 3]

/-- The same read by the shrinking coordinate. -/
def fallOrbit (y : EuclideanSpace ℝ (Fin 4)) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[-(fallCoord (y 0) * Real.exp (-t)) / (1 + fallCoord (y 0) * Real.exp (-t)),
    Real.exp (-t) * y 1, Real.exp t * y 2, Real.exp t * y 3]

/-- A point off the upper zero is on its orbit. -/
theorem one_add_riseCoord (hu : u ≠ 0) : 1 + riseCoord u = -u⁻¹ := by
  simp only [riseCoord]
  field_simp
  ring

/-- A point off the lower zero is on its orbit. -/
theorem one_add_fallCoord (hu : 1 + u ≠ 0) : 1 + fallCoord u = (1 + u)⁻¹ := by
  simp only [fallCoord]
  field_simp
  ring

/-- The orbit starts at the point with the velocity of the pair. -/
theorem hasDerivAt_riseOrbit (hu : y 0 ≠ 0) :
    riseOrbit y 0 = y ∧ HasDerivAt (riseOrbit y) (pairVel axisSpeed pairRate y) 0 := by
  have h1 := one_add_riseCoord hu
  refine ⟨?_, ?_⟩
  · ext l
    fin_cases l <;> simp [riseOrbit, h1]
  have h : HasDerivAt (fun t => ![-(1 + riseCoord (y 0) * Real.exp t)⁻¹, Real.exp (-t) * y 1,
      Real.exp t * y 2, Real.exp t * y 3]) (fun l => pairVel axisSpeed pairRate y l) 0 := by
    refine hasDerivAt_pi.2 fun l => ?_
    have he := Real.hasDerivAt_exp 0
    have hen : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-0) * -1) 0 :=
      (hasDerivAt_neg 0).exp
    fin_cases l
    · refine ((((he.const_mul (riseCoord (y 0))).const_add 1).fun_inv (by simp [h1, hu])).neg
        ).congr_deriv ?_
      show _ = pairVel axisSpeed pairRate y 0
      rw [pairVel_apply_zero, axisSpeed]
      simp only [Real.exp_zero, mul_one]
      rw [h1, riseCoord]
      field_simp
    all_goals
      simp only [pairVel, pairRate]
    · exact (hen.mul_const (y 1)).congr_deriv (by simp)
    · exact (he.mul_const (y 2)).congr_deriv (by simp)
    · exact (he.mul_const (y 3)).congr_deriv (by simp)
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 h

/-- The same for the other reading. -/
theorem hasDerivAt_fallOrbit (hu : 1 + y 0 ≠ 0) :
    fallOrbit y 0 = y ∧ HasDerivAt (fallOrbit y) (pairVel axisSpeed pairRate y) 0 := by
  have h1 := one_add_fallCoord hu
  refine ⟨?_, ?_⟩
  · ext l
    fin_cases l <;> simp [fallOrbit, h1]
    simp only [fallCoord]
    field_simp
  have h : HasDerivAt (fun t => ![-(fallCoord (y 0) * Real.exp (-t)) /
      (1 + fallCoord (y 0) * Real.exp (-t)), Real.exp (-t) * y 1,
      Real.exp t * y 2, Real.exp t * y 3]) (fun l => pairVel axisSpeed pairRate y l) 0 := by
    refine hasDerivAt_pi.2 fun l => ?_
    have he := Real.hasDerivAt_exp 0
    have hen : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-0) * -1) 0 :=
      (hasDerivAt_neg 0).exp
    fin_cases l
    · refine ((hen.const_mul (fallCoord (y 0))).neg.fun_div
        ((hen.const_mul (fallCoord (y 0))).const_add 1) (by simp [h1, hu])).congr_deriv ?_
      show _ = pairVel axisSpeed pairRate y 0
      rw [pairVel_apply_zero, axisSpeed]
      simp only [Pi.neg_apply, neg_zero, Real.exp_zero, mul_one]
      rw [h1, fallCoord]
      field_simp
      ring
    all_goals
      simp only [pairVel, pairRate]
    · exact (hen.mul_const (y 1)).congr_deriv (by simp)
    · exact (he.mul_const (y 2)).congr_deriv (by simp)
    · exact (he.mul_const (y 3)).congr_deriv (by simp)
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 h

/-- Along the orbit the part across the flow stays. -/
theorem acrossFlow_riseOrbit (ht : 1 + riseCoord (y 0) * Real.exp t ≠ 0) :
    acrossFlow (riseOrbit y t) = acrossFlow y ∧
      riseCoord (riseOrbit y t 0) = riseCoord (y 0) * Real.exp t := by
  have hg : riseCoord (riseOrbit y t 0) = riseCoord (y 0) * Real.exp t := by
    show riseCoord (-(1 + riseCoord (y 0) * Real.exp t)⁻¹) = _
    generalize riseCoord (y 0) * Real.exp t = g at ht ⊢
    simp only [riseCoord]
    field_simp
    ring
  refine ⟨?_, hg⟩
  ext l
  have h1 : riseOrbit y t 1 = Real.exp (-t) * y 1 := rfl
  have h2 : riseOrbit y t 2 = Real.exp t * y 2 := rfl
  have h3 : riseOrbit y t 3 = Real.exp t * y 3 := rfl
  fin_cases l <;> simp [acrossFlow, hg, h1, h2, h3, Real.exp_neg] <;> field_simp

/-- Along the orbit the coordinates at index one flow linearly, as far as the delay allows. -/
theorem lowerCoords_riseOrbit (ht : 1 + riseCoord (y 0) * Real.exp t ≠ 0)
    (k' : ℝ) : lowerCoords ρ k' (riseOrbit y t) = linFlow 1 (t + (k' - k)) (lowerCoords ρ k y) := by
  have hg := (acrossFlow_riseOrbit ht).2
  rw [lowerCoords, lowerCoords, linFlow_one, hg]
  ext l
  fin_cases l <;> simp [riseOrbit, Real.exp_add, Real.exp_sub, Real.exp_neg] <;> field_simp

/-- Along the orbit the coordinates at index two flow linearly. -/
theorem upperCoords_fallOrbit
    (ht : 1 + fallCoord (y 0) * Real.exp (-t) ≠ 0) :
    upperCoords r T a c (fallOrbit y t) = linFlow 2 t (upperCoords r T a c y) := by
  have hg : fallCoord (fallOrbit y t 0) = fallCoord (y 0) * Real.exp (-t) := by
    show fallCoord (-(fallCoord (y 0) * Real.exp (-t)) /
      (1 + fallCoord (y 0) * Real.exp (-t))) = _
    generalize fallCoord (y 0) * Real.exp (-t) = g at ht ⊢
    simp only [fallCoord]
    field_simp
    ring
  rw [upperCoords, upperCoords, linFlow_two, hg]
  ext l
  fin_cases l <;> simp [fallOrbit] <;> ring

end FloerTheory.NegativeDefinite
