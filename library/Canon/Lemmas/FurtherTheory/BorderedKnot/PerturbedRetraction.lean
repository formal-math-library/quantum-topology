/-
The homological perturbation of a retraction in a differential ring of characteristic two.
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Abel

/-!
# A perturbed retraction in a differential ring

In a ring of characteristic two with a derivation `δ`, let `E` be a part of a twisted differential
`N + E`, and let `B` invert it up to an idempotent `P`.  The series `A = N + N B N + ⋯` turns this
into a retraction of the whole, by the identities of homological perturbation.

## Main results

* `FurtherTheory.Perturbation.boundary_series`: the boundary of the series.
* `FurtherTheory.Perturbation.retraction`: the identities of the perturbed retraction.
-/

namespace FurtherTheory.Perturbation

variable {R : Type*} [Ring R] {E B P U A N : R} {δ : R →+ R}

/-- Elements of a ring of characteristic two whose sum is zero are equal. -/
theorem eq_of_add_eq_zero (h2 : ∀ x : R, x + x = 0) {x y : R} (h : x + y = 0) : x = y := by
  rw [eq_neg_of_add_eq_zero_left h, neg_eq_of_add_eq_zero_left (h2 y)]

/-- The series can be built from the right. -/
theorem series_right (h2 : ∀ x : R, x + x = 0) (hu : ∀ Z, Z = N * B * Z → Z = 0)
    (hA : A + N + N * B * A = 0) : A + N + A * B * N = 0 := by
  refine hu _ (eq_of_add_eq_zero h2 ?_)
  rw [show A + N + A * B * N + N * B * (A + N + A * B * N) =
    (A + N + N * B * A) + (A + N + N * B * A) * (B * N) by
      refine eq_of_add_eq_zero h2 ?_
      simp only [mul_add, add_mul, mul_assoc]
      abel_nf
      simp only [two_zsmul, h2], hA, zero_mul, add_zero]

/-- The boundary of the series. -/
theorem boundary_series (h2 : ∀ x : R, x + x = 0) (hδ : ∀ a b, δ (a * b) = δ a * b + a * δ b)
    (hu : ∀ Z, Z = N * B * Z → Z = 0) (hA : A + N + N * B * A = 0)
    (hN : δ N + N * N + N * E + E * N = 0) (hB : δ B = 0) (hU : E * B + B * E + P + U = 0)
    (hUA : U * A = A) : δ A + E * A + A * E + A * P * A = 0 := by
  have hd := congrArg δ hA
  simp only [map_add, map_zero, hδ, hB, mul_zero, add_zero] at hd
  refine hu _ (eq_of_add_eq_zero h2 ?_)
  rw [show δ A + E * A + A * E + A * P * A + N * B * (δ A + E * A + A * E + A * P * A) =
    (δ A + δ N + (δ N * B * A + N * B * δ A)) +
    (δ N + N * N + N * E + E * N) * (1 + B * A) + (A + N + N * B * A) * (E + P * A) +
    N * (A + N + N * B * A) + E * (A + N + N * B * A) + N * (E * B + B * E + P + U) * A +
    (N * (U * A) + N * A) by
      refine eq_of_add_eq_zero h2 ?_
      simp only [mul_add, add_mul, mul_assoc, mul_one]
      abel_nf
      simp only [two_zsmul, h2], hd, hN, hA, hU, hUA, h2]
  simp

/-- The perturbed retraction: the inclusion and the projection are closed, their composite on the
retract is its unit, and the other composite is homotopic to the unit. -/
theorem retraction (h2 : ∀ x : R, x + x = 0) (hδ : ∀ a b, δ (a * b) = δ a * b + a * δ b)
    (hB : δ B = 0) (hP : δ P = 0) (hK : δ A + E * A + A * E + A * P * A = 0)
    (hA : A + N + N * B * A = 0) (hA' : A + N + A * B * N = 0)
    (hU : E * B + B * E + P + U = 0) (hUA : U * A = A) (hAU : A * U = A) (hPE : P * E = 0)
    (hEP : E * P = 0) (hPB : P * B = 0) (hBP : B * P = 0) (hBB : B * B = 0) (hPP : P * P = P) :
    δ (P + P * A * B) + (P * A * P * (P + P * A * B) + (P + P * A * B) * (N + E)) = 0 ∧
      δ (P + B * A * P) + ((N + E) * (P + B * A * P) + (P + B * A * P) * (P * A * P)) = 0 ∧
      (P + P * A * B) * (P + B * A * P) = P ∧
      (P + B * A * P) * (P + P * A * B) + U =
        δ (B + B * A * B) + ((N + E) * (B + B * A * B) + (B + B * A * B) * (N + E)) := by
  have hPx : ∀ x, P * (P * x) = P * x := fun x => by rw [← mul_assoc, hPP]
  refine ⟨?_, ?_, ?_, eq_of_add_eq_zero h2 ?_⟩
  · rw [show δ (P + P * A * B) + (P * A * P * (P + P * A * B) + (P + P * A * B) * (N + E)) =
      P * (δ A + E * A + A * E + A * P * A) * B + P * (A + N + A * B * N) +
        P * A * (E * B + B * E + P + U) + (P * (A * U) + P * A) by
      refine eq_of_add_eq_zero h2 ?_
      have hPEx : ∀ x, P * (E * x) = 0 := fun x => by rw [← mul_assoc, hPE, zero_mul]
      simp only [map_add, hδ, hP, hB, mul_add, add_mul, mul_assoc, zero_mul, mul_zero, zero_add,
        add_zero, hPx, hPEx, hPP, hPE]
      abel_nf
      simp only [two_zsmul, h2], hK, hA', hU, hAU, h2]
    simp
  · rw [show δ (P + B * A * P) + ((N + E) * (P + B * A * P) + (P + B * A * P) * (P * A * P)) =
      B * (δ A + E * A + A * E + A * P * A) * P + (A + N + N * B * A) * P +
        (E * B + B * E + P + U) * A * P + (U * A * P + A * P) by
      refine eq_of_add_eq_zero h2 ?_
      simp only [map_add, hδ, hP, hB, mul_add, add_mul, mul_assoc, zero_mul, mul_zero, zero_add,
        add_zero, hPx, hEP]
      abel_nf
      simp only [two_zsmul, h2], hK, hA, hU, hUA, h2]
    simp
  · have hPBx : ∀ x, P * (B * x) = 0 := fun x => by rw [← mul_assoc, hPB, zero_mul]
    have hBBx : ∀ x, B * (B * x) = 0 := fun x => by rw [← mul_assoc, hBB, zero_mul]
    simp only [mul_add, add_mul, mul_assoc, hPP, hPBx, hBP, hBBx, mul_zero, add_zero]
  · rw [show (P + B * A * P) * (P + P * A * B) + U + (δ (B + B * A * B) +
        ((N + E) * (B + B * A * B) + (B + B * A * B) * (N + E))) =
      (A + N + N * B * A) * B + B * (A + N + A * B * N) +
        B * (δ A + E * A + A * E + A * P * A) * B + (E * B + B * E + P + U) +
        (E * B + B * E + P + U) * A * B + B * A * (E * B + B * E + P + U) +
        (U * A * B + A * B) + (B * (A * U) + B * A) by
      refine eq_of_add_eq_zero h2 ?_
      simp only [map_add, hδ, hB, mul_add, add_mul, mul_assoc, zero_mul, mul_zero, zero_add,
        add_zero, hPx, hPP]
      abel_nf
      simp only [two_zsmul, h2], hK, hA, hA', hU, hAU, hUA, h2, h2]
    simp

end FurtherTheory.Perturbation
