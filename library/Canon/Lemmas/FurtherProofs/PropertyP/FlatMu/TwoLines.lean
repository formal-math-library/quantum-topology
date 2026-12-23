/-
A sum of two terms that lie nearly in orthogonal complex lines of the quaternions.
-/
import Mathlib.Analysis.Quaternion

/-!
# Two complex lines

If the unit quaternion `T` commutes with `X` and `Y` and anticommutes with `J`, then `X` and `Y * J`
lie in orthogonal planes, so neither is longer than their sum.  Here the relations hold up to a
small error, and `X` and `Y` are products of points of chords from `1` to unit quaternions.

## Main results

* `FurtherProofs.PropertyP.norm_le_norm_add_mul`
* `FurtherProofs.PropertyP.norm_add_one_le`, `FurtherProofs.PropertyP.one_le_norm_add`
-/

open Set
open scoped Quaternion

namespace FurtherProofs.PropertyP

variable {T U V J X Y : ℍ[ℝ]} {ε δ a : ℝ}

/-- Neither of two terms in nearly orthogonal planes is longer than their sum. -/
theorem norm_le_norm_add_mul (hT : ‖T‖ = 1) (hJ : ‖J‖ = 1) (hY : ‖Y‖ ≤ 1)
    (hTX : ‖T * X - X * T‖ ≤ δ) (hTY : ‖T * Y - Y * T‖ ≤ δ) (hTJ : ‖T * J + J * T‖ ≤ ε) :
    ‖X‖ ≤ ‖X + Y * J‖ + (δ + ε / 2) ∧ ‖Y‖ ≤ ‖X + Y * J‖ + (δ + ε / 2) := by
  have h1 : ‖T * (X + Y * J)‖ = ‖X + Y * J‖ := by rw [norm_mul, hT, one_mul]
  have h2 : ‖(X + Y * J) * T‖ = ‖X + Y * J‖ := by rw [norm_mul, hT, mul_one]
  have h3 : ‖(T * Y - Y * T) * J + Y * (T * J + J * T)‖ ≤ δ + ε := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hJ, mul_one]
    exact add_le_add hTY ((mul_le_of_le_one_left (norm_nonneg _) hY).trans hTJ)
  constructor
  · have h4 : (2 : ℝ) • (X * T) = T * (X + Y * J) + (X + Y * J) * T - (T * X - X * T) -
        ((T * Y - Y * T) * J + Y * (T * J + J * T)) := by
      rw [two_smul]
      noncomm_ring
    have h5 : 2 * ‖X‖ = ‖(2 : ℝ) • (X * T)‖ := by
      rw [norm_smul, norm_mul, hT, mul_one, Real.norm_two]
    rw [h4] at h5
    linarith [norm_sub_le (T * (X + Y * J) + (X + Y * J) * T - (T * X - X * T))
      ((T * Y - Y * T) * J + Y * (T * J + J * T)),
      norm_sub_le (T * (X + Y * J) + (X + Y * J) * T) (T * X - X * T),
      norm_add_le (T * (X + Y * J)) ((X + Y * J) * T)]
  · have h4 : (2 : ℝ) • (Y * J * T) = (X + Y * J) * T - T * (X + Y * J) + (T * X - X * T) +
        ((T * Y - Y * T) * J + Y * (T * J + J * T)) := by
      rw [two_smul]
      noncomm_ring
    have h5 : 2 * ‖Y‖ = ‖(2 : ℝ) • (Y * J * T)‖ := by
      rw [norm_smul, norm_mul, norm_mul, hT, hJ, mul_one, mul_one, Real.norm_two]
    rw [h4] at h5
    linarith [norm_add_le ((X + Y * J) * T - T * (X + Y * J) + (T * X - X * T))
      ((T * Y - Y * T) * J + Y * (T * J + J * T)),
      norm_add_le ((X + Y * J) * T - T * (X + Y * J)) (T * X - X * T),
      norm_sub_le ((X + Y * J) * T) (T * (X + Y * J))]

/-- The points of the chord from `1` to a unit quaternion have at most norm one. -/
theorem norm_chord_le (hU : ‖U‖ = 1) (ha : a ∈ Icc (0 : ℝ) 1) :
    ‖((1 - a : ℝ) : ℍ[ℝ]) + a • U‖ ≤ 1 := by
  refine (norm_add_le _ _).trans ?_
  rw [Quaternion.norm_coe, norm_smul, hU, Real.norm_of_nonneg ha.1,
    Real.norm_of_nonneg (sub_nonneg.2 ha.2)]
  linarith

/-- The distance of the chord from `1` to a unit quaternion from zero. -/
theorem norm_add_one_le_chord (hU : ‖U‖ = 1) (a : ℝ) :
    ‖U + 1‖ ≤ 2 * ‖((1 - a : ℝ) : ℍ[ℝ]) + a • U‖ := by
  have h1 : ((1 - a : ℝ) : ℍ[ℝ]) = (1 - a) • (1 : ℍ[ℝ]) := by
    rw [← Quaternion.coe_one, Quaternion.smul_coe, mul_one]
  rw [h1, ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, norm_add_sq_real, norm_add_sq_real]
  simp only [norm_smul, mul_pow, real_inner_smul_left, real_inner_smul_right, hU, norm_one,
    Real.norm_eq_abs, sq_abs]
  have h2 : inner ℝ (1 : ℍ[ℝ]) U ≤ 1 :=
    (real_inner_le_norm _ _).trans (by rw [hU, norm_one, mul_one])
  rw [real_inner_comm]
  nlinarith [mul_nonneg (sq_nonneg (1 - 2 * a)) (sub_nonneg.2 h2)]

/-- The end points of the chord from `1` to a unit quaternion. -/
theorem norm_chord_eq (hU : ‖U‖ = 1) (ha : a = 0 ∨ a = 1) :
    ‖((1 - a : ℝ) : ℍ[ℝ]) + a • U‖ = 1 := by
  rcases ha with rfl | rfl <;> simp [hU]

/-- The commutator of a quaternion with a point of the chord from `1` to `U`. -/
theorem norm_commutator_chord_le (hTU : ‖T * U - U * T‖ ≤ ε) (ha : a ∈ Icc (0 : ℝ) 1) :
    ‖T * ((1 - a : ℝ) + a • U) - ((1 - a : ℝ) + a • U) * T‖ ≤ ε := by
  have h1 : T * ((1 - a : ℝ) + a • U) - ((1 - a : ℝ) + a • U) * T = a • (T * U - U * T) := by
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, Quaternion.coe_commutes, smul_sub]
    abel
  rw [h1, norm_smul, Real.norm_of_nonneg ha.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ha.2).trans hTU

/-- **A sum of two products of points of chords** is small only where both chords end near `-1`:
the quaternion `T` commutes with `U` and `V` and anticommutes with `J`, up to `ε`. -/
theorem norm_add_one_le (hT : ‖T‖ = 1) (hU : ‖U‖ = 1) (hV : ‖V‖ = 1)
    (hJ : ‖J‖ = 1) (hTU : ‖T * U - U * T‖ ≤ ε) (hTV : ‖T * V - V * T‖ ≤ ε)
    (hTJ : ‖T * J + J * T‖ ≤ ε) {a b : Fin 2 → ℝ} (ha : ∀ i, a i ∈ Icc (0 : ℝ) 1)
    (hb : ∀ i, b i ∈ Icc (0 : ℝ) 1) (ha' : ∃ i, a i = 0 ∨ a i = 1) (hb' : ∃ i, b i = 0 ∨ b i = 1)
    {X : Fin 2 → ℍ[ℝ]} (hX : ∀ i, X i = ((1 - a i : ℝ) + a i • U) * ((1 - b i : ℝ) + b i • V)) :
    ‖U + 1‖ ≤ 4 * (‖X 0 + X 1 * J‖ + 3 * ε) ∧ ‖V + 1‖ ≤ 4 * (‖X 0 + X 1 * J‖ + 3 * ε) := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hTU
  have h1 : ∀ i, ‖X i‖ ≤ 1 := fun i => by
    rw [hX, norm_mul]
    exact mul_le_one₀ (norm_chord_le hU (ha i)) (norm_nonneg _) (norm_chord_le hV (hb i))
  have h2 : ∀ i, ‖T * X i - X i * T‖ ≤ 2 * ε := fun i => by
    have h3 : ∀ F G : ℍ[ℝ], T * (F * G) - F * G * T = (T * F - F * T) * G + F * (T * G - G * T) :=
      fun F G => by noncomm_ring
    rw [hX, h3, two_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) (norm_chord_le hV (hb i))).trans
      (norm_commutator_chord_le hTU (ha i))) ((mul_le_of_le_one_left (norm_nonneg _)
        (norm_chord_le hU (ha i))).trans (norm_commutator_chord_le hTV (hb i)))
  have h3 := norm_le_norm_add_mul hT hJ (h1 1) (h2 0) (h2 1) hTJ
  have h4 : ∀ i, ‖X i‖ ≤ ‖X 0 + X 1 * J‖ + 3 * ε := by
    intro i
    fin_cases i
    · exact h3.1.trans (by linarith)
    · exact h3.2.trans (by linarith)
  obtain ⟨i, hi⟩ := hb'
  obtain ⟨j, hj⟩ := ha'
  have h5 := h4 i
  have h6 := h4 j
  rw [hX, norm_mul, norm_chord_eq hV hi, mul_one] at h5
  rw [hX, norm_mul, norm_chord_eq hU hj, one_mul] at h6
  constructor
  · linarith [norm_add_one_le_chord hU (a i), norm_nonneg (X 0 + X 1 * J)]
  · linarith [norm_add_one_le_chord hV (b j), norm_nonneg (X 0 + X 1 * J)]

/-- A sum of two points of one chord, the second turned by `J`, is not small. -/
theorem one_le_norm_add (hT : ‖T‖ = 1) (hU : ‖U‖ = 1) (hJ : ‖J‖ = 1)
    (hTU : ‖T * U - U * T‖ ≤ ε) (hTJ : ‖T * J + J * T‖ ≤ ε) {a : Fin 2 → ℝ}
    (ha : ∀ i, a i ∈ Icc (0 : ℝ) 1) (ha' : ∃ i, a i = 0 ∨ a i = 1) {X : Fin 2 → ℍ[ℝ]}
    (hX : ∀ i, X i = (1 - a i : ℝ) + a i • U) : 1 ≤ ‖X 0 + X 1 * J‖ + 3 * ε := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hTU
  have h1 : ∀ i, ‖T * X i - X i * T‖ ≤ ε := fun i => by
    rw [hX]
    exact norm_commutator_chord_le hTU (ha i)
  have h2 := norm_le_norm_add_mul hT hJ ((hX 1).symm ▸ norm_chord_le hU (ha 1)) (h1 0) (h1 1) hTJ
  obtain ⟨i, hi⟩ := ha'
  rw [← norm_chord_eq hU hi, ← hX]
  fin_cases i
  · exact h2.1.trans (by linarith)
  · exact h2.2.trans (by linarith)

end FurtherProofs.PropertyP
