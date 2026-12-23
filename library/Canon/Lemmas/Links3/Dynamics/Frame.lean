/-
Positive triples of vectors in space, and a bigon.
-/
import Canon.Manifold.Orientation.Euclidean
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Positive triples of vectors in space, and a bigon

A triple of vectors is positive for the standard orientation of `ℝ³` if and only if its determinant
is positive.  The plane of the last two coordinates contains a bigon between a line and a parabola.
-/

open Module

namespace Published3.Dynamics

/-- Space, with its coordinates `x 0`, `x 1` and `x 2`. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- A triple of vectors is a positive basis for the standard orientation of `ℝ³` if and only if its
determinant is positive. -/
theorem exists_positive_basis_iff {c u a b : Space} :
    (∃ (e : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
      (h : 3 = finrank ℝ (EuclideanSpace ℝ (Fin 3))), ⇑e = ![u, a, b] ∧
      Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) (finCongr h) e.orientation =
        (Manifold.Orientation.euclidean 3).toFun c) ↔
    0 < Matrix.det !![u 0, u 1, u 2; a 0, a 1, a 2; b 0, b 1, b 2] := by
  set e₀ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have key : e₀.det ![u, a, b] = Matrix.det !![u 0, u 1, u 2; a 0, a 1, a 2; b 0, b 1, b 2] := by
    rw [Basis.det_apply, ← Matrix.det_transpose]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e₀, Basis.toMatrix_apply]
  constructor
  · rintro ⟨e, h, he, h1⟩
    have h2 : e.orientation = e₀.orientation :=
      (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) (finCongr h)).injective h1
    have h3 := (e₀.orientation_eq_iff_det_pos e).1 h2.symm
    rwa [he, key] at h3
  · intro h
    have h1 : IsUnit (e₀.det ![u, a, b]) := by
      rw [key]
      exact h.ne'.isUnit
    obtain ⟨h2, h3⟩ := (Basis.is_basis_iff_det e₀).2 h1
    refine ⟨Basis.mk h2 h3.ge, by simp, Basis.coe_mk _ _, ?_⟩
    have h4 : (Basis.mk h2 h3.ge).orientation = e₀.orientation := by
      refine ((e₀.orientation_eq_iff_det_pos _).2 ?_).symm
      rwa [Basis.coe_mk, key]
    rw [h4]
    rfl

/-- The multiplicity of the bigon between the line `x 2 = 0` and the parabola
`x 2 = x 1 ^ 2 - 1`. -/
noncomputable def bigon (x : Space) : ℤ :=
  if x 1 ^ 2 - 1 < x 2 ∧ x 2 < 0 then 1 else 0

/-- Near a corner, the bigon is one of the four quarters. -/
theorem bigon_eq {e p q r : ℝ} {x : Space} (he : e = 1 ∨ e = -1) (hr : 0 < r)
    (hr' : r * (p + q) ^ 2 < 2 * |p|) (h1 : x 1 = e + r * (p + q)) (h2 : x 2 = r * (2 * e * q)) :
    bigon x = if e * p < 0 ∧ e * q < 0 then 1 else 0 := by
  have k0 : ∀ {a b : ℝ}, 0 < a → (a * b < 0 ↔ b < 0) := fun ha =>
    ⟨fun h => neg_of_mul_neg_right h ha.le, fun h => mul_neg_of_pos_of_neg ha h⟩
  have k1 : x 1 ^ 2 - 1 < x 2 ↔ e * p < 0 := by
    have h3 : x 1 ^ 2 - 1 - x 2 = r * (2 * (e * p) + r * (p + q) ^ 2) := by
      rw [h1, h2]
      rcases he with rfl | rfl <;> ring
    rw [← sub_neg, h3, k0 hr]
    have h4 : 0 ≤ r * (p + q) ^ 2 := by positivity
    constructor
    · intro h5
      linarith
    · intro h5
      have h6 : |p| = -(e * p) := by
        rcases he with rfl | rfl
        · rw [one_mul] at h5 ⊢
          exact abs_of_neg h5
        · rw [neg_one_mul, neg_lt_zero] at h5
          rw [neg_one_mul, neg_neg]
          exact abs_of_pos h5
      linarith
  have k2 : x 2 < 0 ↔ e * q < 0 := by
    rw [h2, k0 hr, mul_assoc, k0 two_pos]
  simp only [bigon, k1, k2]

end Published3.Dynamics
