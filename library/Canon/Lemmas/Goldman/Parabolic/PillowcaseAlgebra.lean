import Canon.Lemmas.Gauge.UnitsLieAlgebra
import Canon.Lemmas.Goldman.LieGroup.UnitsCurve
import Canon.Goldman.RepresentationSpace
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Imaginary unit quaternions in a plane

The unit quaternions `e θ = cos θ i + sin θ j` square to `-1`, and conjugation by them reflects
the plane of `i` and `j` and negates `k`.  Four of them with angles `0`, `a`, `b`, `b - a`
multiply to `1`.  The twisted cocycles on their group with values off the centralisers are
described by one linear system, solved here.

## Main results

* `Goldman.Pillowcase.prod_loopUnit`: the relation.
* `Goldman.Pillowcase.conj_tangentVector`: the adjoint action on tangent vectors of a class.
* `Goldman.Pillowcase.exists_solution`: the linear system has only the expected solutions.
-/

open scoped Manifold ContDiff Quaternion
open Real

noncomputable section

namespace Goldman.Pillowcase

/-- The imaginary unit quaternion `cos θ i + sin θ j`. -/
def loopUnit (θ : ℝ) : ℍ[ℝ]ˣ where
  val := Quaternion.ofFour 0 (cos θ) (sin θ) 0
  inv := Quaternion.ofFour 0 (-cos θ) (-sin θ) 0
  val_inv := by
    ext <;> simp <;> nlinarith [sin_sq_add_cos_sq θ]
  inv_val := by
    ext <;> simp <;> nlinarith [sin_sq_add_cos_sq θ]

/-- The angles of the four loops. -/
def angle (x : ℝ × ℝ) : Fin 4 → ℝ :=
  ![0, x.1, x.2, x.2 - x.1]

/-- The four units multiply to `1`. -/
theorem prod_loopUnit (x : ℝ × ℝ) :
    loopUnit (angle x 0) * loopUnit (angle x 1) * loopUnit (angle x 2) * loopUnit (angle x 3) =
      1 := by
  have h1 := sin_sq_add_cos_sq x.1
  have h2 := sin_sq_add_cos_sq x.2
  ext
  all_goals simp [loopUnit, angle, cos_sub, sin_sub]
  all_goals first
    | linear_combination (sin x.2 ^ 2 + cos x.2 ^ 2) * h1 + h2
    | ring

/-- The tangent vectors `p k + q (-sin θ i + cos θ j)` to the class of `cos θ i + sin θ j`. -/
def tangentVector (θ p q : ℝ) : GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ :=
  (Quaternion.ofFour 0 (-(q * sin θ)) (q * cos θ) p : ℍ[ℝ])

/-- Tangent vectors add in the coordinates. -/
theorem tangentVector_add (θ p q p' q' : ℝ) :
    tangentVector θ p q + tangentVector θ p' q' = tangentVector θ (p + p') (q + q') := by
  show (Quaternion.ofFour _ _ _ _ : ℍ[ℝ]) + Quaternion.ofFour _ _ _ _ = Quaternion.ofFour _ _ _ _
  ext <;> simp <;> ring

/-- The coordinate `(p, 0)` is `p k`, whatever the angle. -/
theorem tangentVector_zero (θ p : ℝ) : tangentVector θ p 0 = p • tangentVector 0 1 0 := by
  show (Quaternion.ofFour _ _ _ _ : ℍ[ℝ]) = p • (Quaternion.ofFour _ _ _ _ : ℍ[ℝ])
  ext <;> simp

/-- The coordinates of a vanishing sum of four tangent vectors. -/
theorem coord_of_sum_eq_zero {θ₀ θ₁ θ₂ θ₃ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ : ℝ}
    (h : tangentVector θ₀ p₀ q₀ + (tangentVector θ₁ p₁ q₁ + (tangentVector θ₂ p₂ q₂ +
      tangentVector θ₃ p₃ q₃)) = 0) :
    p₀ + (p₁ + (p₂ + p₃)) = 0 ∧
      q₀ * sin θ₀ + (q₁ * sin θ₁ + (q₂ * sin θ₂ + q₃ * sin θ₃)) = 0 ∧
      q₀ * cos θ₀ + (q₁ * cos θ₁ + (q₂ * cos θ₂ + q₃ * cos θ₃)) = 0 := by
  have h' : (Quaternion.ofFour 0 (-(q₀ * sin θ₀)) (q₀ * cos θ₀) p₀ : ℍ[ℝ]) +
      (Quaternion.ofFour 0 (-(q₁ * sin θ₁)) (q₁ * cos θ₁) p₁ +
        (Quaternion.ofFour 0 (-(q₂ * sin θ₂)) (q₂ * cos θ₂) p₂ +
          Quaternion.ofFour 0 (-(q₃ * sin θ₃)) (q₃ * cos θ₃) p₃)) = 0 := h
  have hk := congrArg (fun X : ℍ[ℝ] => X.imK) h'
  have hs := congrArg (fun X : ℍ[ℝ] => X.imI) h'
  have hc := congrArg (fun X : ℍ[ℝ] => X.imJ) h'
  simp at hk hs hc
  exact ⟨hk, by linear_combination -hs, hc⟩

/-- The adjoint action of `cos φ i + sin φ j` on tangent vectors. -/
theorem conj_tangentVector (φ θ p q : ℝ) :
    LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ (loopUnit φ) (tangentVector θ p q) =
      tangentVector (2 * φ - θ) (-p) (-q) := by
  refine (Units.mfderiv_conj_apply (loopUnit φ) (@id ℍ[ℝ] (tangentVector θ p q))).trans ?_
  show _ = (Quaternion.ofFour _ _ _ _ : ℍ[ℝ])
  have h := sin_sq_add_cos_sq φ
  ext
  all_goals simp [loopUnit, tangentVector, cos_sub, sin_sub, sin_two_mul, cos_two_mul]
  · ring
  · linear_combination (q * sin θ) * h
  · linear_combination (q * cos θ) * h
  · linear_combination (-p) * h

/-- Every coboundary is a tangent vector, and every tangent vector of this form is one. -/
theorem sub_conj (θ : ℝ) (ξ : GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ) :
    ξ - LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ (loopUnit θ) ξ =
      tangentVector θ (2 * (@id ℍ[ℝ] ξ).imK)
        (2 * (-(@id ℍ[ℝ] ξ).imI * sin θ + (@id ℍ[ℝ] ξ).imJ * cos θ)) := by
  show (@id ℍ[ℝ] ξ) - @id ℍ[ℝ] (LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ (loopUnit θ) ξ) =
    (Quaternion.ofFour _ _ _ _ : ℍ[ℝ])
  rw [show @id ℍ[ℝ] (LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ (loopUnit θ) ξ) = _ from
    Units.mfderiv_conj_apply (loopUnit θ) (@id ℍ[ℝ] ξ)]
  have h := sin_sq_add_cos_sq θ
  ext
  all_goals simp [loopUnit]
  · linear_combination (-(@id ℍ[ℝ] ξ).re) * h
  · linear_combination (-(@id ℍ[ℝ] ξ).imI) * h
  · linear_combination (-(@id ℍ[ℝ] ξ).imJ) * h
  · linear_combination (@id ℍ[ℝ] ξ).imK * h

/-- Where one of the two angles is not a multiple of `π`, the planar parts allowed by the
relation are those of a coboundary. -/
theorem exists_solution {a b q₀ q₁ q₂ q₃ : ℝ} (hab : sin a ≠ 0 ∨ sin b ≠ 0)
    (hs : -(q₁ * sin a) - q₂ * sin (b - 2 * a) + q₃ * sin (b - a) = 0)
    (hc : q₀ - q₁ * cos a + q₂ * cos (b - 2 * a) - q₃ * cos (b - a) = 0) :
    ∃ s t : ℝ, q₀ = 2 * t ∧ q₁ = 2 * (-s * sin a + t * cos a) ∧
      q₂ = 2 * (-s * sin b + t * cos b) ∧
      q₃ = 2 * (-s * sin (b - a) + t * cos (b - a)) := by
  have h1 := sin_sq_add_cos_sq a
  have h2 := sin_sq_add_cos_sq b
  have k4 : -(q₀ * sin (b - a)) + q₁ * sin b - q₂ * sin a = 0 := by
    simp only [sin_sub, cos_sub, sin_two_mul, cos_two_mul] at hs hc ⊢
    linear_combination (-(sin b * cos a - cos b * sin a)) * hc +
      (-(cos b * cos a + sin b * sin a)) * hs + (-(sin b * q₁)) * h1 + (sin a * q₂) * h2
  have k3 : -(q₀ * sin (b - 2 * a)) + q₁ * sin (b - a) - q₃ * sin a = 0 := by
    simp only [sin_sub, cos_sub, sin_two_mul, cos_two_mul] at hs hc ⊢
    linear_combination (-(sin b * (2 * cos a ^ 2 - 1) - cos b * (2 * sin a * cos a))) * hc +
      (-(cos b * (2 * cos a ^ 2 - 1) + sin b * (2 * sin a * cos a))) * hs +
      (-(2 * sin b * cos a * q₁)) * h1 + (sin a * q₃) * h2
  rcases eq_or_ne (sin a) 0 with ha | ha
  · have hb : sin b ≠ 0 := hab.resolve_left (fun h => h ha)
    have hk : q₁ = q₀ * cos a := by
      rw [sin_sub, ha] at k4
      exact mul_right_cancel₀ hb (by linear_combination k4)
    refine ⟨(q₀ * cos b - q₂) / (2 * sin b), q₀ / 2, by ring, ?_, ?_, ?_⟩
    · rw [ha, hk]; ring
    · field_simp; ring
    · have hca : cos a ^ 2 = 1 := by rw [ha] at h1; linear_combination h1
      simp only [sin_sub, sin_two_mul, cos_two_mul, ha] at hs
      have hq : q₃ = q₂ * cos a := mul_right_cancel₀ hb (by
        linear_combination cos a * hs + (-(q₃ * sin b) + 2 * q₂ * sin b * cos a) * hca)
      rw [hq, sin_sub, cos_sub, ha]
      field_simp
      ring
  · refine ⟨(q₀ * cos a - q₁) / (2 * sin a), q₀ / 2, by ring, ?_, ?_, ?_⟩
    · field_simp; ring
    · rw [sin_sub] at k4
      field_simp
      linear_combination -k4
    · simp only [sin_sub, cos_sub, sin_two_mul, cos_two_mul] at k3 ⊢
      field_simp
      linear_combination -k3 - q₀ * sin b * h1

end Goldman.Pillowcase
