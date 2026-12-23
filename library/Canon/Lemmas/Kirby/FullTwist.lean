/-
Values and first properties of the full twists about a great circle of the 3-sphere.
-/
import Canon.Kirby.FullTwist
import Canon.Lemmas.Knot.TorusPoint
import Canon.Lemmas.Manifold.SphereIsometry

/-!
# Full twists about a great circle: values

The map `Kirby.fullTwist m` of `ℝ⁴ = ℂ²` is `(z₁, z₂) ↦ (e^{i m arg z₂} z₁, z₂)`.  This file
computes it on the points `(r₁ e^{iθ}, r₂ e^{iψ})` with `r₂ > 0`, where it adds `m ψ` to the angle
`θ`, and on the planes `z₁ = 0` and `z₂ = 0`, which it fixes; it keeps the norm, `fullTwist 0` is
the identity and `fullTwist m ∘ fullTwist m' = fullTwist (m + m')`.  The file also records that
the exchange of the two complex coordinates has determinant `1`.
-/

namespace Kirby

open Real

theorem fullTwist_apply_zero (m : ℤ) (y : EuclideanSpace ℝ (Fin 4)) :
    fullTwist m y 0 =
      cos (m * Complex.arg ⟨y 2, y 3⟩) * y 0 - sin (m * Complex.arg ⟨y 2, y 3⟩) * y 1 := rfl

theorem fullTwist_apply_one (m : ℤ) (y : EuclideanSpace ℝ (Fin 4)) :
    fullTwist m y 1 =
      sin (m * Complex.arg ⟨y 2, y 3⟩) * y 0 + cos (m * Complex.arg ⟨y 2, y 3⟩) * y 1 := rfl

/-- A full twist does not change the third coordinate. -/
theorem fullTwist_apply_two (m : ℤ) (y : EuclideanSpace ℝ (Fin 4)) : fullTwist m y 2 = y 2 := rfl

/-- A full twist does not change the fourth coordinate. -/
theorem fullTwist_apply_three (m : ℤ) (y : EuclideanSpace ℝ (Fin 4)) : fullTwist m y 3 = y 3 :=
  rfl

/-- The argument of `ρ e^{iθ}` with `ρ > 0` is `θ` up to an integer multiple of `2π`. -/
theorem exists_arg_mk_sub_eq {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    ∃ j : ℤ, Complex.arg ⟨ρ * cos θ, ρ * sin θ⟩ - θ = j * (2 * π) := by
  have hnorm : ‖(⟨ρ * cos θ, ρ * sin θ⟩ : ℂ)‖ = ρ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    have h : (ρ * cos θ) ^ 2 + (ρ * sin θ) ^ 2 = ρ ^ 2 := by
      have := cos_sq_add_sin_sq θ
      nlinarith
    rw [h, sqrt_sq hρ.le]
  have hz : (⟨ρ * cos θ, ρ * sin θ⟩ : ℂ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    exact hρ.ne hnorm
  refine Knot.cos_sin_eq_iff.1 ⟨?_, ?_⟩
  · rw [Complex.cos_arg hz, hnorm]
    field_simp
  · rw [Complex.sin_arg, hnorm]
    field_simp

/-- `cos (m arg z) = cos (m θ)` for `z = ρ e^{iθ}` with `ρ > 0` and an integer `m`. -/
theorem cos_int_mul_arg_mk (m : ℤ) {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    cos (m * Complex.arg ⟨ρ * cos θ, ρ * sin θ⟩) = cos (m * θ) := by
  obtain ⟨j, hj⟩ := exists_arg_mk_sub_eq hρ θ
  have h : (m : ℝ) * Complex.arg ⟨ρ * cos θ, ρ * sin θ⟩ = m * θ + ((m * j : ℤ) : ℝ) * (2 * π) := by
    push_cast
    linear_combination (m : ℝ) * hj
  rw [h, cos_add_int_mul_two_pi]

/-- `sin (m arg z) = sin (m θ)` for `z = ρ e^{iθ}` with `ρ > 0` and an integer `m`. -/
theorem sin_int_mul_arg_mk (m : ℤ) {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    sin (m * Complex.arg ⟨ρ * cos θ, ρ * sin θ⟩) = sin (m * θ) := by
  obtain ⟨j, hj⟩ := exists_arg_mk_sub_eq hρ θ
  have h : (m : ℝ) * Complex.arg ⟨ρ * cos θ, ρ * sin θ⟩ = m * θ + ((m * j : ℤ) : ℝ) * (2 * π) := by
    push_cast
    linear_combination (m : ℝ) * hj
  rw [h, sin_add_int_mul_two_pi]

/-- On the point `(r₁ e^{iθ}, r₂ e^{iψ})` with `r₂ > 0`, `m` full twists add `m ψ` to the angle
`θ` of the first complex coordinate. -/
theorem fullTwist_torusPoint (m : ℤ) (r₁ : ℝ) {r₂ : ℝ} (h : 0 < r₂) (θ ψ : ℝ) :
    fullTwist m (Knot.torusPoint r₁ r₂ θ ψ) = Knot.torusPoint r₁ r₂ (θ + m * ψ) ψ := by
  rw [Knot.euclidean_four_ext_iff]
  refine ⟨?_, ?_, rfl, rfl⟩
  · rw [fullTwist_apply_zero]
    simp only [Knot.torusPoint.apply_zero, Knot.torusPoint.apply_one, Knot.torusPoint.apply_two,
      Knot.torusPoint.apply_three]
    rw [cos_int_mul_arg_mk m h, sin_int_mul_arg_mk m h, cos_add]
    ring
  · rw [fullTwist_apply_one]
    simp only [Knot.torusPoint.apply_zero, Knot.torusPoint.apply_one, Knot.torusPoint.apply_two,
      Knot.torusPoint.apply_three]
    rw [cos_int_mul_arg_mk m h, sin_int_mul_arg_mk m h, sin_add]
    ring

/-- The full twists fix every point of the plane `z₁ = 0`. -/
theorem fullTwist_of_eq_zero (m : ℤ) {y : EuclideanSpace ℝ (Fin 4)} (h0 : y 0 = 0)
    (h1 : y 1 = 0) : fullTwist m y = y := by
  rw [Knot.euclidean_four_ext_iff]
  refine ⟨?_, ?_, rfl, rfl⟩
  · rw [fullTwist_apply_zero, h0, h1]
    ring
  · rw [fullTwist_apply_one, h0, h1]
    ring

/-- Zero full twists are the identity. -/
theorem fullTwist_zero (y : EuclideanSpace ℝ (Fin 4)) : fullTwist 0 y = y := by
  rw [Knot.euclidean_four_ext_iff]
  refine ⟨?_, ?_, rfl, rfl⟩
  · rw [fullTwist_apply_zero]
    simp
  · rw [fullTwist_apply_one]
    simp

/-- `m` full twists after `m'` full twists are `m + m'` full twists. -/
theorem fullTwist_fullTwist (m m' : ℤ) (y : EuclideanSpace ℝ (Fin 4)) :
    fullTwist m (fullTwist m' y) = fullTwist (m + m') y := by
  rw [Knot.euclidean_four_ext_iff]
  refine ⟨?_, ?_, rfl, rfl⟩
  · rw [fullTwist_apply_zero, fullTwist_apply_zero, fullTwist_apply_two, fullTwist_apply_three,
      fullTwist_apply_zero, fullTwist_apply_one]
    have e : ((m + m' : ℤ) : ℝ) * Complex.arg ⟨y 2, y 3⟩ =
        m * Complex.arg ⟨y 2, y 3⟩ + m' * Complex.arg ⟨y 2, y 3⟩ := by
      push_cast
      ring
    rw [e, cos_add, sin_add]
    ring
  · rw [fullTwist_apply_one, fullTwist_apply_one, fullTwist_apply_two, fullTwist_apply_three,
      fullTwist_apply_zero, fullTwist_apply_one]
    have e : ((m + m' : ℤ) : ℝ) * Complex.arg ⟨y 2, y 3⟩ =
        m * Complex.arg ⟨y 2, y 3⟩ + m' * Complex.arg ⟨y 2, y 3⟩ := by
      push_cast
      ring
    rw [e, cos_add, sin_add]
    ring

/-- A full twist keeps the norm: it maps the unit sphere to itself. -/
theorem norm_fullTwist (m : ℤ) (y : EuclideanSpace ℝ (Fin 4)) : ‖fullTwist m y‖ = ‖y‖ := by
  have h : ∀ x : EuclideanSpace ℝ (Fin 4), ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [sq_abs]
  have hsq : ‖fullTwist m y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [h, h, fullTwist_apply_zero, fullTwist_apply_one, fullTwist_apply_two,
      fullTwist_apply_three]
    have := cos_sq_add_sin_sq (m * Complex.arg ⟨y 2, y 3⟩)
    nlinarith
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- The full twists fix every point of the plane `z₂ = 0`, the argument of `0` being `0`. -/
theorem fullTwist_of_snd_eq_zero (m : ℤ) {y : EuclideanSpace ℝ (Fin 4)} (h2 : y 2 = 0)
    (h3 : y 3 = 0) : fullTwist m y = y := by
  have harg : Complex.arg ⟨y 2, y 3⟩ = 0 := by
    rw [h2, h3]
    exact Complex.arg_zero
  rw [Knot.euclidean_four_ext_iff]
  refine ⟨?_, ?_, rfl, rfl⟩
  · rw [fullTwist_apply_zero, harg]
    simp
  · rw [fullTwist_apply_one, harg]
    simp

/-- A point of the unit sphere of `ℝ⁴` in the plane `z₂ = 0` lies on the great circle
`t ↦ (cos t, sin t, 0, 0)`. -/
theorem exists_eq_cos_sin_of_norm_eq_one {y : EuclideanSpace ℝ (Fin 4)} (hy : ‖y‖ = 1)
    (h2 : y 2 = 0) (h3 : y 3 = 0) : ∃ s : ℝ, y = !₂[cos s, sin s, 0, 0] := by
  have hsq : y 0 ^ 2 + y 1 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq y
    rw [hy, Fin.sum_univ_four, h2, h3] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    linarith
  have hnorm : ‖(⟨y 0, y 1⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, hsq, sqrt_one]
  have hz : (⟨y 0, y 1⟩ : ℂ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  refine ⟨Complex.arg ⟨y 0, y 1⟩, ?_⟩
  rw [Knot.euclidean_four_ext_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Complex.cos_arg hz, hnorm]
    simp
  · rw [Complex.sin_arg, hnorm]
    simp
  · simpa using h2
  · simpa using h3

/-- The point `(e^{iθ}, e^{iψ}) / √2` of the Clifford torus. -/
theorem inv_sqrt_two_smul_eq_torusPoint (θ ψ : ℝ) :
    ((√2)⁻¹ • !₂[cos θ, sin θ, cos ψ, sin ψ] : EuclideanSpace ℝ (Fin 4)) =
      Knot.torusPoint (1 / √2) (1 / √2) θ ψ := by
  rw [Knot.euclidean_four_ext_iff]
  simp [one_div]

open Manifold in
/-- The exchange of the two complex coordinates of `ℝ⁴ = ℂ²` has determinant `1`. -/
theorem det_swapPairs :
    LinearMap.det (swapPairs.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (swapPairs.toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [swapPairs_apply]
  rw [h]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

end Kirby
