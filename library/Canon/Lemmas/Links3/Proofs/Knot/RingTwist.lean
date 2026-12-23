/-
The rate of turning and the twist of a frame along a closed curve.
-/
import Canon.Lemmas.Knot.RingKnot.Twist
import Canon.Published3.Knot.Twist

/-!
# The twist of a frame along a closed curve

The rate at which a field turns about a unit tangent, and the twist of a field along a closed
curve of period `2π`, are the rate of twist and the total twist of a framed curve.

* `turnRate_unitTangent`: for any field the two rates differ by the factor `|T × ν|²`, which is
  `1` for a unit normal field (`turnRate_eq_twistRate`).
* `frameTwist_eq_totalTwist`: the twist of a field is the total twist of its unit normal part.
* `frameTwist_eq_totalTwist_of_normal`: for a normal field without zeros it is the total twist.
-/

open Knot
open scoped InnerProductSpace

noncomputable section

namespace Published3.Links.RingTwist

variable {γ ν : ℝ → EuclideanSpace ℝ (Fin 3)}

private theorem det_eq_inner_cross (a b c : EuclideanSpace ℝ (Fin 3)) :
    Matrix.det (Matrix.of ![⇑a, ⇑b, ⇑c]) = ⟪c, cross a b⟫_ℝ := by
  simp only [Matrix.det_fin_three, Fin.sum_univ_three, PiLp.inner_apply]
  simp [cross]
  ring

private theorem norm_cross_sq (a b : EuclideanSpace ℝ (Fin 3)) :
    ‖cross a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫_ℝ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_cross_cross]

/-- The rate of twist does not depend on the length of the field. -/
private theorem twistRate_smul {f : ℝ → ℝ} {t : ℝ} (hν : DifferentiableAt ℝ ν t)
    (hf : DifferentiableAt ℝ f t) (h0 : f t ≠ 0) :
    twistRate γ (fun s => f s • ν s) t = twistRate γ ν t := by
  have h : deriv (fun s => f s • ν s) t = f t • deriv ν t + deriv f t • ν t := deriv_smul hf hν
  have h1 : Matrix.det (Matrix.of ![⇑(deriv γ t), ⇑(f t • ν t), ⇑(deriv (fun s => f s • ν s) t)]) =
      f t ^ 2 * Matrix.det (Matrix.of ![⇑(deriv γ t), ⇑(ν t), ⇑(deriv ν t)]) := by
    rw [h]
    simp [Matrix.det_fin_three]
    ring
  have h2 : ‖cross (deriv γ t) (f t • ν t)‖ ^ 2 = f t ^ 2 * ‖cross (deriv γ t) (ν t)‖ ^ 2 := by
    rw [norm_cross_sq, norm_cross_sq, norm_smul, inner_smul_right, Real.norm_eq_abs, mul_pow,
      sq_abs]
    ring
  rw [twistRate, twistRate, h1, ← cross_eq_crossProduct, h2, mul_left_comm,
    mul_div_mul_left _ _ (pow_ne_zero 2 h0), cross_eq_crossProduct]

/-- The rate of turning about the unit tangent of a curve is the rate of twist, multiplied by the
square of the length of `T × ν`. -/
theorem turnRate_unitTangent (γ ν : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    turnRate (unitTangent γ) ν t =
      ‖cross (unitTangent γ t) (ν t)‖ ^ 2 * twistRate γ ν t := by
  have hs : cross (unitTangent γ t) (ν t) = ‖deriv γ t‖⁻¹ • cross (deriv γ t) (ν t) := by
    ext i
    fin_cases i <;> simp [unitTangent, cross, mul_sub, mul_assoc]
  rw [turnRate, twistRate, det_eq_inner_cross, ← cross_eq_crossProduct, hs,
    inner_smul_right, norm_smul, norm_inv, norm_norm, mul_pow]
  by_cases h0 : ‖deriv γ t‖ = 0
  · rw [h0]
    simp
  by_cases h1 : cross (deriv γ t) (ν t) = 0
  · rw [h1]
    simp
  · have h2 : ‖cross (deriv γ t) (ν t)‖ ≠ 0 := norm_ne_zero_iff.2 h1
    field_simp

/-- About the unit tangent `T` of a curve, a field of unit length which is normal to the curve
turns at the rate of twist. -/
theorem turnRate_eq_twistRate {T : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hγ : deriv γ t ≠ 0)
    (hT : T t = ‖deriv γ t‖⁻¹ • deriv γ t) (hν : ‖ν t‖ = 1) (hn : ⟪deriv γ t, ν t⟫_ℝ = 0) :
    turnRate T ν t = twistRate γ ν t := by
  have h : turnRate T ν t = turnRate (unitTangent γ) ν t := by rw [turnRate, turnRate, hT]; rfl
  have h1 : ‖cross (unitTangent γ t) (ν t)‖ ^ 2 = 1 := by
    rw [norm_cross_sq, unitTangent, real_inner_smul_left, hn, hν, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hγ)]
    norm_num
  rw [h, turnRate_unitTangent, h1, one_mul]

/-- **The twist of a field along a closed curve is the total twist of its unit normal part.** -/
theorem frameTwist_eq_totalTwist (c e : ℝ → EuclideanSpace ℝ (Fin 3)) :
    frameTwist c e = totalTwist c (unitNormalField c e) 0 (2 * Real.pi) := by
  have h : ∀ s, turnRate (unitTangent c) (unitNormalField c e) s =
      twistRate c (unitNormalField c e) s := by
    intro s
    by_cases h0 : deriv c s = 0
    · rw [turnRate_unitTangent, twistRate, h0]
      simp
    by_cases h1 : normalPart (deriv c s) (e s) = 0
    · have h2 : unitNormalField c e s = 0 := by rw [unitNormalField, h1, smul_zero]
      rw [turnRate_unitTangent, h2, twistRate, h2]
      simp
    · refine turnRate_eq_twistRate h0 rfl ?_ ?_
      · rw [unitNormalField, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 h1)]
      · rw [unitNormalField, inner_smul_right, real_inner_comm, inner_normalPart h0, mul_zero]
  rw [frameTwist, totalTwist, div_eq_inv_mul]
  simp only [h]

/-- For a normal field without zeros the twist is the total twist of the field. -/
theorem frameTwist_eq_totalTwist_of_normal {c e : ℝ → EuclideanSpace ℝ (Fin 3)}
    (he : Differentiable ℝ e) (h0 : ∀ t, e t ≠ 0) (hn : ∀ t, ⟪e t, deriv c t⟫_ℝ = 0) :
    frameTwist c e = totalTwist c e 0 (2 * Real.pi) := by
  have h1 : unitNormalField c e = fun s => ‖e s‖⁻¹ • e s := funext fun s => by
    rw [unitNormalField, normalPart, hn, zero_div, zero_smul, sub_zero]
  rw [frameTwist_eq_totalTwist, h1, totalTwist, totalTwist]
  congr 2
  funext t
  have ht : ‖e t‖ ≠ 0 := norm_ne_zero_iff.2 (h0 t)
  exact twistRate_smul (f := fun s => ‖e s‖⁻¹) (he t)
    (((he t).norm ℝ (h0 t)).inv ht) (inv_ne_zero ht)

end Published3.Links.RingTwist
