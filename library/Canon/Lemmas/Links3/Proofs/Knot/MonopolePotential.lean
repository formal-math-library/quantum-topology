import Canon.Other.Proofs.Lemmas.Knot.GaussIntegral
import Canon.Published3.Analysis.MonopolePotential

/-!
# The vector potential of a magnetic monopole

The official potential `Published3.monopolePotential a` is a vector field. The potential of the
proofs, `Canon.GaussIntegral.polePotential a`, is that field paired with a tangent vector, for a
unit vector `a`.

## Main results

* `Published3.Links.polePotential_eq_inner_monopolePotential`: the two potentials agree for every
  unit vector `a`.
* `Published3.Links.polePotential_normalize`: for every vector `a`, the official potential is the
  potential of the proofs at the unit vector in the direction of `a`.
* `Published3.Links.forall_polePotential_eq_iff`: for a vector that is neither zero nor of length
  one, the two potentials differ.
-/

open scoped RealInnerProductSpace

namespace Published3.Links

open Canon.GaussIntegral

/-- The mixed product of three vectors is the product of the third with the cross product of the
others. -/
private theorem inner_cross (a r q : EuclideanSpace ℝ (Fin 3)) :
    ⟪(WithLp.toLp 2 (crossProduct a.ofLp r.ofLp) : EuclideanSpace ℝ (Fin 3)), q⟫ =
      triple a r q := by
  rw [inner_fin_three, triple_def]
  simp only [cross_apply, Matrix.cons_val]
  ring

/-- The official potential, paired with a vector `q`, in terms of the mixed product. -/
private theorem inner_monopolePotential (a r q : EuclideanSpace ℝ (Fin 3)) :
    ⟪monopolePotential a r, q⟫ = triple a r q / (‖r‖ * (‖a‖ * ‖r‖ + ⟪a, r⟫)) := by
  rw [monopolePotential, real_inner_smul_left, inner_cross, div_eq_inv_mul]

/-- **Potential of a monopole.** For a unit vector `a`, the potential of the proofs at the point `r`
and the tangent vector `q` is the product of the official potential at `r` with `q`. -/
theorem polePotential_eq_inner_monopolePotential {a : EuclideanSpace ℝ (Fin 3)} (ha : ‖a‖ = 1)
    (r q : EuclideanSpace ℝ (Fin 3)) :
    polePotential a r q = ⟪monopolePotential a r, q⟫ := by
  rw [inner_monopolePotential, polePotential, ha, one_mul]

/-- For every vector `a`, the official potential is the potential of the proofs at the unit vector
in the direction of `a`. -/
theorem polePotential_normalize (a r q : EuclideanSpace ℝ (Fin 3)) :
    polePotential (‖a‖⁻¹ • a) r q = ⟪monopolePotential a r, q⟫ := by
  rw [inner_monopolePotential, polePotential]
  rcases eq_or_ne a 0 with rfl | ha
  · simp [triple_def]
  have hn : ‖a‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 ha)
  have h₁ : triple (‖a‖⁻¹ • a) r q = ‖a‖⁻¹ * triple a r q := by
    simp only [triple_def, PiLp.smul_apply, smul_eq_mul]
    ring
  have h₂ : ‖r‖ * (‖r‖ + ⟪‖a‖⁻¹ • a, r⟫) = ‖a‖⁻¹ * (‖r‖ * (‖a‖ * ‖r‖ + ⟪a, r⟫)) := by
    rw [real_inner_smul_left]
    have := inv_mul_cancel₀ (norm_ne_zero_iff.2 ha)
    linear_combination -‖r‖ ^ 2 * this
  rw [h₁, h₂, mul_div_mul_left _ _ hn]

/-- The two potentials agree everywhere exactly when `a` is a unit vector or zero. -/
theorem forall_polePotential_eq_iff (a : EuclideanSpace ℝ (Fin 3)) :
    (∀ r q, polePotential a r q = ⟪monopolePotential a r, q⟫) ↔ ‖a‖ = 1 ∨ a = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · refine or_iff_not_imp_right.2 fun ha => ?_
    obtain ⟨r, q, hT⟩ : ∃ r q, triple a r q ≠ 0 := by
      obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
        by_contra! h0
        exact ha (PiLp.ext h0)
      fin_cases i
      · exact ⟨!₂[0, 1, 0], !₂[0, 0, 1], by simpa [triple_def] using hi⟩
      · exact ⟨!₂[0, 0, 1], !₂[1, 0, 0], by simpa [triple_def] using hi⟩
      · exact ⟨!₂[1, 0, 0], !₂[0, 1, 0], by simpa [triple_def] using hi⟩
    have hr : ‖r‖ ≠ 0 := fun h0 => hT (by simp [norm_eq_zero.1 h0, triple_def])
    have h₁ := h r q
    rw [inner_monopolePotential, polePotential, div_eq_mul_inv, div_eq_mul_inv] at h₁
    have h₂ := mul_left_cancel₀ hr (inv_injective (mul_left_cancel₀ hT h₁))
    exact mul_right_cancel₀ hr ((add_right_cancel h₂).symm.trans (one_mul _).symm)
  · rintro (ha | rfl) r q
    · exact polePotential_eq_inner_monopolePotential ha r q
    · rw [← polePotential_normalize, smul_zero]

end Published3.Links
