import Canon.Lemmas.Links3.Analysis.MonopolePotential
import Canon.Lemmas.Port.Knot.GaussIntegral
import Canon.Published3.Knot.GaussLinkingIntegral

/-!
# The integrand of Gauss and the monopole potential: the notions of the proofs and the official ones

The proof that the double integral of Gauss is an integer uses its own integrand,
`Port.GaussIntegral.density`, and the potential `Port.GaussIntegral.polePotential` of a monopole,
paired with a velocity, whose axis is a unit vector. The official notions are
`Published3.gaussLinkingDensity` and `Published3.monopolePotential`.

## Main results

* `Published2.Links.GaussDensity.density_eq`: the two integrands agree for all pairs of curves.
* `Published2.Links.GaussDensity.polePotential_eq_inner`: for every unit vector the potential of the
  proofs is the inner product of the official one with the velocity.
* `Published2.Links.GaussDensity.polePotential_normalize`: the official potential, whose axis may
  have any length, in terms of the one of the proofs.
-/

open scoped InnerProductSpace

namespace Published2.Links.GaussDensity

/-- For all pairs of curves in Euclidean 3-space and all parameters, the integrand of the proofs is
the official integrand of Gauss. -/
theorem density_eq (γ δ : ℝ → EuclideanSpace ℝ (Fin 3)) (s t : ℝ) :
    Port.GaussIntegral.density γ δ s t = Published3.gaussLinkingDensity γ δ s t := by
  rw [Port.GaussIntegral.density, Published3.gaussLinkingDensity]
  congr 1
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val]
  ring

/-- For every unit vector `a`, the potential of the proofs is the inner product with `q` of the
official potential at `r` of the monopole with string along `-a`. -/
theorem polePotential_eq_inner {a : EuclideanSpace ℝ (Fin 3)} (ha : ‖a‖ = 1)
    (r q : EuclideanSpace ℝ (Fin 3)) :
    Port.GaussIntegral.polePotential a r q = ⟪Published3.monopolePotential a r, q⟫_ℝ := by
  rw [Port.GaussIntegral.polePotential, Published3.monopolePotential, real_inner_smul_left, ha,
    one_mul, div_eq_inv_mul, Port.GaussIntegral.triple_def, Port.GaussIntegral.inner_fin_three _ q]
  simp only [cross_apply, Matrix.cons_val]
  ring

/-- For every vector `a`, the official potential is the potential of the proofs for the unit vector
in the direction of `a`. -/
theorem polePotential_normalize (a r q : EuclideanSpace ℝ (Fin 3)) :
    Port.GaussIntegral.polePotential (‖a‖⁻¹ • a) r q =
      ⟪Published3.monopolePotential a r, q⟫_ℝ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [Port.GaussIntegral.polePotential, Port.GaussIntegral.triple_def,
      Published3.monopolePotential]
  · have h := norm_pos_iff.2 ha
    rw [polePotential_eq_inner (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h.ne']),
      Published3.Monopole.monopolePotential_smul (inv_pos.2 h)]

end Published2.Links.GaussDensity
