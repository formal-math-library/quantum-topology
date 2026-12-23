import Canon.Lemmas.Links3.Proofs.Hodge.Lefschetz

/-!
# The codifferential in coordinates

The proofs take the commutator of the dual Lefschetz operator with the exterior derivative, both in
coordinates, as the codifferential.  The dual Lefschetz operator in it is the official one.

## Main results

* `Published3.Links.Codifferential.form_derivOp`: the derivative in coordinates.
* `Published3.Links.Codifferential.form_codiff`: the commutator.
-/

open ExteriorAlgebra HodgeRiemann Module

namespace Published3.Links.Codifferential

open Lefschetz (form form_wedgeOne form_quadContract)

variable {σ : Type*} [LinearOrder σ] [Fintype σ] {R M : Type*} [CommRing R] [Algebra ℝ R]
  [AddCommGroup M] [Module R M] (b : Basis σ R M) (D : σ → Derivation ℝ R R)

/-- The derivative of a form along a constant matrix: the coefficients are differentiated and the
result is multiplied by the corresponding one-form. -/
theorem form_derivOp (N : σ → σ → ℝ) (f : Finset σ → R) :
    form b (Coord.derivOp D N f) =
      ∑ a, ∑ c, algebraMap ℝ R (N c a) • (ι R (b c) * form b fun s => D a (f s)) := by
  simp only [Coord.derivOp, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, End.mul_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [← algebraMap_smul R (N c a), map_smul, form_wedgeOne]
  rfl

/-- **The codifferential** of the proofs is the commutator `Λ d - d Λ` of the official contraction
`Λ` with the bivector `∑ P a c e_a* ∧ e_c*` and the derivative `d`. -/
theorem form_codiff (P : σ → σ → R) (N : σ → σ → ℝ) (f : Finset σ → R) :
    form b (Coord.codiff D P N f) =
      Hodge.contraction R M (∑ a, ∑ c, P a c • (ι R (b.coord a) * ι R (b.coord c)))
          (form b (Coord.derivOp D N f)) -
        form b (Coord.derivOp D N ((form b).symm (Hodge.contraction R M
          (∑ a, ∑ c, P a c • (ι R (b.coord a) * ι R (b.coord c))) (form b f)))) := by
  rw [Coord.codiff, LinearMap.sub_apply, map_sub, End.mul_apply, End.mul_apply, form_quadContract,
    ← form_quadContract b P f, LinearEquiv.symm_apply_apply]

end Published3.Links.Codifferential
