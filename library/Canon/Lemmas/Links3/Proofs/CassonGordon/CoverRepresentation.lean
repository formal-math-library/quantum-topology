import Canon.Lemmas.CassonGordon.Signature.QuotientCochains
import Canon.Lemmas.CassonGordon.Signature.RelativeWeighted
import Canon.Published3.AlgebraicTopology.CohomologyRepresentation

/-!
# The action of the deck group on cochains and relative cohomology

The average of a rational cochain over the deck group of a finite quotient covering is the official
average over a group that acts, and the representation on the real cohomology modulo an invariant
subset is the official one.
-/

namespace Published3.Links.CoverRepresentation

/-- **The average of a cochain.** The average over the group of a finite quotient covering is the
official average, with rational coefficients: the pull-backs are the same, as `g⁻¹` runs through the
group when `g` does. -/
theorem averageCochain_eq {E B H : Type} [TopologicalSpace E] [TopologicalSpace B] [CommGroup H]
    [MulAction H E] [ContinuousConstSMul H E] [Fintype H] [Invertible (Fintype.card H : ℚ)]
    {p : C(E, B)} (hp : IsQuotientCoveringMap p H) (n : ℕ) :
    CassonGordon.averageCochain hp n = Published3.averageCochain ℚ H E ℚ n := by
  refine LinearMap.ext fun φ => ?_
  rw [CassonGordon.averageCochain_apply, Published3.averageCochain, Representation.averageMap,
    GroupAlgebra.average, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply,
    invOf_eq_inv]
  refine congrArg _ (Fintype.sum_equiv (Equiv.inv H) _ _ fun g => ?_)
  rw [Representation.asAlgebraHom_of]
  refine congrArg (fun f => AlgebraicTopology.singularCochainMap ℚ ℚ n f φ)
    (ContinuousMap.ext fun e => ?_)
  exact congrArg (· • e) (inv_inv g).symm

/-- **Relative cohomology.** The representation on the real cohomology of a space modulo an
invariant subset is the official one. -/
theorem relativeRep_eq (G : Type) [Group G] (X : Type) [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (S : Set X) (hS : ∀ g : G, Set.MapsTo (g • ·) S S) (k : ℕ) :
    AlgebraicTopology.relativeRep G X S hS k = relativeCohomologyRep ℝ G ℝ hS k :=
  MonoidHom.ext fun _ => rfl

end Published3.Links.CoverRepresentation
