import Canon.Lemmas.Links2.Proofs.Covering.MaximalAbelian
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoverFirstHomology
import Canon.Published2.MaximalAbelianCovering

/-!
# The fundamental group of a maximal abelian covering

The theorems on torsions identify the fundamental group of a maximal abelian covering with the
commutator subgroup of the fundamental group of the base.  It is the official isomorphism.

## Main results

* `Published2.Links.Covering.groupEquivCommutator_eq`
-/

open CategoryTheory AlgebraicTopology Topology

namespace Published2.Links.Covering

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
  [a : AddAction (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) E] {p : C(E, X)}

/-- **The fundamental group of a maximal abelian covering.**  Let `p : E → X` be an official maximal
abelian covering and `e` a point of `E`.  The isomorphism of the theorems from `π₁(E, e)` to the
commutator subgroup of `π₁(X, p e)`, for the maximal abelian covering of the theorems at the base
point `p e` that corresponds to `p`, is the official one. -/
theorem groupEquivCommutator_eq (hp : IsMaximalAbelianCovering p) (e : E) :
    ((maximalAbelianCoverEquiv (p e)).symm ⟨E, _, a, p, hp⟩).groupEquivCommutator (e₀ := e) rfl =
      MaximalAbelianCovering.fundamentalGroupEquiv hp e := by
  refine MulEquiv.ext fun γ => Subtype.ext ?_
  exact (FundamentalGroup.mapOfEq_apply p rfl γ).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)

end Published2.Links.Covering
