import Canon.Lemmas.Links2.Proofs.Covering.MaximalAbelian
import Canon.Lemmas.Port.Notions.Manifold.Torsion.CellularComplex

/-!
# The second copy of the maximal abelian coverings

The structure `Port.MaximalAbelianCover` repeats `Canon.MaximalAbelianCover` field by field, so it
agrees with the official `IsMaximalAbelianCovering` as well.

## Main definitions

* `Published2.Links.Covering.portMaximalAbelianCoverEquiv`: the maximal abelian coverings of the
  second copy at a base point are the official maximal abelian coverings.
-/

open CategoryTheory AlgebraicTopology Topology

noncomputable section

namespace Published2.Links.Covering

variable {X : Type} [TopologicalSpace X]

/-- The two copies of the structure of a maximal abelian covering have the same fields. -/
def portCoverEquiv (x : X) : Port.MaximalAbelianCover X x ≃ Canon.MaximalAbelianCover X x where
  toFun P := ⟨P.Total, P.proj, P.isQuotientCoveringMap, P.pathConnected, P.monodromy_eq⟩
  invFun P := ⟨P.Total, P.proj, P.isQuotientCoveringMap, P.pathConnected, P.monodromy_eq⟩

/-- **The maximal abelian coverings of the second copy are the official ones.** For every space `X`
and base point `x` they correspond to each other, with the same total space, the same projection
and the action carried over by the Hurewicz isomorphism. -/
def portMaximalAbelianCoverEquiv (x : X) : Port.MaximalAbelianCover X x ≃
    Σ (E : Type) (_ : TopologicalSpace E)
      (_ : AddAction (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) E),
      {p : C(E, X) // IsMaximalAbelianCovering p} :=
  (portCoverEquiv x).trans (maximalAbelianCoverEquiv x)

variable {x : X}

/-- The correspondence keeps the projection. -/
theorem portMaximalAbelianCoverEquiv_proj (P : Port.MaximalAbelianCover X x) (e : P.Total) :
    (portMaximalAbelianCoverEquiv x P).2.2.2.1 e = P.proj e :=
  rfl

/-- The correspondence keeps the action: an element of the fundamental group acts on the total
space as its homology class. -/
theorem portMaximalAbelianCoverEquiv_vadd (P : Port.MaximalAbelianCover X x)
    (γ : FundamentalGroup X x) (e : P.Total) :
    (portMaximalAbelianCoverEquiv x P).2.2.1.vadd (loopClass x (Additive.ofMul γ)) e =
      Abelianization.of γ • e :=
  maximalAbelianCoverEquiv_vadd (portCoverEquiv x P) γ e

end Published2.Links.Covering
