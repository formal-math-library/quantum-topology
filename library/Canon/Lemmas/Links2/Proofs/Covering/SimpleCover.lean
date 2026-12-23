import Canon.Lemmas.Covering.MaximalAbelianUnique
import Canon.Lemmas.Links2.Proofs.Covering.MaximalAbelian
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoverExists

/-!
# The maximal abelian covering glued from simple sets

Over a path-connected and locally path-connected space with an open cover by path-connected sets in
which paths with the same end points are homotopic in the space, the theorems on torsions glue a
maximal abelian covering from copies of these sets.  It is an official maximal abelian covering, and
every official maximal abelian covering is isomorphic to it, by exactly one isomorphism for every
choice of two points over one point of the space.

## Main results

* `Published2.Links.Covering.isMaximalAbelianCovering_simpleCover`
* `Published2.Links.Covering.existsUnique_homeomorph_simpleCover`
-/

open CategoryTheory AlgebraicTopology Topology

namespace Published2.Links.Covering

variable {X : Type} [TopologicalSpace X] {x : X} [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] [TopologicalSpace (Abelianization (FundamentalGroup X x))]
  [DiscreteTopology (Abelianization (FundamentalGroup X x))] (U : Canon.SimpleCover X)

/-- **The covering glued from simple sets is an official maximal abelian covering** for the action
of the first homology group in which the class of an element of the fundamental group acts as that
element. -/
theorem isMaximalAbelianCovering_simpleCover
    [AddAction (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) (U.maximalAbelianCover (x := x)).Total]
    (h : ∀ (γ : FundamentalGroup X x) (y : (U.maximalAbelianCover (x := x)).Total),
      loopClass x (Additive.ofMul γ) +ᵥ y = Abelianization.of γ • y)
    (p : C((U.maximalAbelianCover (x := x)).Total, X))
    (hp : ⇑p = (U.maximalAbelianCover (x := x)).proj) : IsMaximalAbelianCovering p := by
  obtain ⟨p, hc⟩ := p
  obtain rfl : p = _ := hp
  exact (isMaximalAbelianCovering_iff h _).2
    ⟨(U.maximalAbelianCover (x := x)).isQuotientCoveringMap,
      (U.maximalAbelianCover (x := x)).pathConnected, (U.maximalAbelianCover (x := x)).monodromy_eq⟩

/-- **The official maximal abelian covering is the one glued from simple sets.**  For a point `b` of
an official maximal abelian covering `p : E → X` and a point `a` of the glued covering over the same
point of `X`, there is exactly one homeomorphism over `X` from the glued covering to `E` that sends
`a` to `b` and under which an element of the fundamental group acts as its homology class. -/
theorem existsUnique_homeomorph_simpleCover {E : Type} [TopologicalSpace E]
    [AddAction (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) E] {p : C(E, X)}
    (hp : IsMaximalAbelianCovering p) {a : (U.maximalAbelianCover (x := x)).Total} {b : E}
    (hab : (U.maximalAbelianCover (x := x)).proj a = p b) :
    ∃! Φ : (U.maximalAbelianCover (x := x)).Total ≃ₜ E,
      (∀ y, p (Φ y) = (U.maximalAbelianCover (x := x)).proj y) ∧
      (∀ (γ : FundamentalGroup X x) (y : (U.maximalAbelianCover (x := x)).Total),
        Φ (Abelianization.of γ • y) = loopClass x (Additive.ofMul γ) +ᵥ Φ y) ∧ Φ a = b := by
  let _ := actionEquiv (x := x) _ (U.maximalAbelianCover (x := x)).action
  have hact := loopClass_vadd_actionEquiv (U.maximalAbelianCover (x := x)).action
  have hU := isMaximalAbelianCovering_simpleCover U hact
    ⟨_, (U.maximalAbelianCover (x := x)).isQuotientCoveringMap.continuous⟩ rfl
  obtain ⟨Φ, h₁, h₂, h₃⟩ := hU.exists_homeomorph hp hab
  refine ⟨Φ, ⟨h₁, fun γ y => ?_, h₃⟩, fun Ψ hΨ =>
    hU.homeomorph_ext hp hΨ.1 h₁ (hΨ.2.2.trans h₃.symm)⟩
  rw [← hact]
  exact h₂ _ y

end Published2.Links.Covering
