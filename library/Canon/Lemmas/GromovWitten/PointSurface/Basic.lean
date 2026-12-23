/-
Nodal Riemann surfaces that are the complex points of a curve.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Basic.NodalCurve
import Canon.Lemmas.StatementNotions.CompactSupport.SchemePoints

/-!
# The surface of the complex points of a curve

The complex points of a curve with at most nodes are a nodal Riemann surface.  The regular functions
of the curve are the meromorphic functions on the normalisation that are holomorphic where they are
regular and have the same value on the two branches of a node.

## Main definitions

* `GromovWitten.IsPointSurface`: a nodal Riemann surface is that of the points of a curve.
-/

open CategoryTheory AlgebraicGeometry Function Set StableMappingClass.Moduli
open AlgebraicGeometry.Scheme.ValuedPoints (evalOrZero)
open StatementNotions.SchemePoints (pointsIn)
open scoped Manifold

namespace GromovWitten

/-- A nodal Riemann surface is the *surface of the complex points* of a curve by a map `q` of its
normalisation to these points: the map is onto and identifies exactly the two branches of each node,
and the regular functions on an open set `U` are the meromorphic functions on the normalisation that
are holomorphic over `U` and have the same value on the two branches of the nodes in `U`. -/
structure IsPointSurface {n : ℕ} (N : NodalCurve n) {X : Over (Spec (CommRingCat.of ℂ))}
    (q : N.carrier → analyticPoints X) : Prop where
  surjective : Surjective q
  apply_eq_iff {x y : N.carrier} : q x = q y ↔ x = y ∨ s(x, y) ∈ N.nodePairs
  exists_function {U : X.left.Opens} (s : Γ(X.left, U)) : ∃ F : N.carrier → ℂ,
    RiemannSurface.MeromorphicOn F univ ∧ ∀ x, q x ∈ pointsIn U →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x ∧ F x = evalOrZero s (q x)
  exists_section {U : X.left.Opens} {F : N.carrier → ℂ} (hF : RiemannSurface.MeromorphicOn F univ)
    (hd : ∀ x, q x ∈ pointsIn U → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x)
    (hn : ∀ x y, q x ∈ pointsIn U → q x = q y → F x = F y) :
    ∃ s : Γ(X.left, U), ∀ x, q x ∈ pointsIn U → F x = evalOrZero s (q x)

end GromovWitten
