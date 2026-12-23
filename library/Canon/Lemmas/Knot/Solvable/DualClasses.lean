/-
Classes in coverings of a 4-manifold that are dual to each other.
-/
import Canon.FurtherNotions.IntersectionNumber
import Mathlib.GroupTheory.Solvable
import Mathlib.LinearAlgebra.Dimension.Basic

/-!
# Dual classes in coverings of a 4-manifold

An `(a)`-Lagrangian with `(b)`-duals of an `H₁`-bordism `W` is given by classes `ℓ_i` of the
covering `W⁽ᵃ⁾` and `d_i` of `W⁽ᵇ⁾`.  Some of the conditions on these classes follow from the
others: it is enough to know the numbers `λ_a(ℓ_i, ℓ_j)` and `λ_b(ℓ_i, d_j)` and the rank of
`H₂(W; ℤ)`.  These are the conditions that one can check and that behave well under gluing.

## Main definition

* `Supplements.HasDualClasses a b W`: the 4-manifold `W` has such classes.
-/

open AlgebraicTopology CategoryTheory TopManifold

noncomputable section

namespace Supplements

/-- The 4-manifold `W` has **dual classes** of the levels `a` and `b`, for `b ≤ a`: there are
classes `ℓ₁, …, ℓ_k` in `H₂(W⁽ᵃ⁾; ℤ)` and `d₁, …, d_k` in `H₂(W⁽ᵇ⁾; ℤ)` with `λ_a(ℓ_i, ℓ_j) = 0`
and `λ_b(ℓ_i, d_j) = δ_ij`, and the rank of `H₂(W; ℤ)` is `2k`.  Here `W⁽ⁿ⁾` is the regular covering
of `W` that belongs to the `n`-th derived subgroup of `π₁(W)`, with the Wall form `λₙ`. -/
def HasDualClasses (a b : ℕ) (W : Type) [TopologicalSpace W] : Prop :=
  ∃ (E' E : Type) (_ : TopologicalSpace E') (_ : TopologicalSpace E) (r : C(E', E)) (q : C(E, W))
    (e : E') (o' : Orientation (2 + 2) E') (o : Orientation (2 + 2) E) (k : ℕ)
    (l : Fin k → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of E'))
    (d : Fin k → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of E)),
    (∀ i j, FurtherNotions.Wall.IsIntersectionNumber o' (q.comp r) (e₀ := e) (derivedSeries _ a)
      (l i) (l j) 0) ∧
    (∀ i j, FurtherNotions.Wall.IsIntersectionNumber o q (e₀ := r e) (derivedSeries _ b)
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom r)).hom (l i)) (d j) (if i = j then 1 else 0)) ∧
    Module.rank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) = 2 * k

end Supplements
