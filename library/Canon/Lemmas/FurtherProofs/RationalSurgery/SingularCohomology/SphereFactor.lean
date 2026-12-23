/-
Classes of spheres: the cohomology of a product with a sphere.
-/
import Canon.AlgebraicTopology.CupProduct
import Canon.Lemmas.SingularCohomology.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Topology.Homotopy.Contractible

/-!
# Cohomology of products with a sphere

A class `x` of degree `d` of a pointed space `S` is a *sphere class* when for every space `Y`
every class of `Y × S` is `p* α + p* β ⌣ q* x` with `β` unique.  Two contractible open sets with
intersection carrying a sphere class of degree `d` give one of degree `d + 1`: every class that
vanishes at the base point is the connecting image of a class of `Y × (U ∩ V)`.  The two-point
space carries one of degree `0`, so each sphere carries one of its dimension.  No computation of
the cohomology of the sphere itself is needed.

## Main definitions

* `AlgebraicTopology.IsSphereClass R d x e`: the property.
-/

universe u w

open CategoryTheory Simplicial Opposite

noncomputable section

namespace FurtherProofs.RationalSurgery.AlgebraicTopology

open _root_.AlgebraicTopology

variable {R : Type w} [CommRing R]

/-- Cup products are natural. -/
theorem singularCohomologyB.map_cupProductB {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {p q : ℕ} (f : C(X, Y)) (a : singularCohomologyB R Y R p)
    (b : singularCohomologyB R Y R q) :
    singularCohomologyB.map R R (p + q) f (cupProductB (LinearMap.mul R R) a b) =
      cupProductB (LinearMap.mul R R) (singularCohomologyB.map R R p f a)
        (singularCohomologyB.map R R q f b) := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq b
  rfl

end FurtherProofs.RationalSurgery.AlgebraicTopology
