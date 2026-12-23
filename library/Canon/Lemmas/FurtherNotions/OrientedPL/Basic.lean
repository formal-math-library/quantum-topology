/-
Piecewise linear homeomorphisms of three-dimensional complexes that preserve orientations.
-/
import Canon.Topology.PiecewiseLinear.Triangulated
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Piecewise linear homeomorphisms and sets of positive orderings

An orientation of a three-dimensional complex is given by the set of the positive orderings of its
tetrahedra.  Whether a piecewise linear homeomorphism of the realisations carries one orientation
to another is read where it is affine from one tetrahedron into another.

## Main definitions

* `FurtherNotions.OrientedPL.IsOrientationPreserving e P Q`: the homeomorphism `e` carries `P` to `Q`.
-/

open Geometry.SimplicialComplex

noncomputable section

namespace FurtherNotions.OrientedPL

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {K : PreAbstractSimplicialComplex V}
  {L : PreAbstractSimplicialComplex W}

/-- The piecewise linear homeomorphism `e` of the standard realisations carries the orientation `P`
of `K` to the orientation `Q` of `L`.  Let four points `p i` lie in the tetrahedron of `v ∈ P`,
with images in the tetrahedron of `w ∈ Q`, such that `e` is affine on their convex hull.  Then the
determinant of the barycentric coordinates of the points in `v` and that of the images in `w` have
non-negative product. -/
def IsOrientationPreserving (e : PLEquiv K.realization L.realization) (P : Set (Fin 4 → V))
    (Q : Set (Fin 4 → W)) : Prop :=
  ∀ v ∈ P, ∀ w ∈ Q, ∀ p : Fin 4 → K.realization.space,
    (∀ i, ∀ x ∉ Set.range v, (p i : V →₀ ℝ) x = 0) →
    (∀ i, ∀ y ∉ Set.range w, (e.toEquiv (p i) : W →₀ ℝ) y = 0) →
    (∀ c ∈ _root_.stdSimplex ℝ (Fin 4), ∀ x : K.realization.space,
      (x : V →₀ ℝ) = ∑ i, c i • (p i : V →₀ ℝ) →
        (e.toEquiv x : W →₀ ℝ) = ∑ i, c i • (e.toEquiv (p i) : W →₀ ℝ)) →
      0 ≤ (Matrix.of fun i j => (p i : V →₀ ℝ) (v j)).det *
        (Matrix.of fun i j => (e.toEquiv (p i) : W →₀ ℝ) (w j)).det

end FurtherNotions.OrientedPL

end
