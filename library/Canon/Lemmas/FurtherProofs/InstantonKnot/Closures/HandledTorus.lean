/-
Tori with handles.
-/
import Canon.Surface.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Tori with handles

A closed surface of genus `h + 1` is a torus with a surface of genus `h` put in for a disc.  The
coordinates of the torus are kept, so that circles and maps to the circle can be written down.

## Main definitions

* `InstantonKnot.IsHandledTorus h N J`: the map `J` of the torus, which is not used on the set `N`.
-/

open scoped Manifold ContDiff
open Set

namespace FurtherProofs.InstantonKnot

attribute [local instance] finrank_real_complex_fact'

/-- By the map `J` the surface `F` of genus `h + 1` contains the torus without the closed set `N`,
which lies in a quarter of the circle in both coordinates. -/
structure IsHandledTorus {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] (h : ℕ) (N : Set (Circle × Circle))
    (J : Circle × Circle → F) : Prop where
  isOfType : Surface.IsOfType F (h + 1) 0 0
  isClosed : IsClosed N
  neg : ∀ x ∈ N, ((x.1 : ℂ).re < 0 ∧ (x.1 : ℂ).im < 0) ∧ (x.2 : ℂ).re < 0 ∧ (x.2 : ℂ).im < 0
  injOn : InjOn J Nᶜ
  isLocalDiffeomorphAt : ∀ x ∉ N, IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ J x

end FurtherProofs.InstantonKnot
