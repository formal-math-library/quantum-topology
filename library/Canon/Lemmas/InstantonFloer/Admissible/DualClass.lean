/-
The class modulo two that is dual to a link in a 3-manifold.
-/
import Canon.AlgebraicTopology.EuclideanGenerator
import Canon.Knot.Basic
import Canon.Manifold.Intersection

/-!
# The class modulo two dual to a link

A link in a 3-manifold has a Thom class modulo two, relative to its complement.  The absolute class
of it is dual to the link.

## Main definitions

* `RefinedNotions.IsDualModTwo`: classes that are dual to a link.
-/

open scoped Manifold ContDiff
open Set AlgebraicTopology

namespace RefinedNotions

/-- The class `c` modulo two is dual to the link `L` in the 3-manifold `Y`: it is the image of a
class of `(Y, Y ∖ L)` that restricts to the generator on every plane which meets `L` only in the
origin, and transversely there.  In a manifold without boundary every link has exactly one dual
class, by `RefinedNotions.exists_isDualModTwo` and `RefinedNotions.IsDualModTwo.eq`. -/
def IsDualModTwo {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {Y : Type} [TopologicalSpace Y]
    [ChartedSpace H Y] {n : ℕ} (L : Knot.Link I Y n)
    (c : singularCohomologyB (ZMod 2) Y (ZMod 2) 2) : Prop :=
  ∃ u : relativeCohomology (ZMod 2) Y (ZMod 2) L.carrierᶜ 2,
    relativeCohomology.forget (ZMod 2) Y (ZMod 2) L.carrierᶜ 2 u = c ∧
      ∀ (D : C(Fin 2 → ℝ, Y)) (hD : MapsTo D {0}ᶜ L.carrierᶜ), D 0 ∈ L.carrier →
        ContMDiff 𝓘(ℝ, Fin 2 → ℝ) I ∞ D →
          (∀ k, Manifold.Transverse 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ) I D (L k)) →
            relativeCohomology.map (ZMod 2) (ZMod 2) 2 D hD u =
              relativeCohomology.euclideanGenerator (ZMod 2) 2

end RefinedNotions
