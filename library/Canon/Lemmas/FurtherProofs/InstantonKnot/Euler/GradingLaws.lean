/-
The laws of the canonical grading modulo two of instanton homology.
-/
import Canon.InstantonFloer.Admissible.CanonicalParity
import Canon.Lemmas.InstantonFloer.Admissible.DegreePart
import Canon.Lemmas.InstantonFloer.Admissible.MapOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Moves
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps

/-!
# The laws of the canonical grading

## Main definitions

* `FurtherProofs.InstantonKnot.GradingLaws`: the canonical grading modulo two of the instanton
  homology of marked manifolds exists, and diffeomorphisms keep it.
-/

open scoped Manifold ContDiff
open InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap)

namespace FurtherProofs.InstantonKnot

/-- The laws of the canonical grading modulo two of the instanton homology of marked manifolds. -/
structure GradingLaws : Prop where
  /-- The canonical grading exists. -/
  exists_isCanonicalParity : ∀ {A : Marked} {a : FloerData A.orientation A.curve}
    (d : OrientationData a), ∃ ε, GaugeAnalysis.IsCanonicalParity d ε
  /-- It is a grading. -/
  isParity : ∀ {A : Marked} {a : FloerData A.orientation A.curve} (d : OrientationData a)
    {ε : a.CriticalClass → ZMod 2}, GaugeAnalysis.IsCanonicalParity d ε → d.IsParity ε
  /-- Diffeomorphisms keep it. -/
  exists_equiv_of_diffeomorph : ∀ {A B : Marked} (f : A.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ B.Y),
    A.orientation.Preserves B.orientation f → BoundsModTwo (symmDiff (f '' A.curve) B.curve) →
    ∀ {a : FloerData A.orientation A.curve} (d : OrientationData a)
      {b : FloerData B.orientation B.curve} (d' : OrientationData b),
    ∃ e : d.homology ≃ₗ[ℂ] d'.homology,
      (∀ θ, IsCircleMap θ → ∀ x, e (d.muOfMap (θ ∘ f) x) = d'.muOfMap θ (e x)) ∧
      (∀ x, e (d.muPoint x) = d'.muPoint (e x)) ∧
      ∀ ε ε', GaugeAnalysis.IsCanonicalParity d ε → GaugeAnalysis.IsCanonicalParity d' ε' →
        ∀ q, ∀ x ∈ d.degreePart ε q, e x ∈ d'.degreePart ε' q

end FurtherProofs.InstantonKnot
