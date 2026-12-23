import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Raises
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Assembly

/-!
# What is asked of single knots

The reduction of the bound for negative definite fillings, and of the invariance under rational
homology cobordisms, to single knots is the same for every kind of correction term.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.KnotInputs`: what the reduction uses.
-/

open scoped Manifold ContDiff

open AlgebraicTopology FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

/-- What the reduction uses of a relation `P` between `Spin^c` structures and rationals. -/
structure KnotInputs (P : CorrectionTermFamily)
    (ord : BordismB.ClosedOrientedManifold 3 → ℕ) : Prop where
  /-- There is exactly one number on a rational homology sphere. -/
  existsUnique : ∀ (M : BordismB.ClosedOrientedManifold 3)
    (t : Manifold.VectorFieldClass (𝓡 3) M.carrier),
    Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier → ∃! d, P M t d
  /-- A cobordism raises it when it does so upside down. -/
  upsideDown : ∀ (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
    Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
    Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier → Raises P W.upsideDown → Raises P W
  /-- It is zero on the three-sphere. -/
  sphere : ∀ (M : BordismB.ClosedOrientedManifold 3)
    (t : Manifold.VectorFieldClass (𝓡 3) M.carrier),
    Nonempty (M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → P M t 0
  /-- A knot that enlarges `ord` raises it. -/
  rise : ∀ (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
    Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
    Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
    IsNegativeDefinite W.orientation → HasTwoHandles W 1 → ord M < ord N → Raises P W
  /-- A knot that keeps `ord` has its inequality from that of two knots that change it, as those
  of its blow-up in the other order. -/
  keep : ∀ (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
    Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
    Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
    IsNegativeDefinite W.orientation → HasTwoHandles W 1 → ord N = ord M →
    ∃ (M' : BordismB.ClosedOrientedManifold 3) (U : BordismB M N) (U₁ : BordismB M M')
      (U₂ : BordismB M' N),
      Manifold3.IsRationalHomologySphere (𝓡 3) M'.carrier ∧
      (Raises P U → Raises P W) ∧ HasSpinCuts U₁ U₂ U ∧
      IsNegativeDefinite U₁.orientation ∧ HasTwoHandles U₁ 1 ∧ ord M' ≠ ord M ∧
      IsNegativeDefinite U₂.orientation ∧ HasTwoHandles U₂ 1 ∧ ord N ≠ ord M'
  /-- One-handles can be cancelled: if two-handles raise it, so do one- and two-handles. -/
  oneTwo : (∀ (k : ℕ) (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
      Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
      IsNegativeDefinite W.orientation → HasTwoHandles W (k + 1) → Raises P W) →
    ∀ (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
      Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
      IsNegativeDefinite W.orientation → HasHandlesIn W {1, 2} → Raises P W

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
