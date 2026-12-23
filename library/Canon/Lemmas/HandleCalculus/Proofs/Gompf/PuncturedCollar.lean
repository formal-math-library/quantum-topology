/-
Collars of punctured three-manifolds in four-manifolds.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Basic
import Canon.Lemmas.Manifold.Orientation.Line

/-!
# Collars of punctured three-manifolds

The part of a closed four-manifold over a ball of dimension three is, in general position, a
three-manifold with the standard end, that is a closed three-manifold `L` less a point.  It has a
collar in the four-manifold.

## Main definitions

* `HandleCalculus.Gompf.IsPuncturedCollar`: a positive collar of `L` less a point.
-/

open Set
open HandleCalculus.Wall (ClosedFour)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {M : ClosedFour} {L : BordismB.ClosedOrientedManifold 3}

/-- The map `b` is, at the heights below `δ`, a positive collar in the four-manifold `M` of the
three-manifold `L` less the point `y₀`. -/
structure IsPuncturedCollar (b : ℝ × L.carrier → M.carrier) (y₀ : L.carrier) (δ : ℝ) : Prop where
  pos : 0 < δ
  isLocalDiffeomorphAt : ∀ p : ℝ × L.carrier, |p.1| < δ → p.2 ≠ y₀ →
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ b p
  preservesAt : ∀ p : ℝ × L.carrier, |p.1| < δ → p.2 ≠ y₀ →
    (Manifold.lineOrientation.prod L.orientation).PreservesAt M.orientation b p
  injOn : InjOn b {p | |p.1| < δ ∧ p.2 ≠ y₀}

end HandleCalculus.Gompf
