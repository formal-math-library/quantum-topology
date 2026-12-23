/-
Surfaces that turn closed boundaries into open ones.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.Annulus
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Neck

/-!
# Capping closed boundaries

An annulus with one incoming closed and one outgoing open boundary turns closed boundaries into open
ones that are alone on their boundary circles.  Long strips and annuli make the collars of the
surfaces to which they are glued constant.

## Main definitions

* `FurtherNotions.CircleCapping.IsCapping`: the surfaces that consist of one such annulus for each
  closed boundary and the thinnest strip for each open one.
* `FurtherNotions.CircleCapping.IsLong`: long strips and annuli.
-/

open Set Manifold StatementNotions.OpenModuli ChainFactorization
open FurtherNotions.OpenClosedModuli (collarCentre)
open scoped Manifold ContDiff

universe u

noncomputable section

namespace FurtherNotions.CircleCapping

variable {L : Type u} {α : OpenClosedBoundary L} {β : OpenBoundary L}

/-- The surface `A` consists of an annulus for each closed boundary, parametrised by `g`, and the
thinnest strip for each open one.  The collar of the closed boundary is the part of the annulus near
the circle, and that of the new open boundary the part near the half-circle. -/
structure IsCapping (A : OpenClosedFamily α β.1 0)
    (e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin β.1.numOpen)
    (g : Fin α.numClosed → EuclideanHalfSpace 2 → A.carrier) : Prop where
  isLocalDiffeomorphAt : ∀ k, ∀ x ∈ annulus 1, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (g k) x
  holomorphic : ∀ b k, ∀ x ∈ annulus 1, ∀ v : Plane, mfderiv (𝓡∂ 2) (𝓡∂ 2) (g k) x (planeI v) =
    A.J b (g k x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (g k) x v)
  eq_of_eq : ∀ k k', ∀ x ∈ annulus 1, ∀ x' ∈ annulus 1, g k x = g k' x' → k = k' ∧ x = x'
  ne_incoming : ∀ k, ∀ x ∈ annulus 1, ∀ k' b z, g k x ≠ A.incoming (.inr k') b z
  mem_range : ∀ b p, (∃ k, ∃ x ∈ annulus 1, g k x = p) ∨ ∃ k z, A.incoming (.inr k) b z = p
  incoming_closed : ∀ k b z, A.incoming (.inl k) b z = g k z.1
  outgoing_closed : ∀ k b z, A.outgoing (.inr (e (.inl k))) b z = g k (dilate z.1)
  outgoing_open : ∀ k b (z : halfAnnulus),
    A.outgoing (.inr (e (.inr k))) b z = A.incoming (.inr k) b z

/-- The incoming and the outgoing collars differ by the factor `5`. -/
def IsLong {n : ℕ} (S : OpenClosedFamily α α n) : Prop :=
  ∀ k k' b z w, S.incoming k b z = S.outgoing k' b w ↔
    k = k' ∧ z.1.1 - collarCentre k = (5 : ℝ) • (w.1.1 - collarCentre k')

end FurtherNotions.CircleCapping
