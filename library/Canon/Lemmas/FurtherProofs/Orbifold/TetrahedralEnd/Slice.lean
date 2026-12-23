/-
The link of a tetrahedral point of a foam, with its flat bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Wedge
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Trivial
import Canon.Lemmas.FurtherProofs.Orbifold.TetrahedralEnd.LocalGroups

/-!
# The link of a tetrahedral point

The quotient of the unit quaternions by the even sign changes of their four coordinates is an
orbifold, with the edges of a tetrahedron as its singular set.  The trivial bundle of quaternions,
on which the isometries `x ↦ ± p x p⁻¹` act by the conjugations with `p`, is a flat bundle over it.

## Main definitions

* `FurtherProofs.Orbifold.TetrahedralEnd.bundle`: the bundle.
* `FurtherProofs.Orbifold.TetrahedralEnd.slice`: the slice, without a perturbation.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold
open StatementNotions.Berger (S3)

noncomputable section

namespace FurtherProofs.Orbifold.TetrahedralEnd

open OrbifoldSpace IsFiniteQuotient

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one action

variable {X : Type} [TopologicalSpace X] {p : S3 → X}
  (h : IsFiniteQuotient (𝓡 3) (ℤˣ × ℤˣ × ℤˣ) p)

/-- The signs act on the trivial bundle by conjugations. -/
theorem isAction_signTurn : IsAction (isIsometry_move h)
    (InstantonKnot.QuaternionBundle.trivial roundFrame).toMetricBundle
      fun g _ => signTurn g.2.1 g.2.2 :=
  isAction_trivial _ fun _ _ v => (signTurn_signTurn _ _ _ _ v).symm

variable [MeasurableSpace S3] [BorelSpace S3]

/-- **The flat bundle** over the link of a tetrahedral point. -/
def bundle : letI := h.orbifoldSpace; QuaternionBundle (metricFrame (isIsometry_move h)) :=
  quaternionBundle (isAction_signTurn h) fun g _ => signTurn_map_mul g.2.1 g.2.2

variable [CompactSpace X] [T2Space X]

/-- **The link of a tetrahedral point**, with the round metric and without a perturbation. -/
def slice : SliceDatum (𝓡 3) :=
  letI := h.orbifoldSpace
  haveI := isNearlyDouble h
  { Slice := X
    frame := metricFrame (isIsometry_move h)
    bundle := bundle h
    term := 0 }

end FurtherProofs.Orbifold.TetrahedralEnd
