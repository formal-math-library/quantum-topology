/-
Signs of the linearised equations on a cylinder which give the official signs of trajectories.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Datum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.Ends

/-!
# Official signs

In the complex of monopole Floer homology the trajectories of index one are counted with signs.  The
signs of the linearised equations on the cylinder are official if they give these numbers.  The
velocity of a trajectory spans the kernel of its linearised equation, so a condition which is not
constant in this direction makes the equation an isomorphism.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.HasOfficialSigns D d o`
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable (D : SliceDatum)

/-- The orientations `o` on the cylinder are **official** for the orientation data `d`: each
trajectory `z` of index one has one official sign `σ`, and the linearised equation with a condition
has this sign if the condition falls in the direction of the velocity of `z`, that is, if it grows
when `z` is moved to later times. -/
def HasOfficialSigns (d : D.OrientationData) (o : D.Signs) : Prop :=
  ∀ {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}
    {s t : D.CriticalClass}, IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z →
    s.IsRepresentedBy x → t.IsRepresentedBy y →
    HasDimension D.isLocalFrameOn D.field D.perturbation (fun τ => blowUp D.frame (z τ)) 1 →
    (∃ τ, z τ ≠ z 0) → ∃ σ : ℤ,
      (∀ σ', d.IsSignOf (fun γ β => IsRigidBorder D.isLocalFrameOn D.field D.perturbation γ β ∧
        β.m = 0) s t (unparametrisedOrbit (e := D.frame) D.isLocalFrameOn D.field
          fun τ => blowUp D.frame (z τ)) σ' ↔ σ' = σ) ∧
      ∀ (f : (ℝ × D.Slice → PairSpace) → ℝ) L,
        ((D.family Unit).problem fun _ => f).IsLinearization ((), D.pathEquiv (0, z)) L →
        L.IsInvertible → ∀ J, D.spinc.pairs.IsJet J.1 (D.pathEquiv (0, timeDeriv 1 z)) →
          (o (limits s t)).sgn ((), D.pathEquiv (0, z)) L = -SignType.sign (L ((), J)).2 * σ

end FurtherProofs.MonopoleKnot.SliceDatum
