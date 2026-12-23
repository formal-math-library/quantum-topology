/-
Official signs of the trajectories on which an equivariant function vanishes at time zero.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.Equivariant
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.OfficialSigns

/-!
# Official signs at the zeros of a section

A section of the line bundle of a basepoint cuts trajectories out of the moduli spaces of dimension
two.  The complex gives them signs.  On the cylinder they are the signs of the linearised equations
with a complex condition.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.HasOfficialCutSigns`: signs on the cylinder which are
  those of the complex.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable (D : SliceDatum)

/-- The orientations `o` on the cylinder are **official** at the zeros of `τ * f`, up to the sign
`ε`: each trajectory of dimension two on which `f` vanishes at time zero has one official sign `σ`,
and the linearised equations with the condition `f * conj g` have the sign `ε * σ`. -/
def HasOfficialCutSigns (d : D.OrientationData) (o : D.Signs)
    (τ f g : MonopoleFloer.Field D.Slice → ℂ) (ε : ℤ) : Prop :=
  ∀ {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}
    {s t : D.CriticalClass}, IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z →
    s.IsRepresentedBy x → t.IsRepresentedBy y →
    D.flow x y = 2 → f (z 0) = 0 → ∃ σ : ℤ,
      (∀ σ', d.IsSignOf (fun γ β => IsPlaneBorder D.isLocalFrameOn D.field D.perturbation
        (fun c => τ c.blowDown * f c.blowDown) γ β ∧ β.m = 0) s t
          (gaugeOrbit (e := D.frame) D.isLocalFrameOn D.field fun θ => blowUp D.frame (z θ)) σ' ↔
            σ' = σ) ∧
      ∀ L, ((D.family Unit).problem fun _ v => f (D.neck.slice v 0) *
        conj (g (D.neck.slice v 0))).IsLinearization ((), D.pathEquiv (0, z)) L →
          L.IsInvertible → (o (limits s t)).sgn ((), D.pathEquiv (0, z)) L = ε * σ

end FurtherProofs.MonopoleKnot.SliceDatum
