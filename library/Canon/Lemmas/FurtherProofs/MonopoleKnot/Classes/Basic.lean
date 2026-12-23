/-
Isomorphisms of spin-c structures over Riemannian four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Identification
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SmoothAt
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Spinc

/-!
# Isomorphisms of spin-c structures

An isomorphism of spin-c structures over an isometry commutes with the action of vectors and of the
complex numbers on spinors.  So in orthonormal frames it is the multiplication by a function of
length one, which need not be continuous, as the frames are not.  Connections are not preserved.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.IsIso`: isomorphisms of spin-c structures along a
  partial isometry.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {T' : MetricFrame I' N 4}

/-- The function `g` of length one carries the spinors of `S` on the target of `j` to those of `S'`
on its source. -/
structure SpincBundle.IsIso (S' : SpincBundle T') (S : SpincBundle T)
    (j : OpenPartialHomeomorph N M) (g : N → ℂ) : Prop extends T'.IsIdentification T j where
  norm_eq_one : ∀ x ∈ j.source, ‖g x‖ = 1
  isSmoothAt_iff : ∀ (φ : M → ℍ[ℝ]), ∀ x ∈ j.source,
    S'.plus.IsSmoothAt (fun y => phase (g y) (φ (j y))) x ↔ S.plus.IsSmoothAt φ (j x)

end FurtherProofs.MonopoleKnot
