/-
The densities of the energy and the charge of the connections of a spin-c structure, and the
perturbed Chern-Simons-Dirac functional of a slice.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Functional
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Basic

/-!
# Energy and charge

The energy of a connection on the determinant line of a spin-c structure is the norm of the
self-dual part of its curvature plus twice the charge.  On a neck the charge is the derivative of the
Chern-Simons functional of the slices.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.energyDensity`,
  `FurtherProofs.MonopoleKnot.SpincBundle.chargeDensity`: the densities.
* `FurtherProofs.MonopoleKnot.SliceDatum.functional`: the perturbed functional.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The perturbed Chern-Simons-Dirac functional of a slice, one of the functions with the perturbed
gradient. -/
def SliceDatum.functional (D : SliceDatum) (x : MonopoleFloer.Field D.Slice) : ℝ :=
  chernSimonsDirac D.isLocalFrameOn D.field x + D.isTame.exists_gradient.choose x

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} (S : SpincBundle T)
  (a : M → PiLp 2 fun _ : Fin 4 => ℝ) (x : M)

namespace SpincBundle

/-- The density of the energy of the connection given by the form `a`. -/
def energyDensity : ℝ :=
  ∑ i : Fin 3, (S.curvature a 0 i.succ x ^ 2 + S.curvature a (i + 1).succ (i + 2).succ x ^ 2)

/-- The density of the square of the first Chern class, up to a factor. -/
def chargeDensity : ℝ :=
  -∑ i : Fin 3, S.curvature a 0 i.succ x * S.curvature a (i + 1).succ (i + 2).succ x

/-- **The energy is the norm of the self-dual part plus twice the charge.** -/
theorem energyDensity_eq : S.energyDensity a x =
    ∑ i, PropertyP.selfDual (fun j k => S.curvature a j k x) i ^ 2 + 2 * S.chargeDensity a x := by
  simp only [energyDensity, chargeDensity, PropertyP.selfDual, Fin.sum_univ_three]
  ring

end SpincBundle

end FurtherProofs.MonopoleKnot
