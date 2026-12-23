/-
The equations on a cylinder whose perturbation has a weight.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Equations
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Perturbed

/-!
# Equations on a cylinder

On the cylinder over a datum of monopole Floer theory the perturbation of the slices may have a
weight which depends on the time.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.equation`: these equations.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Cobordism

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {D : SliceDatum}
  {W : S.Cobordism (fun _ : Unit => D) fun _ : Unit => D}
  {j : Unit → OpenPartialHomeomorph (ℝ × D.Slice) M}

/-- The equation on a cylinder for the perturbation of the slices with the weight `β`.  Where it is
missing, the one-form `c` acts. -/
def IsCylinder.equation (h : W.IsCylinder j) {c : D.Slice → Fin 3 → ℝ}
    (hc : IsTame D.isLocalFrameOn D.field fun _ => (c, 0)) (β : ℝ → ℝ) : Equation T where
  metric := 1
  term v := (h.neck ()).term β v + ((h.neck ()).perturb hc).term (fun t => 1 - β t) v

end FurtherProofs.MonopoleKnot.SpincBundle.Cobordism
