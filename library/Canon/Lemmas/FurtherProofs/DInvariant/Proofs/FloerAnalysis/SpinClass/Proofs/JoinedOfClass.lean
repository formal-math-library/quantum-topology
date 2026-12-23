/-
Generators of one Spin^c class are joined by a class of Whitney disks.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.JoinedOfFrame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinClass.Proofs.FrameExists

/-!
# Generators of one class are joined

A closed oriented three-manifold has a smooth frame, so generators of one class are joined by a
class of Whitney disks.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Lemma 2.19.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.SpinClass.joined_of_mem_spinGenerators`
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.CurveFamily

namespace FurtherProofs.DInvariant.FloerAnalysis.SpinClass

open _root_.FloerAnalysis _root_.FloerAnalysis.SpinClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **Generators of one class are joined** by a class of Whitney disks. -/
theorem joined_of_mem_spinGenerators (D : AnalyticDiagram o)
    {s : Manifold.VectorFieldClass (𝓡 3) M} {x y : D.Generator} (hx : x ∈ D.spinGenerators s)
    (hy : y ∈ D.spinGenerators s) :
    Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) := by
  have : ConnectedSpace M := D.isDiagram.isPointed.isHeegaardSplitting.connectedSpace
  obtain ⟨e, he⟩ := exists_isLocalFrameOn o
  exact joined_of_isLocalFrameOn he D hx hy

end FurtherProofs.DInvariant.FloerAnalysis.SpinClass
