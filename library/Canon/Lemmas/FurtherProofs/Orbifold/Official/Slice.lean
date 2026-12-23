/-
Closed bifolds of dimension three as slices of the ends of orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Bundle
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Vertices

/-!
# Slices which are bifolds

A closed bifold of dimension three with a metric, a bundle and a connection is a Riemannian orbifold
with a bundle of quaternion algebras.  With a perturbation it is the slice of an end.

## Main definitions

* `FurtherProofs.Orbifold.Official.BifoldSlice`: closed bifolds with a bundle.
* `FurtherProofs.Orbifold.Official.BifoldSlice.datum`: the data of an end.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb

noncomputable section

namespace FurtherProofs.Orbifold.Official

/-- A closed oriented bifold of dimension three with a metric, a bundle and a connection. -/
structure BifoldSlice where
  /-- The underlying manifold. -/
  Space : Type
  [topologicalSpace : TopologicalSpace Space]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Space]
  [isManifold : IsManifold (𝓡 3) ∞ Space]
  [compactSpace : CompactSpace Space]
  [t2Space : T2Space Space]
  [nonempty : Nonempty Space]
  /-- The singular set. -/
  singular : Set Space
  /-- The bifold structure. -/
  atlas : BifoldAtlas 3 (𝓡 3) Space singular
  isOriented : atlas.IsOriented
  convex_domain (i : atlas.Index) : Convex ℝ (atlas.domain i)
  /-- The metric. -/
  metric : BifoldMetric atlas
  /-- The bundle. -/
  bundle : BifoldBundle atlas
  /-- The connection. -/
  form : FrameOneForm atlas
  isConnection : bundle.IsConnection form

namespace BifoldSlice

variable (N : BifoldSlice)

instance : TopologicalSpace N.Space := N.topologicalSpace

instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N.Space := N.chartedSpace

instance : IsManifold (𝓡 3) ∞ N.Space := N.isManifold

instance : CompactSpace N.Space := N.compactSpace

instance : T2Space N.Space := N.t2Space

instance : Nonempty N.Space := N.nonempty

instance : MeasurableSpace N.Space := borel _

instance : BorelSpace N.Space := ⟨rfl⟩

/-- The orbifold. -/
abbrev Slice : Type := Bifold N.atlas

/-- The Riemannian metric. -/
abbrev frame : MetricFrame (𝓡 3) N.Slice 3 := metricFrame N.metric N.isOriented N.convex_domain

/-- The bundle of quaternion algebras. -/
abbrev quaternions : QuaternionBundle N.frame :=
  quaternionBundle N.metric N.isOriented N.convex_domain N.isConnection

/-- The slice of an end with the perturbation `S`. -/
def datum (S : SliceTerm N.quaternions) : SliceDatum (𝓡 3) where
  Slice := N.Slice
  frame := N.frame
  bundle := N.quaternions
  term := S

end BifoldSlice

end FurtherProofs.Orbifold.Official
