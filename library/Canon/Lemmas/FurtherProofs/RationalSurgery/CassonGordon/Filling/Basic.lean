/-
Fillings of a surface with a map to the circle.
-/
import Canon.Lemmas.Manifold.Orientation.Line
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Fillings of a surface with a map to the circle

A filling of an oriented surface `F` with a map `u` to the circle is an open oriented 3-manifold
with an end `ℝ × F` at positive infinity, compact off the end, and with a map to the circle which
is `u` on the collar.  It stands for a compact 3-manifold with boundary `F` to which `u` extends.

## Main definitions

* `Knot.CassonGordon.CircleFilling`.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot.CassonGordon

open FurtherProofs.RationalSurgery

/-- A filling of an oriented surface with a map to the circle: an open oriented 3-manifold with a
collar of the surface which ends at infinity, compact off every end of the collar, and a map to the
circle extending the given one. -/
structure CircleFilling {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    (oF : Manifold.Orientation (𝓡 2) F) (u : F → Circle) where
  /-- The points of the filling. -/
  space : Type
  [topologicalSpace : TopologicalSpace space]
  [t2Space : T2Space space]
  [secondCountable : SecondCountableTopology space]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 3)) space]
  [isManifold : IsManifold (𝓡 3) ∞ space]
  /-- The orientation. -/
  orientation : Manifold.Orientation (𝓡 3) space
  /-- The collar. -/
  collar : ℝ × F → space
  /-- The map to the circle. -/
  map : space → Circle
  /-- The collar is openly embedded. -/
  isOpenEmbedding_collar : IsOpenEmbedding collar
  /-- The collar is a local diffeomorphism. -/
  isLocalDiffeomorph_collar : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ collar
  /-- The collar preserves the orientation, the time coming first. -/
  preserves_collar : (Manifold.lineOrientation.prod oF).Preserves orientation collar
  /-- What is left of the filling without the end of the collar is compact. -/
  isCompact_core : ∀ t : ℝ, IsCompact (collar '' (Ioi t ×ˢ univ))ᶜ
  /-- The outer part of the collar is closed: the end lies at infinity. -/
  isClosed_collar : ∀ t : ℝ, IsClosed (collar '' (Ici t ×ˢ univ))
  /-- The map is smooth. -/
  contMDiff_map : ContMDiff (𝓡 3) (𝓡 1) ∞ map
  /-- On the collar the map is the given one. -/
  map_collar : ∀ p, map (collar p) = u p.2

namespace CircleFilling

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {oF : Manifold.Orientation (𝓡 2) F} {u : F → Circle}
  (C : CircleFilling oF u)

/-- The topology of a filling. -/
instance : TopologicalSpace C.space := C.topologicalSpace

/-- A filling is Hausdorff. -/
instance : T2Space C.space := C.t2Space

/-- A filling is second countable. -/
instance : SecondCountableTopology C.space := C.secondCountable

/-- The charts of a filling. -/
instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) C.space := C.chartedSpace

/-- A filling is a smooth manifold. -/
instance : IsManifold (𝓡 3) ∞ C.space := C.isManifold

end CircleFilling

end FurtherProofs.RationalSurgery.Knot.CassonGordon
