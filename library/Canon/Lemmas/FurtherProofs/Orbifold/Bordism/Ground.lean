/-
Closed 3-manifolds with a link and a bundle near an arc.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.Oriented
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FormAlgebra

/-!
# Grounds

Links and surfaces move in a closed 3-manifold, and in its product with the line, but near a closed
set, the core, they stand still.  Off the core the quaternionic bundle is made of functions and
forms; near it the bundle is given.

## Main definitions

* `FurtherProofs.Orbifold.Ground Y`: the manifold with a link, and the bundle near the core.
* `FurtherProofs.Orbifold.Ground.IsLink`: the metric and the bundle of another link.
* `FurtherProofs.Orbifold.Ground.IsTotal`: the metric and the bundle of a surface in the product
  of the line with the manifold.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable (Y : Type) [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

/-- A closed 3-manifold with a link, and a bundle near a closed set, the core.  Off the core the
bundle is that of the functions and one-forms. -/
structure Ground where
  /-- A metric frame of the manifold, which gives its orientation. -/
  base : InstantonKnot.MetricFrame (𝓡 3) Y 3
  /-- The link. -/
  link : ConeStructure (𝓡 3) Y
  /-- The manifold with the cone angle `π` along the link, as an orbifold. -/
  Space : Type
  [topologicalSpace : TopologicalSpace Space]
  [orbifoldSpace : OrbifoldSpace (𝓡 3) Space]
  /-- The points of the orbifold are those of the manifold. -/
  point : Space ≃ₜ Y
  isLocalDiffeomorphAt (x : Space) :
    OrbifoldSpace.IsLocalDiffeomorphAt (Y := ConeManifold link) (𝓡 3) (𝓡 3) point x
  /-- The metric near the core. -/
  frame : MetricFrame (𝓡 3) Space 3
  det_pos {y : Cover (𝓡 3) Space} : y ∈ regular →
    0 < (frame.cover.derivMatrix base (point ∘ proj) y).det
  /-- The bundle near the core. -/
  bundle : QuaternionBundle frame
  /-- The closed set off which the bundle is made of forms. -/
  core : Set Y
  isClosed_core : IsClosed core
  /-- The open set over which the metric and the bundle are used. -/
  region : Set Y
  isOpen_region : IsOpen region
  core_subset : core ⊆ region
  agreesAlong : bundle.AgreesAlong frame.formAlgebra.toMetricBundle
    (OpenPartialHomeomorph.ofSet (point ⁻¹' (region \ core))
      ((isOpen_region.sdiff isClosed_core).preimage point.continuous))

namespace Ground

instance (G : Ground Y) : TopologicalSpace G.Space := G.topologicalSpace
instance (G : Ground Y) : OrbifoldSpace (𝓡 3) G.Space := G.orbifoldSpace

variable {Y} (G : Ground Y)

/-- The region as a part of the manifold with another link. -/
def part (C : ConeStructure (𝓡 3) Y) : OpenPartialHomeomorph G.Space (ConeManifold C) :=
  G.point.toOpenPartialHomeomorph.trans (OpenPartialHomeomorph.ofSet (X := Y) _ G.isOpen_region)

/-- The metric `T` and the bundle `F` of the manifold with the link `C`: over the region they are
those of the ground, and off the core the bundle is that of the functions and one-forms. -/
structure IsLink {C : ConeStructure (𝓡 3) Y} {T : MetricFrame (𝓡 3) (ConeManifold C) 3}
    (F : QuaternionBundle T) : Prop where
  isPositiveOver : T.IsPositiveOver G.base
  isIdentification : G.frame.IsIdentification T (G.part C)
  agreesAlong_part : G.bundle.AgreesAlong F.toMetricBundle (G.part C)
  agreesAlong : F.AgreesAlong T.formAlgebra.toMetricBundle
    (OpenPartialHomeomorph.ofSet (X := ConeManifold C) G.coreᶜ G.isClosed_core.isOpen_compl)

variable (D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y))

/-- The product of the line with the region as a part of the product with a surface. -/
def still : OpenPartialHomeomorph (ℝ × G.Space) (ConeManifold D) :=
  ((Homeomorph.refl ℝ).prodCongr G.point).toOpenPartialHomeomorph.trans
    (OpenPartialHomeomorph.ofSet (X := ℝ × Y) (univ ×ˢ G.region) (isOpen_univ.prod G.isOpen_region))

variable {D}

/-- The metric `T` and the bundle `F` of the product of the line with the manifold, with the surface
`D`: over the region they are those of the ground and do not depend on the time, and off the core
the bundle is that of the functions and self-dual two-forms. -/
structure IsTotal {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
    (F : QuaternionBundle T) : Prop where
  isPositiveOver : T.IsPositiveOver G.base.cylinder
  isIdentification : G.frame.cylinder.IsIdentification T (G.still D)
  agreesAlong_still : G.bundle.cylinder.AgreesAlong F.toMetricBundle (G.still D)
  agreesAlong : F.AgreesAlong T.selfDualAlgebra.toMetricBundle
    (OpenPartialHomeomorph.ofSet (X := ConeManifold D) (univ ×ˢ G.core : Set (ℝ × Y))ᶜ
      (isClosed_univ.prod G.isClosed_core).isOpen_compl)

end Ground

end FurtherProofs.Orbifold
