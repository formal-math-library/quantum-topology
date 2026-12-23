/-
Grounds with a smaller region.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Ground
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FrameAt

/-!
# Grounds with a smaller region

The metric and the bundle of a ground are used over its region.  More links and surfaces stand on
the ground with a smaller region.

## Main definition

* `FurtherProofs.Orbifold.Ground.restrict`: the ground with a smaller region.

## Main results

* `FurtherProofs.Orbifold.Ground.IsLink.restrict`,
  `FurtherProofs.Orbifold.Ground.IsTotal.restrict`: links and surfaces on the ground.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherProofs.Orbifold.Ground

open OrbifoldSpace

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] (G : Ground Y) {U : Set Y}

/-- The ground whose region is the part of the region in an open set which contains the core. -/
def restrict (hU : IsOpen U) (hGU : G.core ⊆ U) : Ground Y :=
  { G with
    region := G.region ∩ U
    isOpen_region := G.isOpen_region.inter hU
    core_subset := subset_inter G.core_subset hGU
    agreesAlong := G.agreesAlong.of_eqOn (fun _ hx => ⟨hx.1.1, hx.2⟩) fun _ _ => rfl }

variable {G}

/-- Links on a ground stand on the ground with a smaller region. -/
theorem IsLink.restrict {C : ConeStructure (𝓡 3) Y} {T : MetricFrame (𝓡 3) (ConeManifold C) 3}
    {F : QuaternionBundle T} (h : G.IsLink F) (hU : IsOpen U) (hGU : G.core ⊆ U) :
    (G.restrict hU hGU).IsLink F where
  isPositiveOver := h.isPositiveOver
  isIdentification := .of_forall fun _ hx => ⟨G.part C, ⟨hx.1, hx.2.1⟩, .rfl, h.isIdentification⟩
  agreesAlong_part := h.agreesAlong_part.of_eqOn (fun _ hx => ⟨hx.1, hx.2.1⟩) fun _ _ => rfl
  agreesAlong := h.agreesAlong

/-- Surfaces on a ground stand on the ground with a smaller region. -/
theorem IsTotal.restrict {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)}
    {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}
    (h : G.IsTotal F) (hU : IsOpen U) (hGU : G.core ⊆ U) : (G.restrict hU hGU).IsTotal F where
  isPositiveOver := h.isPositiveOver
  isIdentification := .of_forall fun _ hx =>
    ⟨G.still D, ⟨hx.1, hx.2.1, hx.2.2.1⟩, .rfl, h.isIdentification⟩
  agreesAlong_still :=
    h.agreesAlong_still.of_eqOn (fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.1⟩) fun _ _ => rfl
  agreesAlong := h.agreesAlong

end FurtherProofs.Orbifold.Ground
