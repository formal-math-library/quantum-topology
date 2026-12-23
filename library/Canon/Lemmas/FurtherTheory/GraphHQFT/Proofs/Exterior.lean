/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Exterior.BodyChart
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Exterior.Regular

/-!
# Smooth models of exteriors of ribbon graphs

The exterior of a ribbon graph is the image of a cobordism without outgoing end.  A region with this
carrier is regular if its triangles are a closed pattern on the boundary of the exterior, and its
graph lies in the body and misses the vertices.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.exists_smoothModel`
* `FurtherTheory.GraphHQFT.RibbonGraph.isRegular`
-/

open Set Function AlgebraicTopology HQFT FieldTheoryResults.DeltaSurface
open FurtherTheorems.GraphHQFT (Region exists_smoothModel_compl_interior)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

/-- **The exterior of a ribbon graph has a smooth model.**  Its boundary consists of the frontier of
the body and the rest of the boundary of the manifold. -/
theorem exists_smoothModel {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) :
    ∃ (V : HQFT.Cobordism.{0} 2) (place : C(V.W, W.W)), IsEmpty V.base₁.M ∧ Injective place ∧
      range place = Γ.exterior ∧
      place '' (𝓡∂ (2 + 1)).boundary V.W =
        Γ.exterior ∩ (Γ.body ∪ (𝓡∂ (2 + 1)).boundary W.W) ∧
      ∀ w, (𝓡∂ (2 + 1)).IsInteriorPoint w → ∀ z : singularChain V.W 3,
        Manifold.IsLocalCycleAt V.orientation.toOrientation z w ↔
          Manifold.IsLocalCycleAt W.orientation.toOrientation (singularChainPush 3 place z)
            (place w) :=
  exists_smoothModel_compl_interior Γ.isCompact_body.isClosed Γ.mem_boundary_of_mem_body

universe v

/-- **Exteriors of ribbon graphs are regular regions.** -/
theorem isRegular {X : Type v} [TopologicalSpace X] {x : X} {P : Region X x}
    (Γ : RibbonGraph P.around) (hc : P.carrier = Γ.exterior)
    (hr : P.rim = Γ.exterior ∩ (Γ.body ∪ (𝓡∂ (2 + 1)).boundary P.around.W))
    (hp : ∃ (n : ℕ) (e : Fin n ≃ P.Index) (positive : Fin n → Bool)
      (mate : Fin n × Fin 3 → Fin n × Fin 3),
      IsClosedPattern (fun i => P.rimFace (e i)) positive mate)
    (hg : P.graph ⊆ Γ.body) (hv : ∀ i l, P.face i (stdSimplex.vertex l) ∉ P.graph) :
    P.IsRegular :=
  Region.isRegular_of_compl_interior Γ.isCompact_body.isClosed Γ.mem_boundary_of_mem_body hc hr hp
    hg hv

end FurtherTheory.GraphHQFT.RibbonGraph

end
