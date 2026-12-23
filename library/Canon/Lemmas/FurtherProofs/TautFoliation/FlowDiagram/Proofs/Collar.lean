/-
A surface between the two graphs of a flow with several sources and sinks.
-/
import Canon.Bridge.Proofs.Heegaard.Tunnel.TunnelCut
import Canon.Bridge.Proofs.Manifold.SmoothOrientation

/-!
# The surface between the graphs of a flow

Off its lower and its upper graph a flow with linear zeros whose saddle branches end at sources and
sinks is a product of a closed surface with the line, however many sources and sinks there are.  A
flow collar is such a product; the surface carries the feet of the orbits that come from, or go to,
a given zero.

## Main definitions

* `FurtherProofs.TautFoliation.IsFlowCollar`: a product structure between the graphs.
* `FurtherProofs.TautFoliation.comingFrom`, `goingTo`: the feet of the orbits of a zero.
* `FurtherProofs.TautFoliation.coords`: the foot and the time of a point between the graphs.
* `FurtherProofs.TautFoliation.partBelow`, `partAbove`: the two sides of the surface.

## Main results

* `FurtherProofs.TautFoliation.exists_isFlowCollar`.
-/

noncomputable section

open Set Filter Function Topology
open Canon (LinearZeroFlow ClosedOrientedManifold FlowClock)
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} {C : X × ℝ → M.carrier}

/-- The points of the surface whose orbits come from `p`. -/
def comingFrom (C : X × ℝ → M.carrier) (p : M.carrier) : Set X :=
  {z | Tendsto (fun t => C (z, t)) atBot (𝓝 p)}

/-- The points of the surface whose orbits go to `p`. -/
def goingTo (C : X × ℝ → M.carrier) (p : M.carrier) : Set X :=
  {z | Tendsto (fun t => C (z, t)) atTop (𝓝 p)}

/-- The point of the surface and the time of a point between the graphs. -/
def coords [Nonempty X] (C : X × ℝ → M.carrier) (x : M.carrier) : X × ℝ := invFun C x

/-- The part below the surface: the lower graph and the non-positive times. -/
def partBelow (H : LinearZeroFlow M) (C : X × ℝ → M.carrier) : Set M.carrier :=
  H.lowGraph ∪ C '' (univ ×ˢ Iic 0)

/-- The part above the surface: the upper graph and the non-negative times. -/
def partAbove (H : LinearZeroFlow M) (C : X × ℝ → M.carrier) : Set M.carrier :=
  H.highGraph ∪ C '' (univ ×ˢ Ici 0)

variable [TopologicalSpace X] [ChartedSpace E X]

variable (E) in
/-- The product of a surface with the line, laid smoothly onto the complement of the two graphs of
a flow so that the flow translates the line. -/
structure IsFlowCollar (H : LinearZeroFlow M) (C : X × ℝ → M.carrier) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓘(ℝ, E).prod 𝓘(ℝ)) (𝓡 3) ∞ C
  injective : Injective C
  range_eq : range C = (H.lowGraph ∪ H.highGraph)ᶜ
  flow_collar : ∀ p s t, H.flow t (C (p, s)) = C (p, t + s)

/-- **Between the graphs of a flow on a connected manifold there is a closed connected surface.** -/
theorem exists_isFlowCollar [ConnectedSpace M.carrier] (hH : H.HasBranchesToExtrema) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X)
      (_ : IsManifold (𝓡 2) ∞ X) (_ : T2Space X) (_ : CompactSpace X) (_ : ConnectedSpace X)
      (C : X × ℝ → M.carrier), IsFlowCollar (EuclideanSpace ℝ (Fin 2)) H C := by
  obtain ⟨c, hc⟩ := LinearZeroFlow.exists_flowClock hH
  have hl := LinearZeroFlow.isCompact_lowGraph hH
  obtain ⟨U, V, hU, hV, hlU, hhV, hd⟩ := SeparatedNhds.of_isCompact_isCompact hl
    (LinearZeroFlow.isCompact_highGraph hH) (LinearZeroFlow.disjoint_lowGraph_highGraph hH)
  have hUV : Disjoint (closure U) H.highGraph := (hd.closure_left hV).mono_right hhV
  have hcompact : CompactSpace c.Section :=
    FlowClock.compactSpace_section (K := frontier U) isClosed_frontier.isCompact
      (fun x hx => hc ▸ not_or.2 ⟨fun h => (hU.frontier_eq ▸ hx).2 (hlU h),
        disjoint_left.1 hUV (frontier_subset_closure hx)⟩)
      fun x hx => LinearZeroFlow.exists_flow_mem_frontier hH hU hlU hUV (hc ▸ hx)
  have hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c.flowOut :=
    FlowClock.isLocalDiffeomorph_flowOut
  have hr : range c.flowOut = (H.lowGraph ∪ H.highGraph)ᶜ := FlowClock.range_flowOut.trans hc
  have hconn : ConnectedSpace c.Section := by
    have hD := LinearZeroFlow.isConnected_compl_lowGraph_union_highGraph hH
    rw [← hr, ← image_univ] at hD
    have hind : IsInducing c.flowOut := (IsOpenEmbedding.of_continuous_injective_isOpenMap
      hC.contMDiff.continuous FlowClock.injective_flowOut
      hC.isLocalHomeomorph.isOpenMap).isInducing
    have hu : IsConnected (univ : Set (c.Section × ℝ)) :=
      ⟨hD.nonempty.of_image, hind.isPreconnected_image.1 hD.isPreconnected⟩
    exact connectedSpace_iff_univ.2 (by simpa using hu.image Prod.fst continuousOn_fst)
  exact ⟨c.Section, inferInstance, inferInstance, inferInstance, inferInstance, hcompact, hconn,
    c.flowOut, hC, FlowClock.injective_flowOut, hr, fun p s t => FlowClock.flow_flowOut p s t⟩

namespace IsFlowCollar

variable (hC : IsFlowCollar E H C)
include hC

/-- The collar is continuous. -/
theorem continuous : Continuous C := hC.isLocalDiffeomorph.contMDiff.continuous

/-- The collar covers the points off both graphs. -/
theorem mem_range_iff {x : M.carrier} : x ∈ range C ↔ x ∉ H.lowGraph ∧ x ∉ H.highGraph := by
  rw [hC.range_eq, mem_compl_iff, mem_union, not_or]

/-- The line over a point is its orbit. -/
theorem flow_eq (p : X) (t : ℝ) : H.flow t (C (p, 0)) = C (p, t) := by
  rw [hC.flow_collar, add_zero]

/-- The orbit of a point comes from a zero exactly when its foot does. -/
theorem tendsto_atBot_iff {z : X} {s : ℝ} {p : M.carrier} :
    Tendsto (fun t => H.flow t (C (z, s))) atBot (𝓝 p) ↔ z ∈ comingFrom C p := by
  rw [← hC.flow_eq z s, H.tendsto_atBot_flow_iff]
  simp only [hC.flow_eq]
  rfl

/-- The orbit of a point goes to a zero exactly when its foot does. -/
theorem tendsto_atTop_iff {z : X} {s : ℝ} {p : M.carrier} :
    Tendsto (fun t => H.flow t (C (z, s))) atTop (𝓝 p) ↔ z ∈ goingTo C p := by
  rw [← hC.flow_eq z s, H.tendsto_atTop_flow_iff]
  simp only [hC.flow_eq]
  rfl

/-- The differential of the collar takes the direction of the line to the field. -/
theorem mfderiv_vertical (z : X) (t c : ℝ) :
    mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ)) (𝓡 3) C (z, t) ((0 : E), c) = c • H.field (C (z, t)) := by
  have h1 := H.isFlow.isIntegralCurve (C (z, 0)) t
  rw [show (fun t => H.flow t (C (z, 0))) = fun t => C (z, t) from funext (hC.flow_eq z)] at h1
  have h2 : HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ)) (fun s : ℝ => (z, s)) t
      ((0 : ℝ →L[ℝ] E).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivAt_const z t).prodMk (hasMFDerivAt_id t)
  have h3 := ((hC.isLocalDiffeomorph (z, t)).mdifferentiableAt (by simp)).hasMFDerivAt.comp t h2
  exact congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L c) (hasMFDerivAt_unique h3 h1)

section Coords

variable [Nonempty X]

/-- The coordinates undo the collar. -/
theorem coords_collar (z : X × ℝ) : coords C (C z) = z := leftInverse_invFun hC.injective z

omit hC [TopologicalSpace X] [ChartedSpace E X] in
/-- The collar undoes the coordinates between the graphs. -/
theorem collar_coords {x : M.carrier} (hx : x ∈ range C) : C (coords C x) = x := invFun_eq hx

/-- The coordinates are smooth between the graphs. -/
theorem contMDiffAt_coords {x : M.carrier} (hx : x ∈ range C) :
    ContMDiffAt (𝓡 3) (𝓘(ℝ, E).prod 𝓘(ℝ)) ∞ (coords C) x :=
  (hC.isLocalDiffeomorph.toPartialDiffeomorphOfInjective
    hC.injective).contMDiffOn_invFun.contMDiffAt (hC.isLocalDiffeomorph.isOpen_range.mem_nhds hx)

/-- The flow moves a point along its line. -/
theorem coords_flow {x : M.carrier} (hx : x ∈ range C) (t : ℝ) :
    coords C (H.flow t x) = ((coords C x).1, t + (coords C x).2) := by
  obtain ⟨z, rfl⟩ := hx
  rw [hC.coords_collar, ← hC.coords_collar (z.1, t + z.2), ← hC.flow_collar]

end Coords

end IsFlowCollar

end FurtherProofs.TautFoliation

end
