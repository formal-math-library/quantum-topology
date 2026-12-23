/-
The topology of a knot trace: compactness, simple connectedness and second homology.
-/
import Canon.Kirby.KnotTrace
import Canon.Lemmas.Lasagna.Decomposition.Handlebody
import Canon.Lemmas.Topology.ConvexPuncture

/-!
# The topology of a knot trace

The trace of a knot is a compact Hausdorff space, the ball with one handle attached.  It is simply
connected, being covered by the contractible complement of the cocore and the open handle, which
meet in a path connected set, and its second homology is infinite cyclic.

## Main results

* `Kirby.IsKnotTrace.compactSpace`, `Kirby.IsKnotTrace.t2Space`.
* `Kirby.IsKnotTrace.simplyConnectedSpace`.
* `Kirby.IsKnotTrace.nonempty_homologyTwo_linearEquiv`.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Kirby

/-- The trace of a tube of a knot is simply connected. -/
theorem Trace.simplyConnectedSpace_attachingMap
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K) :
    SimplyConnectedSpace (Trace (attachingMap T)) := by
  set t := attachingMap T with ht
  have hc : ∀ i, Continuous (t i) := continuous_attachingMap T
  have := Trace.t2Space t hc
  have := (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1).contractibleSpace
    ⟨0, mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace (range (Trace.ball t)) :=
    (Trace.isClosedEmbedding_ball t hc).isEmbedding.toHomeomorph.symm.contractibleSpace
  obtain ⟨U, V, hU, hV, hUV, ⟨eU⟩, ⟨eV⟩, ⟨eI⟩⟩ := AlgebraicTopology.exists_open_cover_of_handles
    (Trace.isClosedEmbedding_ball t hc).isClosed_range (Trace.handle t) (Trace.continuous_handle t)
    (fun i j p q h => Trace.handle_injective t (attachingMap_injective T) h)
    (fun x => (Trace.exists_ball_or_handle t x).imp id fun ⟨i, q, h⟩ => ⟨i, q, h⟩)
    (fun i p => ⟨fun ⟨x, hx⟩ => ((Trace.ball_eq_handle_iff t).1 hx).1, fun h =>
      ⟨_, (Trace.ball_eq_handle_iff t).2 ⟨h, rfl⟩⟩⟩)
  have : ContractibleSpace U := eU.symm.contractibleSpace
  have : ContractibleSpace V :=
    ((Homeomorph.uniqueProd (Fin 1) _).symm.trans eV).symm.contractibleSpace
  have : PathConnectedSpace Circle := inferInstance
  have : PathConnectedSpace (Ioo (0 : ℝ) 1) :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_Ioo (0 : ℝ) 1).isPathConnected ⟨1 / 2, by norm_num⟩)
  have : PathConnectedSpace ↥(U ∩ V) :=
    ((Homeomorph.uniqueProd (Fin 1) _).symm.trans eI).surjective.pathConnectedSpace
      ((Homeomorph.uniqueProd (Fin 1) _).symm.trans eI).continuous
  exact SimplyConnectedSpace.of_isOpen_union hU hV hUV
    (show SimplyConnectedSpace _ from inferInstance)
    (show SimplyConnectedSpace _ from inferInstance)
    (isPathConnected_iff_pathConnectedSpace.2 inferInstance)

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {n : ℤ}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) 1 X] {o : Manifold.Orientation (𝓡∂ 4) X}

/-- A knot trace is compact. -/
theorem IsKnotTrace.compactSpace (h : IsKnotTrace K n X o) : CompactSpace X := by
  obtain ⟨-, T, -, φ, -⟩ := h
  exact φ.compactSpace

/-- A knot trace is Hausdorff. -/
theorem IsKnotTrace.t2Space (h : IsKnotTrace K n X o) : T2Space X := by
  obtain ⟨-, T, -, φ, -⟩ := h
  have := Trace.t2Space (attachingMap T) (continuous_attachingMap T)
  exact φ.t2Space

/-- A knot trace is simply connected. -/
theorem IsKnotTrace.simplyConnectedSpace (h : IsKnotTrace K n X o) : SimplyConnectedSpace X := by
  obtain ⟨-, T, -, φ, -⟩ := h
  have := Trace.simplyConnectedSpace_attachingMap T
  exact φ.symm.toHomotopyEquiv.simplyConnectedSpace

/-- The second homology of a knot trace is infinite cyclic. -/
theorem IsKnotTrace.nonempty_homologyTwo_linearEquiv (h : IsKnotTrace K n X o) :
    Nonempty (((AlgebraicTopology.singularHomologyB ℤ 2).obj (TopCat.of X)) ≃ₗ[ℤ] ℤ) := by
  obtain ⟨e⟩ := nonempty_homologyTwo_twoHandlebody h
  exact ⟨e.trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ)⟩

end Kirby

end
