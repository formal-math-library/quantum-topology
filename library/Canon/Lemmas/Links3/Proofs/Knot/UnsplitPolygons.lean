/-
Unsplit polygons are the polygons whose union is not a split link.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Unsplit
import Canon.Published3.Knot.SplitLink
import Mathlib.Analysis.Convex.PathConnected

/-!
# Unsplit polygons and split links

## Main results

* `Published3.Links.isUnsplit_iff`: closed polygons in space are unsplit
  (`LowDimensionalTopology.Tower.IsUnsplit`) exactly when their union is not a split link
  (`Published3.IsSplitLink`).
-/

open Set Reidemeister

namespace Published3.Links

/-- Two points of an open set are in one connected component of it exactly when a path in the set
joins them. -/
theorem mem_connectedComponentIn_iff_joinedIn {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {F : Set X} (hF : IsOpen F) {x y : X} (hx : x ∈ F) :
    y ∈ connectedComponentIn F x ↔ JoinedIn F x y := by
  constructor
  · intro h
    have hc : IsPathConnected (connectedComponentIn F x) :=
      hF.connectedComponentIn.isConnected_iff_isPathConnected.1
        (isConnected_connectedComponentIn_iff.2 hx)
    exact (hc.joinedIn x (mem_connectedComponentIn hx) y h).mono (connectedComponentIn_subset F x)
  · intro h
    exact (isPathConnected_pathComponentIn hx).isConnected.isPreconnected
      |>.subset_connectedComponentIn (mem_pathComponentIn_self hx) pathComponentIn_subset h

/-- **Closed polygons are unsplit exactly when their union is not a split link.** -/
theorem isUnsplit_iff {k m : ℕ} (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) :
    LowDimensionalTopology.Tower.IsUnsplit v ↔ ¬ IsSplitLink (⋃ i, range (polyCurve v i)) := by
  have hS : ∀ {c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → EuclideanSpace ℝ (Fin 3)},
      Topology.IsOpenEmbedding c → IsOpen (range fun y => c (y, 0))ᶜ := fun hc =>
    (isCompact_range (hc.continuous.comp (by fun_prop))).isClosed.isOpen_compl
  constructor
  · rintro h ⟨c, hc, hd, x, hx, y, hy, hxy⟩
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hy
    have hi : ∀ i, range (polyCurve v i) ⊆ (range fun y => c (y, 0))ᶜ := fun i =>
      (subset_iUnion (fun i => range (polyCurve v i)) i).trans hd.subset_compl_right
    have hj : ∀ i s t, JoinedIn (range fun y => c (y, 0))ᶜ (polyCurve v i s) (polyCurve v i t) :=
      fun i s t => ((isPathConnected_range (continuous_polyCurve v i)).joinedIn _ ⟨s, rfl⟩ _
        ⟨t, rfl⟩).mono (hi i)
    exact hxy (((hj i s 0).trans ((mem_connectedComponentIn_iff_joinedIn (hS hc) (hi i ⟨0, rfl⟩)).1
      (h c hc (fun i x hx t ht => hi i ⟨t, ht⟩ hx) i j))).trans (hj j 0 t))
  · intro h c hc hd i j
    have hi : ∀ i, range (polyCurve v i) ⊆ (range fun y => c (y, 0))ᶜ := by
      rintro i _ ⟨t, rfl⟩ hx
      exact hd i _ hx t rfl
    refine (mem_connectedComponentIn_iff_joinedIn (hS hc) (hi i ⟨0, rfl⟩)).2 ?_
    by_contra hij
    exact h ⟨c, hc, disjoint_left.2 fun x hx => (iUnion_subset hi) hx, _, mem_iUnion.2 ⟨i, 0, rfl⟩,
      _, mem_iUnion.2 ⟨j, 0, rfl⟩, hij⟩

end Published3.Links
