/-
The point of the torus of a generator of a stabilised triple.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.EdgeTuples
import Canon.Lemmas.FurtherProofs.NeckTriangles.ModelStructure

/-!
# The corners of the model

A tuple of the model that is glued from a tuple of the triple and the image of a point of the torus
lies in the tori of two families only when this point lies on their circles.  Nothing is asked of
the point beforehand: the map from the torus to the model does not take a value off the coordinate
disc twice.

## Main results

* `FurtherProofs.NeckTriangles.eq_of_newMap_eq`: a point is determined by its image.
* `FurtherProofs.NeckTriangles.mem_range_of_gluePoint_mem_torus`: the points of the corners.
-/

open Set Metric SymmetricProductSpace HeegaardFloer BoundaryCoordinates

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

/-- A point of the torus outside the coordinate disc is determined by its image in the model. -/
theorem eq_of_newMap_eq {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    {c : BoundaryCoordinates X 1} {e e₀ : AngleTorus} (h₀ : e₀ ∉ (torusCoordinates.coord 0).source)
    (h : newMap c e = newMap c e₀) : e = e₀ := by
  have hd : e₀ ∈ torusCoordinates.discCompl 0 := by
    rintro ⟨w, hw, rfl⟩
    exact h₀ ((torusCoordinates.coord 0).map_target
      (torusCoordinates.closedBall_subset 0 (ball_subset_closedBall hw)))
  have h' : (ConformalSewing.toLeftInv e : ConformalSewing torusCoordinates 0 c 0) =
      ConformalSewing.inl ⟨e₀, hd⟩ := by
    rw [← ConformalSewing.toLeftInv_of_mem hd]
    exact ConformalSewing.swap.symm.injective h
  have hr : ∀ y, (ConformalSewing.inr y : ConformalSewing torusCoordinates 0 c 0) ≠
      ConformalSewing.inl ⟨e₀, hd⟩ := fun y hy => by
    obtain ⟨w, hw, he, -⟩ := ConformalSewing.inl_eq_inr_iff.1 hy.symm
    exact h₀ ((show e₀ = _ from he) ▸ (torusCoordinates.coord 0).map_target
      (torusCoordinates.closedBall_subset 0 (mem_closedBall_zero_iff.2 hw.le)))
  rw [ConformalSewing.toLeftInv] at h'
  split_ifs at h' with h1 h2
  · exact congrArg Subtype.val (ConformalSewing.inl_injective h')
  · exact absurd h' (hr _)
  · exact absurd h' (hr _)

variable {n : ℕ} {D : MultiDiagram n} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)}
  {δ : Fin n → Circle → AngleTorus} (hδ : IsTorusSystem δ)

/-- **The corners**: the point of the torus of a tuple of a torus of the model is on its circle. -/
theorem mem_range_of_gluePoint_mem_torus {i j : Fin n} {x : SymmetricProductSpace D.Surface D.d}
    (hx : x ∈ torus (range ∘ D.curve j)) {e : AngleTorus}
    (h : gluePoint (oldMap c) (x, newMap c e) ∈
      torus (range ∘ (modelMultiDiagram D c hc hdis hδ).curve i)) : e ∈ range (δ i) := by
  obtain ⟨p, hp, hpx⟩ := h
  have hr := range_comp_modelMultiDiagram hc hdis hδ i
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ :=
    ((congrFun hr (Fin.last D.d)).trans (Fin.snoc_last _ _)).subset (hp (Fin.last D.d))
  have hmem : newMap c (δ i s) ∈ points (gluePoint (oldMap c) (x, newMap c e)) :=
    hpx ▸ mem_points_mk.2 ⟨_, hs.symm⟩
  rw [points_gluePoint, Multiset.mem_cons, Multiset.mem_map] at hmem
  rcases hmem with h | ⟨a, ha, hax⟩
  · exact ⟨s, (eq_of_newMap_eq (hδ.notMem i s) h.symm).symm⟩
  · obtain ⟨q, hq, rfl⟩ := hx
    obtain ⟨k, rfl⟩ := mem_points_mk.1 ha
    obtain ⟨r, hr⟩ := hq k
    refine absurd ⟨_, mem_range_self s, hax.symm⟩ (oldMap_notMem_newMap_image c ?_
      (disjoint_right.2 (forall_mem_range.2 (hδ.notMem i))) hc)
    rw [oldMap_source]
    exact notMem_small_disc c (hr ▸ (curve_notMem_coord_source hdis).1 j k r)

end FurtherProofs.NeckTriangles

end
