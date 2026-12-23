/-
The edge charts of a surface in a 3-manifold are boundary slice charts.
-/
import Canon.Lemmas.Manifold.EdgeFunction
import Canon.Published2.Submanifold.BoundarySliceChart

/-!
# Edge charts are boundary slice charts

Along its boundary curve `C` a surface `F` in a 3-manifold is a half-plane in suitable charts.  The
proofs say so by `Manifold.IsEdgeChart`, with the images of the two subsets in the range of the
chart: the half-plane `y₀ = 0`, `y₁ ≥ 0` and the line `y₀ = y₁ = 0`.  Officially such a chart is a
boundary slice chart for a submanifold with boundary, which names the coordinates that vanish and
the coordinate that is not negative.

## Main results

* `Published2.Links.Submanifold.isEdgeChart_iff`: the edge charts are the boundary slice charts for
  the pair in which the coordinate `0` vanishes and the coordinate `1` is not negative.
-/

namespace Published2.Links.Submanifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- **Edge charts are boundary slice charts.**  For any two subsets `F` and `C` of a 3-manifold a
chart is an edge chart of the proofs exactly if it is a boundary slice chart for `F` with the
boundary `C`, where the coordinate `0` vanishes on `F` and the coordinate `1` is not negative. -/
theorem isEdgeChart_iff {F C : Set M} {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} :
    Manifold.IsEdgeChart F C φ ↔
      Published2.Submanifold.IsBoundarySliceChartOfPair φ F C 1 {0} := by
  constructor
  · intro h
    have hF (x : M) (hx : x ∈ φ.source) :
        x ∈ F ↔ 0 ≤ φ x 1 ∧ ∀ i ∈ ({0} : Set (Fin 3)), φ x i = 0 :=
      ⟨fun hF => ⟨(h.apply_of_mem hx hF).2, by simpa using (h.apply_of_mem hx hF).1⟩,
        fun hy => h.mem_of_apply hx (hy.2 0 rfl) hy.1⟩
    exact ⟨⟨h.1, by simp, hF⟩, fun x hx =>
      ⟨fun hC => ⟨h.mem_of_mem_edge hx hC, (h.apply_of_mem_edge hx hC).2⟩,
        fun hy => h.mem_edge_of_apply hx (h.apply_of_mem hx hy.1).1 hy.2⟩⟩
  · intro h
    have himage {S : Set M} {T : Set (EuclideanSpace ℝ (Fin 3))}
        (hS : ∀ x ∈ φ.source, x ∈ S ↔ φ x ∈ T) : φ '' (φ.source ∩ S) = φ.target ∩ T := by
      rw [φ.image_source_inter_eq']
      ext y
      refine and_congr_right fun hy => ?_
      rw [Set.mem_preimage, hS _ (φ.map_target hy), φ.right_inv hy]
    refine ⟨h.mem_maximalAtlas, himage fun x hx => ?_, himage fun x hx => ?_⟩
    · simp [h.mem_iff x hx, and_comm]
    · rw [h.mem_boundary_iff x hx, h.mem_iff x hx]
      simp only [Set.mem_singleton_iff, forall_eq, Set.mem_ofPred_eq]
      exact ⟨fun hy => ⟨hy.1.2, hy.2⟩, fun hy => ⟨⟨hy.2.ge, hy.1⟩, hy.2⟩⟩

end Published2.Links.Submanifold
