/-
A based three-sphere that has no vertex on the diagram of genus zero.
-/
import Canon.FloerAnalysis.Naturality.Vertex
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.HeegaardFloer.GenusZeroDiagram

/-!
# The chosen point of a vertex

* `FloerTheory.VertexBasepoint.basepoint_notMem_circles`: the chosen point of the manifold is the
  image of a point of the Heegaard surface of a vertex on none of its circles.
* `FloerTheory.VertexBasepoint.exists_forall_diagram_ne`: the three-sphere based at a point off
  the equator has no vertex whose diagram is that of genus zero with the equator as surface.
-/

open scoped Manifold

open HeegaardFloer FloerAnalysis Set

noncomputable section

namespace FloerTheory.VertexBasepoint

/-- The chosen point of the manifold of a vertex is on none of the circles of its diagram. -/
theorem basepoint_notMem_circles {X : BasedThreeManifold} {f : Flavour}
    {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} (n : FloerVertex X f s)
    (j : Fin (n.diagram.genus + 1 - 1)) :
    X.basepoint ∉ range (n.diagram.inclusion ∘ n.diagram.lower j) ∧
      X.basepoint ∉ range (n.diagram.inclusion ∘ n.diagram.upper j) := by
  have h := DiagramClasses.basepoint_notMem n.diagram.isDiagram
    (a := n.diagram.lower) (b := n.diagram.upper)
    (fun i u => ⟨rfl, rfl⟩) (w' := fun _ => n.diagram.basepoint) (fun _ => rfl) 0 j
  have hi := n.diagram.isDiagram.complexStructure.isEmbedding.injective
  rw [← n.inclusion_basepoint]
  exact ⟨fun ⟨t, ht⟩ => h.1 ⟨t, hi ht⟩, fun ⟨t, ht⟩ => h.2 ⟨t, hi ht⟩⟩

/-- The three-sphere based at a point off the equator has no vertex on the diagram of genus zero,
whose surface is the equator, for any flavour and structure. -/
theorem exists_forall_diagram_ne :
    ∃ (X : BasedThreeManifold) (D : AnalyticDiagram X.orientation),
      ∀ (f : Flavour) (s : Manifold.VectorFieldClass (𝓡 3) X.carrier) (n : FloerVertex X f s),
        n.diagram ≠ D := by
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Subtype.connectedSpace
      (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  refine ⟨{ carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
            orientation := Manifold.sphereOrientation 3
            basepoint := ⟨EuclideanSpace.single 1 1, by simp⟩ },
    SphereDiagram.analyticDiagram, fun f s n hn => ?_⟩
  have hb := n.inclusion_basepoint
  rw [hn] at hb
  have hm := SphereDiagram.analyticDiagram.isDiagram.complexStructure.range_eq ▸
    mem_range_self (f := SphereDiagram.analyticDiagram.inclusion)
      SphereDiagram.analyticDiagram.basepoint
  have h2 := (Manifold3.UnknotDiagram.mem_upper_iff _).1 hm.2
  rw [hb] at h2
  simp at h2
  norm_num at h2

end FloerTheory.VertexBasepoint
