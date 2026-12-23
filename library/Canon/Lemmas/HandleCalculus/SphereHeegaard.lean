/-
The Heegaard diagram of genus zero of the 3-sphere, carried by the 2-sphere.
-/
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Manifold3.HeegaardCode

/-!
# The diagram of genus zero of the 3-sphere

The 2-sphere is the Heegaard surface of the two hemispheres of the 3-sphere.

## Main results

* `HandleCalculus.exists_heegaard_sphere`: the empty Heegaard diagram on the 2-sphere.
-/

open Set Metric

noncomputable section

namespace HandleCalculus

/-- The 2-sphere with no curves is a Heegaard diagram of the 3-sphere. -/
theorem exists_heegaard_sphere
    (α β : Fin 0 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (j : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      Topology.IsEmbedding j ∧ range j = H₁ ∩ H₂ ∧
        Manifold3.IsHeegaardDiagram 0 H₁ H₂ (fun i => j ∘ α i) fun i => j ∘ β i := by
  have h := Manifold3.isHeegaardSplitting_hemispheres (E := EuclideanSpace ℝ (Fin 4)) (by simp)
    (EuclideanSpace.single 0 1) (by simp)
  obtain ⟨e⟩ := h.nonempty_homeomorph_inter_sphere
  exact ⟨Subtype.val ∘ e.symm, _, _, Topology.IsEmbedding.subtypeVal.comp e.symm.isEmbedding,
    by rw [range_comp, e.symm.range_coe, image_univ, Subtype.range_coe],
    h.isHeegaardDiagram_zero _ _⟩

end HandleCalculus
