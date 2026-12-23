/-
Surfaces and points in a part of a four-manifold with a line.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Lined

/-!
# Surfaces and points in four-manifolds with a line

The values of a bordism which is a part of a four-manifold with a line obey the laws of surfaces
and points.  Here these are given in the four-manifold itself: a surface by a function to the circle
on the part, a path of points by a connected set in it.

## Main results

* `FurtherProofs.InstantonKnot.Bordism.IsLined.value_mu`: surfaces may be moved.
* `FurtherProofs.InstantonKnot.Bordism.IsLined.value_muPoint`: points may be moved.
-/

open scoped Manifold ContDiff
open Set Manifold Function InstantonFloer.Admissible

namespace FurtherProofs.InstantonKnot.Bordism.IsLined

variable {M : Type} [TopologicalSpace M] [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {P : M → Matrix (Fin 2) (Fin 2) ℂ} {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}
  {U : Set M} {X : Bordism N N'} {e : ∀ i, ℝ × (N i).Space → M} {e' : ∀ k, ℝ × (N' k).Space → M}
  {a S}

/-- **Surfaces** may be moved through a part of a manifold with a line. -/
theorem value_mu (F : Values) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (h : X.IsLined T P U e e' a S) {θ : M → ℂ}
    (hθ : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ θ U) (h1 : ∀ x ∈ U, ‖θ x‖ = 1)
    {f : ∀ i, (N i).Space → ℂ} {g : ∀ k, (N' k).Space → ℂ}
    (hf : ∀ i p, p.1 < -1 → θ (e i p) = f i p.2) (hg : ∀ k p, 1 < p.1 → θ (e' k p) = g k p.2)
    (x ξ) : ∑ i, F.value X (update x i ((N i).orientation.muOfMap (f i) (x i))) ξ =
      ∑ k, F.value X x (update ξ k (ξ k ∘ₗ (N' k).orientation.muOfMap (g k))) := by
  have ha (y : X.Space) : a y ∈ U := h.target_eq ▸ a.map_source (h.source_eq ▸ mem_univ y)
  have hs := h.isPositive.contMDiffOn
  rw [h.source_eq, contMDiffOn_univ] at hs
  refine F.value_mu (θ := fun y => θ (a y)) ⟨hθ.comp_contMDiff hs ha, fun y => h1 _ (ha y),
    fun i p hp => ?_, fun k p hp => ?_⟩ x ξ
  · rw [h.incoming i p hp, hf i p hp]
  · rw [h.outgoing k p hp, hg k p hp]

/-- **Points** may be moved along connected sets. -/
theorem value_muPoint (F : Values) [Finite ι] [Finite κ] [DecidableEq ι] [DecidableEq κ]
    (h : X.IsLined T P U e e' a S) (x ξ) {C : Set M} (hC : IsPreconnected C) (hCU : C ⊆ U) :
    let v : ι ⊕ κ → ℂ := Sum.elim
      (fun i => F.value X (update x i ((N i).orientation.muPoint (x i))) ξ)
      fun k => F.value X x (update ξ k (ξ k ∘ₗ (N' k).orientation.muPoint))
    let E : ι ⊕ κ → Set M :=
      Sum.elim (fun i => e i '' {p | p.1 < -1}) fun k => e' k '' {p | 1 < p.1}
    ∀ j j', (C ∩ E j).Nonempty → (C ∩ E j').Nonempty → v j = v j' := by
  intro v E j j' ⟨y, hy, hj⟩ ⟨y', hy', hj'⟩
  have hE (k : ι ⊕ κ) {z : M} (hz : z ∈ E k) : a.symm z ∈ X.target k := by
    rcases k with i | k
    · obtain ⟨p, hp, rfl⟩ := hz
      rw [← h.incoming i p hp, a.left_inv (h.source_eq ▸ mem_univ _)]
      refine (X.incoming i).map_source ?_
      rw [X.source_incoming]
      exact (mem_ofPred.1 hp).trans (by norm_num)
    · obtain ⟨p, hp, rfl⟩ := hz
      rw [← h.outgoing k p hp, a.left_inv (h.source_eq ▸ mem_univ _)]
      refine (X.outgoing k).map_source ?_
      rw [X.source_outgoing]
      exact one_pos.trans (mem_ofPred.1 hp)
  exact F.value_muPoint x ξ j j' _ (hE j hj) _ (hE j' hj') <|
    (hC.image _ <| a.continuousOn_symm.mono <| hCU.trans h.target_eq.ge).subset_connectedComponent
      (mem_image_of_mem _ hy) (mem_image_of_mem _ hy')

end FurtherProofs.InstantonKnot.Bordism.IsLined
