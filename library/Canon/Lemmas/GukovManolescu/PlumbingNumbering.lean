/-
The plumbed manifold does not depend on the numbering of the vertices.
-/
import Canon.Lemmas.FloerTheory.SurgeryChain.KnotStep
import Canon.Lemmas.GukovManolescu.PlumbedManifold

/-!
# The numbering of the vertices of a plumbing graph

The vertices of a plumbing graph are numbered.  Two weighted trees that differ by the numbering have
the same plumbed manifold.

## Main results

* `Plumbing.Graph.IsPlumbingPresentation.exists_of_iso`: a presentation for one numbering is, with
  the components renumbered, a presentation for the other.
* `Plumbing.Graph.IsPlumbingPresentation.exists_diffeomorph_of_iso`: the manifolds are
  diffeomorphic.
-/

open Metric Knot Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace Plumbing

variable {s : ℕ} {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s}

/-- A chained link stays one when its components and the vertices of the tree are renumbered. -/
theorem IsChainedLink.of_iso {G G' : SimpleGraph (Fin s)} (h : IsChainedLink G' L) (σ : G ≃g G') :
    IsChainedLink G (L.reindex σ.toEquiv) := by
  obtain ⟨hG, K, τ, hK, hch⟩ := h
  have e : ∀ i, (K.reindex σ.toEquiv).component ((τ.trans σ.toEquiv.symm) i) = K.component (τ i) :=
    fun i => congrArg K.component (σ.toEquiv.apply_symm_apply (τ i))
  refine ⟨σ.isTree_iff.2 hG, K.reindex σ.toEquiv, τ.trans σ.toEquiv.symm, hK.reindex _,
    fun i => ⟨fun hi => e i ▸ (hch i).1 hi, fun hi => ?_⟩⟩
  obtain ⟨T, j, hj, hT⟩ := (hch i).2 hi
  have key : ∀ K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) i.val,
      K' = K.sublink ((Fin.castLEEmb i.isLt.le).trans τ.toEmbedding) →
      ∃ (T : Tube K') (j : Fin i.val), G.Adj ((τ.trans σ.toEquiv.symm) (Fin.castLE i.isLt.le j))
        ((τ.trans σ.toEquiv.symm) i) ∧ ((K.reindex σ.toEquiv).component
          ((τ.trans σ.toEquiv.symm) i)).carrier = (T.meridian j).carrier := by
    rintro _ rfl
    exact ⟨T, j, σ.symm.map_adj_iff.2 hj, e i ▸ hT⟩
  have hf : ((Fin.castLEEmb i.isLt.le).trans (τ.trans σ.toEquiv.symm).toEmbedding).trans
      σ.toEquiv.toEmbedding = (Fin.castLEEmb i.isLt.le).trans τ.toEmbedding :=
    Function.Embedding.ext fun _ => σ.toEquiv.apply_symm_apply _
  exact key _ (congrArg K.sublink hf)

namespace Graph.IsPlumbingPresentation

variable {Γ Γ' : Graph s} {T : Tube L} {T' : Tube L'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) ∞ M'] {o' : Manifold.Orientation (𝓡 3) M'}
  {φ' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M'}

/-- **Renumbering the vertices renumbers the components**: the link of a presentation for one
numbering of a weighted tree, renumbered, presents the same manifold for the other numbering. -/
theorem exists_of_iso (h : Γ'.IsPlumbingPresentation T o φ) (σ : Γ.graph ≃g Γ'.graph)
    (hσ : ∀ v, Γ'.weight (σ v) = Γ.weight v) :
    ∃ ψ, Γ.IsPlumbingPresentation (T.sublink σ.toEquiv.toEmbedding) o ψ := by
  obtain ⟨ψ, hψ⟩ := (isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1
    (FloerTheory.SurgeryChain.isOrientedDehnSurgery_sublink_perm
      ((isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).2 ⟨φ, h.2.2⟩) σ.toEquiv)
  refine ⟨ψ, ⟨h.1.1.of_iso σ, fun i => (h.1.2 (σ i)).trans (hσ i)⟩, ?_, hψ⟩
  classical
  ext i j
  have e := congrFun (congrFun h.2.1 (σ i)) (σ j)
  by_cases hij : i = j
  · subst hij
    simp [Link.linkingMatrix, linkingMatrix]
  · have hij' : σ i ≠ σ j := σ.injective.ne hij
    rw [Link.linkingMatrix_apply_of_ne _ _ hij'] at e
    rw [Link.linkingMatrix_apply_of_ne _ _ hij, Link.sphereLinkingNumber_sublink]
    refine e.trans ?_
    simp only [linkingMatrix, Matrix.of_apply, if_neg hij, if_neg hij']
    exact if_congr σ.map_adj_iff rfl rfl

/-- **The plumbed manifold does not depend on the numbering of the vertices**: the plumbed manifolds
of two weighted trees that differ by the numbering are related by a diffeomorphism that preserves
the orientations. -/
theorem exists_diffeomorph_of_iso (h : Γ.IsPlumbingPresentation T o φ)
    (h' : Γ'.IsPlumbingPresentation T' o' φ') (σ : Γ.graph ≃g Γ'.graph)
    (hσ : ∀ v, Γ'.weight (σ v) = Γ.weight v) :
    ∃ ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M', o.Preserves o' ψ :=
  h.exists_diffeomorph (h'.exists_of_iso σ hσ).choose_spec

end Graph.IsPlumbingPresentation

end Plumbing

end
