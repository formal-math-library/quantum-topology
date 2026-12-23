/-
The halves of connected unions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Counting
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.FreeUnion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckUnion

/-!
# Halves of connected spaces

If the union of two halves along a neck is connected, then the neck meets every component of both
halves.  So the halves are connected if the slices of the neck are.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.exists_neck_mem`
* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.preconnectedSpace`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {L : TwistedHalf f A c} {R : TwistedHalf f' A' c} {X : TwistedSpace}
  {i : OpenPartialHomeomorph L.toPiece X} {k : OpenPartialHomeomorph R.toPiece X} {T : ℝ}

/-- The halves in the other order. -/
theorem IsUnion.symm (h : L.IsUnion R X i k T) : R.IsUnion L X k i T where
  one_le := h.one_le
  exists_isLongNeck := h.exists_isLongNeck.imp' _ fun _ hσ => hσ.symm
  apply_neck t y ht ht' := by
    rw [h.apply_neck _ y (by linarith) (by linarith), sub_sub_cancel]
  complexField_left := h.complexField_right
  complexField_right := h.complexField_left

/-- **The neck meets every component** of a half of a connected space. -/
theorem IsUnion.exists_neck_mem [Nonempty N] (h : L.IsUnion R X i k T) (hX : X.IsConnected)
    (y : L.toPiece) : ∃ z, L.neck (1, z) ∈ connectedComponent y := by
  have hT := h.one_le
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 4)) L.toPiece
  by_contra! hy
  let C : Set L.toPiece := ⋃ g : Fin 2 → ℤˣ, (g • ·) ⁻¹' connectedComponent y
  have hC : IsClopen C := isClopen_iUnion_of_finite fun g =>
    isClopen_connectedComponent.preimage (L.toPiece.isTwist.contMDiff_smul g).continuous
  have hC0 (x) (hx : x ∈ C) : L.neckTime x ≤ 0 := by
    obtain ⟨g, hg⟩ := mem_iUnion.1 hx
    by_contra! h0
    obtain ⟨z, hz⟩ := L.isProductEnd.isNeckEnd.exists_eq x h0
    have h1 := L.neck_mem_connectedComponent h0 one_pos (mem_connectedComponent (x := g • z))
    rw [L.isProductEnd.smul g _ z h0, hz] at h1
    exact hy _ (connectedComponent_eq hg ▸ h1)
  have hCs : C ⊆ i.source := fun x hx => hσ.left.source_eq.superset
    (show L.neckTime x < 2 * T by linarith [hC0 x hx])
  have hCk : i '' C ⊆ k.targetᶜ := by
    rintro _ ⟨x, hx, rfl⟩ h1
    rw [hσ.right.target_eq] at h1
    have h1 : -σ (i x) < T := h1
    have h2 := hσ.left.apply_eq x (by linarith [hC0 x hx])
    linarith [hC0 x hx]
  have hCc : (i '' C)ᶜ = i '' (i.source ∩ Cᶜ) ∪ k.target := by
    refine Subset.antisymm (fun z hz => or_iff_not_imp_right.2 fun h1 => ?_) (union_subset ?_
      (subset_compl_comm.1 hCk))
    · rw [hσ.right.target_eq] at h1
      have h1 : ¬ -σ z < T := h1
      have h2 : z ∈ i.target := hσ.left.target_eq.superset (show σ z < T by linarith)
      exact ⟨i.symm z, ⟨i.map_target h2, fun h3 => hz ⟨_, h3, i.right_inv h2⟩⟩, i.right_inv h2⟩
    · rintro _ ⟨x, ⟨hx, hxC⟩, rfl⟩ ⟨x', hx', hxx⟩
      exact hxC (i.injOn (hCs hx') hx hxx ▸ hx')
  have h1 := hX.2 (i '' C) ⟨isOpen_compl_iff.1 (hCc ▸ (i.isOpen_image_of_subset_source
    (i.open_source.inter hC.compl.isOpen) inter_subset_left).union k.open_target),
      i.isOpen_image_of_subset_source hC.isOpen hCs⟩ (by
    rintro g _ ⟨x, hx, rfl⟩
    obtain ⟨g', hg'⟩ := mem_iUnion.1 hx
    refine ⟨g • x, mem_iUnion.2 ⟨g' * g⁻¹, ?_⟩, hσ.left.map_smul g x (by linarith [hC0 x hx])⟩
    rwa [mem_preimage, mul_smul, inv_smul_smul])
    ⟨i y, y, mem_iUnion.2 ⟨1, by rw [mem_preimage, one_smul]; exact mem_connectedComponent⟩, rfl⟩
  obtain ⟨z⟩ := ‹Nonempty N›
  refine hCk (h1.superset (mem_univ (k (R.neck (1, z))))) (k.map_source ?_)
  rw [hσ.right.source_eq]
  exact (R.isProductEnd.height (1, z) one_pos).trans_lt (by linarith)

/-- **The halves of a connected space are connected** if the slices of the neck are. -/
theorem IsUnion.preconnectedSpace [ConnectedSpace N] (h : L.IsUnion R X i k T)
    (hX : X.IsConnected) : PreconnectedSpace L.toPiece := by
  refine preconnectedSpace_iff_connectedComponent.2 fun y => eq_univ_of_forall fun x => ?_
  obtain ⟨z, hz⟩ := h.exists_neck_mem hX y
  obtain ⟨w, hw⟩ := h.exists_neck_mem hX x
  have h2 := L.neck_mem_connectedComponent one_pos one_pos (y := z) (y' := w)
    (PreconnectedSpace.connectedComponent_eq_univ z ▸ trivial)
  rw [← connectedComponent_eq hz] at h2
  rw [connectedComponent_eq h2, ← connectedComponent_eq hw]
  exact mem_connectedComponent

end FurtherProofs.PropertyP.TwistedHalf
