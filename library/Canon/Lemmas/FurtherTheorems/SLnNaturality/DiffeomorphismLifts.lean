/-
Lifts of a web to the faces of a triangulation along a diffeomorphism.
-/
import Canon.Lemmas.FurtherTheory.CornerGeneration.DisjointTriangles
import Canon.Lemmas.QuantumTrace.SLn.FaceProduct
import Canon.Lemmas.QuantumTrace.SLn.InteriorEdges

/-!
# Lifts to the faces along a diffeomorphism

Let a diffeomorphism `j` of surfaces carry pieces of the first surface to pieces of the second,
through diffeomorphisms `b f` of the pieces.  Then the lifts to the pieces of a web of the second
surface correspond to those of its preimage.

## Main results

* `FurtherTheorems.SLnNaturality.isCutMap_of_isSummand`: a diffeomorphism cuts along nothing.
* `FurtherTheorems.SLnNaturality.bijOn_faceLifts`: the lifts correspond.
-/

open scoped Manifold ContDiff
open Set Function Surface Skein SLnTriangle FurtherTheory.CornerGeneration

universe u v

noncomputable section

namespace FurtherTheorems.SLnNaturality

/-- A diffeomorphism that preserves the orientations is the inclusion of a summand. -/
theorem isSummand_diffeomorph {S T : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace T]
    [ChartedSpace (EuclideanHalfSpace 2) T] [IsManifold (𝓡∂ 2) ∞ T]
    {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) T}
    (f : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T) (hf : o.Preserves o' f) : IsSummand o o' f f.symm where
  contMDiff := f.contMDiff
  contMDiff_retraction := f.symm.contMDiff
  leftInverse := f.symm_apply_apply
  isClopen_range := f.surjective.range_eq ▸ isClopen_univ
  preserves := hf
  boundary x hx := by
    rw [← f.preimage_boundary (by simp)] at hx
    exact hx

variable {n : ℕ} {S S' : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  [IsManifold (𝓡∂ 2) ∞ S'] {o : Manifold.Orientation (𝓡∂ 2) S}
  {o' : Manifold.Orientation (𝓡∂ 2) S'} {j : S → S'} {k : S' → S}

/-- A diffeomorphism cuts along nothing. -/
theorem isCutMap_of_isSummand (h : IsSummand o o' j k) (hj : Surjective j) : IsCutMap j ∅ where
  contMDiff := h.contMDiff
  injective_mfderiv := injective_mfderiv_of_preserves h.preserves
  surjective := hj
  isClosedMap C hC := by
    rw [image_eq_preimage_of_inverse h.leftInverse (LeftInverse.rightInverse_of_surjective
      h.leftInverse hj)]
    exact hC.preimage h.contMDiff_retraction.continuous
  isClosed_wall := isClosed_empty
  mem_wall_iff x := by simp [h.mem_boundary_iff]
  mem_boundary x := h.mem_boundary_iff.1
  eq_of_eq x y e := .inl (h.injective e)
  fibre_le_two x y _ e _ := .inl (h.injective e)
  eq_of_mem_component x y e _ := h.injective e

/-- The part of a web over a summand is a lift. -/
theorem webPart_mem_lifts (h : IsSummand o o' j k) (W : FramedWeb (𝓡∂ 2) S' n) :
    h.webPart W ∈ W.lifts j :=
  ⟨h.webPart_frames W, h.webPart_vertices W, fun l p _ => by rw [h.webPart_states]; rfl,
    fun l x y t e => by rw [h.injective e]⟩

/-- Going back and forth along a diffeomorphism does not change a web. -/
theorem webPart_webPart (h : IsSummand o o' j k) (h' : IsSummand o' o k j)
    (W : FramedWeb (𝓡∂ 2) S n) : h.webPart (h'.webPart W) = W := by
  refine FramedWeb.ext ?_ ?_ (funext fun l => ?_)
  · rw [h.webPart_frames, h'.webPart_frames]
    ext x
    rw [mem_preimage, mem_preimage, h.tangentPairMap_retraction]
  · rw [h.webPart_vertices, h'.webPart_vertices]
    ext ⟨x, t⟩
    simp [h.leftInverse]
  · rw [h.webPart_states, h'.webPart_states]
    ext ⟨x, t⟩
    simp [h.leftInverse]

variable {F F' : Type*} {D : Type u} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {oD : Manifold.Orientation (𝓡∂ 2) D} {χ : F → D → S} {χ' : F' → D → S'}
  {b c : F → D → D}

/-- **Lifts to the faces along a diffeomorphism.** -/
theorem webPart_mem_faceLifts (h : IsSummand o o' j k) {φ : F → F'}
    (hb : ∀ f, IsSummand oD oD (b f) (c f)) (hcomm : ∀ f y, χ' (φ f) (b f y) = j (χ f y))
    (hχ : ∀ f y, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (χ f) y)
    (hχ' : ∀ f y, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (χ' f) y)
    {W : FramedWeb (𝓡∂ 2) S' n} {L : F' → FramedWeb (𝓡∂ 2) D n} (hL : L ∈ W.faceLifts χ') :
    (fun f => (hb f).webPart (L (φ f))) ∈ (h.webPart W).faceLifts χ := by
  refine ⟨fun f => ⟨?_, ?_, fun l p hp => ?_⟩, fun l f g x y t e => ?_⟩
  · rw [(hb f).webPart_frames, (hL.1 _).1, h.webPart_frames]
    ext v
    simp only [mem_preimage]
    rw [FramedWeb.tangentPairMap_prodMap_comp (χ := fun f => j ∘ χ f) (χ₁ := χ) (fun _ _ => rfl)
      (fun y => h.contMDiff.mdifferentiableAt (by simp)) hχ f v,
      FramedWeb.tangentPairMap_prodMap_comp (χ := fun _ : Unit => j ∘ χ f)
        (χ₁ := fun _ : Unit => b f) (fun _ x => hcomm f x) (hχ' _)
        (fun _ _ => (hb f).contMDiff.mdifferentiableAt (by simp)) () v]
  · rw [(hb f).webPart_vertices, (hL.1 _).2.1, h.webPart_vertices]
    ext ⟨x, t⟩
    simp [hcomm]
  · rw [(hb f).webPart_states, h.webPart_states]
    have hp' : χ' (φ f) (b f p.1) ∈ (𝓡∂ 2).boundary S' := by
      rw [hcomm]
      exact h.boundary _ hp
    obtain ⟨y, t⟩ := p
    refine ((hL.1 (φ f)).2.2 l (b f y, t) hp').trans ?_
    simp [hcomm]
  · rw [(hb f).webPart_states, (hb g).webPart_states]
    exact hL.2 l (φ f) (φ g) (b f x) (b g y) t (by rw [hcomm, hcomm, e])

/-- **The lifts to the faces correspond along a diffeomorphism.** -/
theorem bijOn_faceLifts (h : IsSummand o o' j k) (h' : IsSummand o' o k j) {φ : F ≃ F'}
    (hb : ∀ f, IsSummand oD oD (b f) (c f)) (hc : ∀ f, IsSummand oD oD (c f) (b f))
    (hcomm : ∀ f y, χ' (φ f) (b f y) = j (χ f y))
    (hχ : ∀ f y, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (χ f) y)
    (hχ' : ∀ f y, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (χ' f) y) (W : FramedWeb (𝓡∂ 2) S' n) :
    BijOn (fun (L : F' → FramedWeb (𝓡∂ 2) D n) f => (hb f).webPart (L (φ f)))
      (W.faceLifts χ') ((h.webPart W).faceLifts χ) := by
  refine InvOn.bijOn (f' := fun L f => (hc (φ.symm f)).webPart (L (φ.symm f)))
    ⟨fun L _ => funext fun f => ?_, fun L _ => funext fun f => ?_⟩
    (fun L hL => webPart_mem_faceLifts h hb hcomm hχ hχ' hL) fun L hL => ?_
  · obtain ⟨f, rfl⟩ := φ.surjective f
    simp only [φ.symm_apply_apply]
    exact webPart_webPart (hc f) (hb f) _
  · simp only [φ.symm_apply_apply]
    exact webPart_webPart (hb f) (hc f) _
  · rw [← webPart_webPart h' h W]
    refine webPart_mem_faceLifts h' (φ := φ.symm) (fun f => hc (φ.symm f)) (fun f y => ?_) hχ' hχ hL
    obtain ⟨f, rfl⟩ := φ.surjective f
    rw [φ.symm_apply_apply, ← h.leftInverse (χ f _), ← hcomm, (hc f).leftInverse]

end FurtherTheorems.SLnNaturality
