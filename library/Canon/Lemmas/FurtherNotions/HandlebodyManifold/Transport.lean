/-
Isotopies of the front face as diffeomorphisms of the 4-manifolds behind it.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.AttachmentMap
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.BodyMap
import Canon.Lemmas.FurtherNotions.KirbyValue.Positions

/-!
# Isotopies of the 1-handles do not change the 4-manifold

An isotopy of the front face that carries the feet of the 1-handles of `V` to those of `V'` induces
a diffeomorphism of the 4-manifolds of the 1-handles.  A 4-manifold with 2-handles attached to one
of them also has them attached to the other.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsCarriedTo.isBodyEmbedding`,
  `FurtherNotions.RelativeHandlebody.OneHandlebody.IsCarriedTo.exists_diffeomorph`: the diffeomorphism.
* `FurtherNotions.RelativeHandlebody.Handlebody.exists_diffeomorph_of_isFaceIsotopy`: it carries the
  framed link along.
* `FurtherNotions.RelativeHandlebody.IsTwoHandleAttachment.map`: 2-handles attached to `B` are attached
  to every 4-manifold diffeomorphic to `B`.
-/

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

namespace OneHandlebody.IsCarriedTo

variable {s t : ℕ} {V V' : OneHandlebody s t} {F : ℝ → Space → Space} (h : V.IsCarriedTo V' (F 1))
  (hF : Handlebody.IsFaceIsotopy s t V.height V'.height F)

include h hF

/-- The last map of the isotopy induces a map of the 4-manifolds of the 1-handles. -/
theorem isBodyEmbedding : V.region.IsBodyEmbedding V'.region (F 1) where
  contDiff := hF.contDiff_apply 1
  injective := (hF.exists_inverse 1).choose_spec.2.1.injective
  det_pos := hF.det_pos 1
  mem_carrier _ hp := hF.apply_mem_slab_iff.2 hp
  exists_foot _ hφ := h.exists_feet hF hφ
  exists_foot_of_eq _ hψ _ _ _ _ _ _ := h.exists_feet' hF hψ

/-- The 1-handles are carried back by the inverse isotopy. -/
theorem exists_symm : ∃ G, Handlebody.IsFaceIsotopy s t V'.height V.height G ∧
    V'.IsCarriedTo V (G 1) ∧ RightInverse (G 1) (F 1) := by
  obtain ⟨G, hG, hl, hr⟩ := hF.exists_symm
  refine ⟨G, hG, ⟨fun φ' hφ' => ?_, fun φ hφ => ?_⟩, hr⟩
  · obtain ⟨φ, hφ, e⟩ := h.2 φ' hφ'
    exact ⟨φ, hφ, fun b v hv => by rw [comp_apply, e b hv, comp_apply, hl]⟩
  · obtain ⟨φ', hφ', e⟩ := h.1 φ hφ
    exact ⟨φ', hφ', fun b v hv => by rw [comp_apply, e b hv, comp_apply, hl]⟩

/-- **Isotopies of the front face** induce diffeomorphisms of the 4-manifolds of the 1-handles. -/
theorem exists_diffeomorph : ∃ Φ : V.region.Body ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ V'.region.Body,
    (Φ : V.region.Body → V'.region.Body) = (h.isBodyEmbedding hF).map := by
  obtain ⟨G, hG, h', hr⟩ := h.exists_symm hF
  have hb := h.isBodyEmbedding hF
  refine ⟨hb.isLocalDiffeomorph_map.diffeomorphOfBijective ⟨hb.injective_map, fun y => ?_⟩, rfl⟩
  obtain ⟨x, rfl⟩ := V'.region.surjective_toBody y
  refine ⟨V.region.toBody ((h'.isBodyEmbedding hG).mapBack x), congrArg V'.region.toBody ?_⟩
  exact Subtype.ext (ext_face (by simp [Region.IsBodyEmbedding.mapBack, hr (face x.1)])
    (by simp [Region.IsBodyEmbedding.mapBack]))

end OneHandlebody.IsCarriedTo

/-- An isotopy of the front face that carries the 1-handles and the framed link of `W` to those of
`W'` induces a diffeomorphism of the 4-manifolds of the 1-handles that carries the link along. -/
theorem Handlebody.exists_diffeomorph_of_isFaceIsotopy {s t : ℕ} {W W' : Handlebody s t}
    {F : ℝ → Space → Space} (hF : IsFaceIsotopy s t W.height W'.height F)
    (h : W.toOneHandlebody.IsCarriedTo W'.toOneHandlebody (F 1))
    (hW : W'.trace = F 1 '' W.trace) :
    ∃ Φ : W.region.Body ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W'.region.Body,
      W.region.bodyOrientation.Preserves W'.region.bodyOrientation Φ ∧
      Φ '' (W.region.frontFace '' W.link) = W'.region.frontFace '' W'.link := by
  obtain ⟨Φ, hΦ⟩ := h.exists_diffeomorph hF
  have hl : (W'.link : Set W'.region.Front) = (h.isEmbedding hF).map '' W.link :=
    W'.region.trace_injective (hW.trans ((h.isEmbedding hF).trace_image _).symm)
  refine ⟨Φ, by rw [hΦ]; exact (h.isBodyEmbedding hF).preserves_map, ?_⟩
  rw [hl, hΦ, image_image, image_image]
  exact image_congr fun x _ => (h.isBodyEmbedding hF).map_frontFace (h.isEmbedding hF) x

/-! ### 2-handles attached to diffeomorphic 4-manifolds -/

section TwoHandles

variable {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B]
  {C : Type*} [TopologicalSpace C] [ChartedSpace (EuclideanHalfSpace 4) C]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] {n : ℕ}
  {T : Fin n → Circle × EuclideanHalfSpace 3 → B} {f : B → X}
  {h : Fin n → ℂ × Kirby.UnknotZeroTrace.Disc → X}

/-- The images of half tubes under a diffeomorphism. -/
theorem IsHalfTubeFamily.map (hT : IsHalfTubeFamily T) (ι : B ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ C) :
    IsHalfTubeFamily fun i => ι ∘ T i where
  isLocalDiffeomorph i p := (hT.isLocalDiffeomorph i p).comp _ _ (ι.isLocalDiffeomorph _)
  injective i j p q e := hT.injective i j p q (ι.injective e)

/-- A diffeomorphism carries the attaching circles of half tubes to those of the images. -/
theorem apply_mem_attachingCircles_iff (ι : B ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ C) {x : B} :
    ι x ∈ attachingCircles (fun i => ι ∘ T i) ↔ x ∈ attachingCircles T :=
  exists_congr fun _ => exists_congr fun _ => ι.injective.eq_iff

/-- A 4-manifold with 2-handles attached to `B` also has them attached to every 4-manifold that is
diffeomorphic to `B`. -/
theorem IsTwoHandleAttachment.map (hX : IsTwoHandleAttachment T f h) (ι : B ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ C) :
    IsTwoHandleAttachment (fun i => ι ∘ T i) (f ∘ ι.symm) h := by
  have hs : ∀ y, ∃ x, ι x = y := ι.surjective
  refine ⟨fun y hy => ?_, fun y hy z hz e => ?_, hX.handle_isLocalDiffeomorph, fun i u r v hr => ?_,
    hX.cocore_injective, ?_⟩
  · obtain ⟨x, rfl⟩ := hs y
    refine (ι.symm.isLocalDiffeomorph _).comp _ _ ?_
    rw [ι.symm_apply_apply]
    exact hX.isLocalDiffeomorphAt x (mt (apply_mem_attachingCircles_iff ι).2 hy)
  · obtain ⟨x, rfl⟩ := hs y
    obtain ⟨z, rfl⟩ := hs z
    simp only [comp_apply, ι.symm_apply_apply] at e
    rw [hX.injOn (mt (apply_mem_attachingCircles_iff ι).2 hy)
      (mt (apply_mem_attachingCircles_iff ι).2 hz) e]
  · rw [hX.handle_eq i u r v hr, comp_apply, comp_apply, ι.symm_apply_apply]
  · rw [← hX.compl_image]
    congr 1
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, rfl⟩ := hs z
      exact ⟨x, mt (apply_mem_attachingCircles_iff ι).2 hz, by simp⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨ι x, mt (apply_mem_attachingCircles_iff ι).1 hx, by simp⟩

end TwoHandles

end FurtherNotions.RelativeHandlebody

end
