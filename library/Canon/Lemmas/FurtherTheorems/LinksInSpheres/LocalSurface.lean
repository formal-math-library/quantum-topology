/-
Oriented surfaces in 4-manifolds that embed in four-space, recognised locally.
-/
import Canon.Lemmas.FloerLinks.Ball.SurfaceParam
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.Frames

/-!
# Oriented surfaces are recognised locally

A compact subset of a compact 4-manifold in four-space, with an edge and with pairs of tangent
vectors, is an oriented surface as soon as it agrees near each of its points with some oriented
surface.

## Main definitions and results

* `FurtherTheorems.LinksInSpheres.IsSpaceEmbedding`: embeddings in four-space with a smooth inverse.
* `FurtherTheorems.LinksInSpheres.exists_surface_of_locally`: the recognition.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Manifold Topology FoamCat FloerLinks.LinkedBall

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The plane `ℝ²`. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]

/-- The map `κ` embeds `W` in four-space, and `ρ` is a smooth inverse on the image. -/
structure IsSpaceEmbedding (κ : W → E4) (ρ : E4 → W) : Prop where
  /-- The embedding is smooth. -/
  contMDiff : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ κ
  /-- Its differentials are injective. -/
  injective_mfderiv : ∀ w, Injective (mfderiv (𝓡∂ 4) (𝓡 4) κ w)
  /-- The inverse is smooth on the image. -/
  contMDiffOn_inverse : ContMDiffOn (𝓡 4) (𝓡∂ 4) ∞ ρ (range κ)
  /-- It is the inverse. -/
  leftInverse : LeftInverse ρ κ

namespace IsSpaceEmbedding

variable {κ : W → E4} {ρ : E4 → W} (h : IsSpaceEmbedding κ ρ)

/-- A pair of tangent vectors at one point in coordinates. -/
def coordPair (κ : W → E4) (p : TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W) : E4 × E4 × E4 :=
  (κ p.1.proj, (mfderiv (𝓡∂ 4) (𝓡 4) κ p.1.proj p.1.2 : E4),
    (mfderiv (𝓡∂ 4) (𝓡 4) κ p.2.proj p.2.2 : E4))

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {ι : S → W}

include h

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The differential of a surface read in coordinates. -/
theorem mfderiv_comp_apply (hι : ContMDiff (𝓡∂ 2) (𝓡∂ 4) ∞ ι) (s : S)
    (v : TangentSpace (𝓡∂ 2) s) : (mfderiv (𝓡∂ 2) (𝓡 4) (κ ∘ ι) s v : E4) =
      (mfderiv (𝓡∂ 4) (𝓡 4) κ (ι s) (mfderiv (𝓡∂ 2) (𝓡∂ 4) ι s v) : E4) :=
  DFunLike.congr_fun (mfderiv_comp s ((h.contMDiff _).mdifferentiableAt (by simp))
    ((hι s).mdifferentiableAt (by simp))) v

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- An immersed surface stays immersed in coordinates. -/
theorem injective_mfderiv_comp (hι : ContMDiff (𝓡∂ 2) (𝓡∂ 4) ∞ ι)
    (hd : ∀ s, Injective (mfderiv (𝓡∂ 2) (𝓡∂ 4) ι s)) (s : S) :
    Injective (mfderiv (𝓡∂ 2) (𝓡 4) (κ ∘ ι) s) := fun v w e => hd s
  (h.injective_mfderiv (ι s) ((h.mfderiv_comp_apply hι s v).symm.trans
    (e.trans (h.mfderiv_comp_apply hι s w))))

/-- The frames of a parametrised surface in coordinates are its positive pairs. -/
theorem image_coordPair (oS : Manifold.Orientation (𝓡∂ 2) S)
    (hι : ContMDiff (𝓡∂ 2) (𝓡∂ 4) ∞ ι) :
    coordPair κ '' {p | ∃ (s : S) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun s) ∧
      p = (⟨ι s, mfderiv (𝓡∂ 2) (𝓡∂ 4) ι s (b 0)⟩, ⟨ι s, mfderiv (𝓡∂ 2) (𝓡∂ 4) ι s (b 1)⟩)} =
      positivePairs oS (κ ∘ ι) := by
  ext q
  constructor
  · rintro ⟨-, ⟨s, b, hb, rfl⟩, rfl⟩
    exact ⟨s, b, hb, Prod.ext rfl (Prod.ext (h.mfderiv_comp_apply hι s _).symm
      (h.mfderiv_comp_apply hι s _).symm)⟩
  · rintro ⟨s, b, hb, rfl⟩
    exact ⟨_, ⟨s, b, hb, rfl⟩, Prod.ext rfl (Prod.ext (h.mfderiv_comp_apply hι s _).symm
      (h.mfderiv_comp_apply hι s _).symm)⟩

/-- Pairs over one point are known by their coordinates. -/
theorem coordPair_inj {p q : TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W}
    (hp : p.1.proj = p.2.proj) (hq : q.1.proj = q.2.proj) (e : coordPair κ p = coordPair κ q) :
    p = q := by
  obtain ⟨⟨x, u⟩, ⟨x', v⟩⟩ := p
  obtain ⟨⟨y, u'⟩, ⟨y', v'⟩⟩ := q
  simp only at hp hq
  subst hp hq
  obtain rfl : x = y := h.leftInverse.injective (congrArg Prod.fst e)
  obtain rfl := h.injective_mfderiv x (congrArg (fun r : E4 × E4 × E4 => r.2.1) e)
  obtain rfl := h.injective_mfderiv x (congrArg (fun r : E4 × E4 × E4 => r.2.2) e)
  rfl

end IsSpaceEmbedding

/-- **Oriented surfaces are recognised locally.** -/
theorem exists_surface_of_locally [IsManifold (𝓡∂ 4) ∞ W] [CompactSpace W] {κ : W → E4} {ρ : E4 → W}
    (hκ : IsSpaceEmbedding κ ρ) {F C : Set W}
    {P : Set (TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W)} (hF : IsCompact F) (hC : C ⊆ F)
    (hP : ∀ p ∈ P, p.1.proj ∈ F ∧ p.1.proj = p.2.proj)
    (h : ∀ x ∈ F, ∃ (G : OrientedSurface (𝓡∂ 4) W) (O : Set W), IsOpen O ∧ x ∈ O ∧
      G.carrier ∩ O = F ∩ O ∧ G.boundary ∩ O = C ∩ O ∧
      ∀ p, p.1.proj ∈ O → (p ∈ G.frames ↔ p ∈ P)) :
    ∃ S : OrientedSurface (𝓡∂ 4) W, S.carrier = F ∧ S.boundary = C ∧ S.frames = P := by
  have hemb : IsClosedEmbedding κ := hκ.contMDiff.continuous.isClosedEmbedding
    hκ.leftInverse.injective
  obtain ⟨S, _, _, _, _, _, oS, j, hj, hji, hjd, hjF, hjC, hjP⟩ :=
    exists_surface_of_params (hF.image hκ.contMDiff.continuous) (C := κ '' C)
      (P := IsSpaceEmbedding.coordPair κ '' P) (image_mono hC)
      (by
        rintro q ⟨p, hp, rfl⟩
        exact mem_image_of_mem _ (hP p hp).1)
      (by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨G, O, hO, hxO, hGF, hGC, hGP⟩ := h x hx
        obtain ⟨O', hO', rfl⟩ := hemb.isInducing.isOpen_iff.1 hO
        obtain ⟨T, _, _, _, _, _, o, i, hi, hii, hid, hc, hb, hf⟩ := G.exists_parametrization'
        obtain ⟨s, rfl⟩ : x ∈ range i := hc ▸ (hGF.ge ⟨hx, hxO⟩).1
        obtain ⟨D, e, q₀, hq, hq0, he, hpar⟩ := exists_param_of_surface o (hκ.contMDiff.comp hi)
          (hκ.leftInverse.injective.comp hii) (hκ.injective_mfderiv_comp hi hid) s
        rw [range_comp, ← hc, image_comp, ← hb, ← hκ.image_coordPair o hi, ← hf] at hpar
        refine ⟨D ∩ e ⁻¹' O', e, q₀, ⟨hq, by rw [mem_preimage, he]; exact hxO⟩, hq0, he,
          hpar.of_inter hO' ?_ ?_ fun y hy u v => ?_⟩
        · rw [← image_inter_preimage, hGF, image_inter_preimage]
        · rw [← image_inter_preimage, hGC, image_inter_preimage]
        · constructor
          · rintro ⟨p, hp, hpe⟩
            exact ⟨p, (hGP p (by rw [mem_preimage, show κ p.1.proj = y from
              congrArg Prod.fst hpe]; exact hy)).1 hp, hpe⟩
          · rintro ⟨p, hp, hpe⟩
            exact ⟨p, (hGP p (by rw [mem_preimage, show κ p.1.proj = y from
              congrArg Prod.fst hpe]; exact hy)).2 hp, hpe⟩)
  have hmem : ∀ s, j s ∈ range κ := fun s => by
    obtain ⟨x, -, e⟩ := hjF.le (mem_range_self s)
    exact ⟨x, e⟩
  have hι : ContMDiff (𝓡∂ 2) (𝓡∂ 4) ∞ (ρ ∘ j) := hκ.contMDiffOn_inverse.comp_contMDiff hj hmem
  have hκι : κ ∘ (ρ ∘ j) = j := funext fun s => by
    obtain ⟨x, e⟩ := hmem s
    rw [comp_apply, comp_apply, ← e, hκ.leftInverse]
  refine ⟨⟨F, C, P, S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    oS, ρ ∘ j, hι,
    fun s t e => hji (by rw [← congrFun hκι s, ← congrFun hκι t, comp_apply, e]; rfl),
    fun s v w e => hjd s (?_ : (mfderiv (𝓡∂ 2) (𝓡 4) j s v : E4) = mfderiv (𝓡∂ 2) (𝓡 4) j s w),
    hκ.leftInverse.injective.image_injective ?_, hκ.leftInverse.injective.image_injective ?_, ?_⟩,
    rfl, rfl, rfl⟩
  · rw [← hκι, hκ.mfderiv_comp_apply hι, hκ.mfderiv_comp_apply hι, e]
  · rw [← range_comp, hκι, hjF]
  · rw [← image_comp, hκι, hjC]
  · have hset : IsSpaceEmbedding.coordPair κ '' P = IsSpaceEmbedding.coordPair κ '' {p | ∃ (s : S)
        (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
        b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun s) ∧
        p = (⟨(ρ ∘ j) s, mfderiv (𝓡∂ 2) (𝓡∂ 4) (ρ ∘ j) s (b 0)⟩,
          ⟨(ρ ∘ j) s, mfderiv (𝓡∂ 2) (𝓡∂ 4) (ρ ∘ j) s (b 1)⟩)} := by
      rw [hκ.image_coordPair oS hι, hκι, hjP]
    refine Subset.antisymm (fun p hp => ?_) fun p hp => ?_
    · obtain ⟨q, hq, e⟩ := hset.le (mem_image_of_mem _ hp)
      obtain ⟨s, b, hb, rfl⟩ := hq
      exact ⟨s, b, hb, hκ.coordPair_inj (hP p hp).2 rfl e.symm⟩
    · obtain ⟨q, hq, e⟩ := hset.ge (mem_image_of_mem _ hp)
      obtain ⟨s, b, -, rfl⟩ := hp
      rwa [← hκ.coordPair_inj (hP q hq).2 rfl e]

end FurtherTheorems.LinksInSpheres

end
