/-
A product neighbourhood of the surface of a trisection in which the pieces are the sectors.
-/
import Canon.Lemmas.HandleCalculus.Corner.SectorTube
import Canon.Lemmas.HandleCalculus.Proofs.Diagram.PlaneCoordinate
import Canon.Lemmas.Manifold.RegularLevelTube.Tube
import Mathlib.Geometry.Manifold.ContMDiffMap
import Mathlib.Geometry.Manifold.Metrizable

/-!
# The sector tube of a trisection

The surface of a locally trisected compact four-manifold is a closed connected smooth surface
with a product neighbourhood in which the three sets are the three sectors.

## Main results

* `HandleCalculus.IsLocallyTrisected.exists_sectorTube`: the tube.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {T : Fin 3 → Set M}

/-- **The surface has a sector tube.** -/
theorem IsLocallyTrisected.exists_sectorTube (hT : IsLocallyTrisected T)
    (hS : IsClosed (⋂ c, T c)) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : SecondCountableTopology S)
      (_ : CompactSpace S) (_ : ConnectedSpace S)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S) (_ : IsManifold (𝓡 2) ∞ S)
      (Φ : S × EuclideanSpace ℝ (Fin 2) → M), IsSectorTube T Φ := by
  obtain ⟨W, p, δ₀, hSW, hp, hsec, hsurj, hδ₀, hK⟩ := hT.exists_planeCoordinate hS
  let f : Fin 2 → W → ℝ := fun l x => p x l
  have hmem0 : ∀ x ∈ W, (p x = 0 ↔ x ∈ ⋂ c, T c) := fun x hx => by
    rw [mem_iInter, ← Trisection.SphereTrisection.mem_sector_inter_iff, hsec x hx, hsec x hx,
      hsec x hx]
    exact ⟨fun h c => by fin_cases c; exacts [h.1, h.2.1, h.2.2], fun h => ⟨h 0, h 1, h 2⟩⟩
  have hzero : ∀ x : W, x ∈ Manifold.zeroSet f ↔ (x : M) ∈ ⋂ c, T c := fun x => by
    rw [← hmem0 x x.2]
    exact ⟨fun h => PiLp.ext h, fun h l => by simp [f, h]⟩
  have hfs : ∀ l, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (f l) := fun l =>
    ((contDiff_piLp_apply (p := 2) (i := l) (𝕜 := ℝ) (E := fun _ : Fin 2 => ℝ)).contMDiff.comp
      hp).comp contMDiff_subtype_val
  have hreg : Manifold.IsRegularZeroSet (𝓡 4) 2 f := by
    refine ⟨hfs, fun x _ => BoundarylessManifold.isInteriorPoint' x, by simp, fun x hx u => ?_⟩
    obtain ⟨v, hv⟩ := hsurj x ((hzero x).1 hx) (WithLp.toLp 2 u)
    have hval : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (Subtype.val : W → M) x :=
      Manifold.isLocalDiffeomorph_subtype_val W x
    obtain ⟨v', hv'⟩ := (hval.bijective_mfderiv (by simp)).2 v
    refine ⟨v', fun l => ?_⟩
    have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ)
        (fun q : EuclideanSpace ℝ (Fin 2) => q l) (p x) :=
      (mdifferentiableAt_iff_differentiableAt.2 (EuclideanSpace.proj (𝕜 := ℝ) l).differentiableAt)
    have h2 : MDifferentiableAt (𝓡 4) (𝓡 2) p x := hp.mdifferentiableAt (by simp)
    show mfderiv (𝓡 4) 𝓘(ℝ, ℝ)
      ((fun q : EuclideanSpace ℝ (Fin 2) => q l) ∘ p ∘ (Subtype.val : W → M)) x v' = u l
    rw [mfderiv_comp x h1 (h2.comp x (hval.mdifferentiableAt (by simp))),
      mfderiv_comp x h2 (hval.mdifferentiableAt (by simp)), mfderiv_eq_fderiv,
      show (fun q : EuclideanSpace ℝ (Fin 2) => q l) = EuclideanSpace.proj (𝕜 := ℝ) l from rfl,
      ContinuousLinearMap.fderiv]
    show EuclideanSpace.proj (𝕜 := ℝ) l
      (mfderiv (𝓡 4) (𝓡 2) p x (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : W → M) x v')) = u l
    rw [hv', hv]
    rfl
  have hK' : IsCompact {x : W | ∀ l, |f l x| ≤ δ₀} := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    convert hK using 1
    ext y
    exact ⟨by rintro ⟨z, hz, rfl⟩; exact ⟨z.2, hz⟩, fun h => ⟨⟨y, h.1⟩, h.2, rfl⟩⟩
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4)) M
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) M
  have : LocallyCompactSpace W := W.isOpen.locallyCompactSpace
  let _ := hreg.chartedSpace
  have := hreg.isManifold
  obtain ⟨δ, Θ, hδ, hδ', hΘ, hΘ0, hΘl, hΘi, hΘimg, hfΘ⟩ :=
    hreg.exists_tube hδ₀ hK' fun x _ => BoundarylessManifold.isInteriorPoint' x
  -- the surface
  let S := Manifold.zeroSet f
  have hhom : IsEmbedding fun z : S => ((z : W) : M) :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  have hrange : range (fun z : S => ((z : W) : M)) = ⋂ c, T c := by
    ext y
    exact ⟨by rintro ⟨z, rfl⟩; exact (hzero z).1 z.2,
      fun h => ⟨⟨⟨y, hSW h⟩, (hzero _).2 h⟩, rfl⟩⟩
  have hSc : CompactSpace S := ⟨by
    rw [hhom.isCompact_iff, image_univ, hrange]; exact hS.isCompact⟩
  have hSn : ConnectedSpace S := by
    rw [connectedSpace_iff_univ]
    refine ⟨?_, (hhom.isInducing.isPreconnected_image).1 ?_⟩
    · obtain ⟨y, hy⟩ := hT.isConnected.1
      exact ⟨⟨⟨y, hSW hy⟩, (hzero _).2 hy⟩, trivial⟩
    · rw [image_univ, hrange]; exact hT.isConnected.2
  refine ⟨S, inferInstance, inferInstance, hhom.isInducing.secondCountableTopology, hSc, hSn,
    inferInstance, inferInstance, ?_⟩
  let coord : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ
  let Φ : S × EuclideanSpace ℝ (Fin 2) → M := fun q =>
    (Θ (coord (shrink δ q.2), q.1) : M)
  have hsmall : ∀ (w : EuclideanSpace ℝ (Fin 2)) l, |coord (shrink δ w) l| < δ := fun w l =>
    (PiLp.norm_apply_le (shrink δ w) l).trans_lt (norm_shrink_lt hδ w)
  have hpΦ : ∀ q, p (Φ q) = shrink δ q.2 := fun q =>
    PiLp.ext fun l => hfΘ (coord (shrink δ q.2), q.1) (hsmall q.2) l
  refine ⟨Φ, ?_⟩
  have hl : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ Φ := fun q => by
    have hsw : IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 2)) ∞
        (fun q : S × EuclideanSpace ℝ (Fin 2) => (coord (shrink δ q.2), q.1)) q :=
      IsLocalDiffeomorphAt.comp (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 2)) ((Fin 2 → ℝ) × S)
        ((Diffeomorph.prodComm (𝓡 2) (𝓡 2) S (EuclideanSpace ℝ (Fin 2)) ∞).isLocalDiffeomorph q)
        (IsLocalDiffeomorphAt.prodMap
          (IsLocalDiffeomorphAt.comp 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ)
            (isLocalDiffeomorph_shrink hδ _) (coord.toDiffeomorph.isLocalDiffeomorph _))
          ((Diffeomorph.refl (𝓡 2) S ∞).isLocalDiffeomorph _))
    exact IsLocalDiffeomorphAt.comp (𝓡 4) M
      (IsLocalDiffeomorphAt.comp (𝓡 4) W hsw (hΘl _ (hsmall q.2)))
      (Manifold.isLocalDiffeomorph_subtype_val W _)
  have hinj : Injective Φ := fun q q' h => by
    have h' := hΘi (x₁ := (coord (shrink δ q.2), q.1)) (hsmall q.2)
      (x₂ := (coord (shrink δ q'.2), q'.1)) (hsmall q'.2) (Subtype.ext h)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
    exact Prod.ext h2 ((isOpenEmbedding_shrink hδ).injective (coord.injective h1))
  refine ⟨hl.isLocalHomeomorph.isOpenEmbedding_of_injective hinj, hl, fun c => ?_, ?_⟩
  · ext q
    have hc : 0 < δ * (√(1 + ‖q.2‖ ^ 2))⁻¹ := by positivity
    rw [mem_preimage, ← hsec (Φ q) (Θ (coord (shrink δ q.2), q.1)).2, hpΦ]
    simp [shrink, smul_mem_sector_iff hc]
  · refine subset_antisymm (fun y hy => ?_) ?_
    · refine ⟨(⟨⟨y, hSW hy⟩, (hzero _).2 hy⟩, 0), ⟨mem_univ _, rfl⟩, ?_⟩
      show ((Θ (coord (shrink δ 0), _) : W) : M) = y
      rw [shrink, smul_zero, map_zero, hΘ0]
    · rintro _ ⟨⟨z, w⟩, ⟨-, rfl : w = 0⟩, rfl⟩
      show ((Θ (coord (shrink δ 0), z) : W) : M) ∈ _
      rw [shrink, smul_zero, map_zero, hΘ0]
      exact (hzero z).1 z.2

end HandleCalculus
