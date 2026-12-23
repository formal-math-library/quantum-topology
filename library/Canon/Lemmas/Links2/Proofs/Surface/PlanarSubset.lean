/-
The planar regions of a surface are its compact subsurfaces of genus zero.
-/
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Surface.TypeCompact
import Canon.Other.Proofs.Lemmas.Manifold.Surface.ComplementaryDisc

/-!
# Planar regions

In the proofs a planar region with `n` holes is a compact set with an embedding in the sphere whose
image is the complement of the insides of `n` disjoint closed discs.  There a disc is a continuous
injection of the closed unit disc.  Officially the discs are images of the unit disc under open
embeddings of the plane, and the set is a surface of genus zero with `n` boundary circles and no
punctures.  By the Schoenflies theorem the discs are the same.

## Main results

* `Published2.Links.PlanarSubset.isPlanarRegion_iff`: the embeddings and discs of a planar region.
* `Published2.Links.PlanarSubset.exists_isPlanarRegion_iff`: the sets with `n` holes.
* `Published2.Links.PlanarSubset.isPlanar_iff`: the sets with any finite number of holes.
-/

noncomputable section

open Set Metric Topology Function Surface Canon

namespace Published2.Links.PlanarSubset

/-- The closed disc that a continuous injection fills in the sphere is also the closed disc of an
open embedding of the plane. -/
theorem exists_isOpenEmbedding {g : ℂ → TwoSphere} (hg : IsDiscMap g) :
    ∃ D : EuclideanSpace ℝ (Fin 2) → TwoSphere, IsOpenEmbedding D ∧
      D '' ball 0 1 = g '' ball 0 1 ∧ D '' closedBall 0 1 = g '' closedBall 0 1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨G, -, -, hG⟩ := hg.exists_compl
  have hv : G 0 ∉ g '' closedBall 0 1 := hG.subset (mem_image_of_mem G (mem_ball_self one_pos))
  set σ := stereographic' 2 (G 0)
  have hsource : g '' closedBall 0 1 ⊆ σ.source := fun y hy => by
    rw [stereographic'_source]
    exact fun h => hv (h ▸ hy)
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have he : e '' closedBall 0 1 = closedBall 0 1 := by rw [e.image_closedBall, map_zero]
  have he' : e '' ball 0 1 = ball 0 1 := by rw [e.image_ball, map_zero]
  have hmaps : MapsTo (g ∘ e) (closedBall 0 1) σ.source := fun x hx =>
    hsource (mem_image_of_mem g (he.subset (mem_image_of_mem e hx)))
  have hγ : ContinuousOn (σ ∘ g ∘ e) (closedBall 0 1) :=
    σ.continuousOn.comp (hg.continuousOn.comp e.continuous.continuousOn
      (mapsTo_iff_image_subset.2 he.subset)) hmaps
  have hi : InjOn (σ ∘ g ∘ e) (closedBall 0 1) :=
    σ.injOn.comp (hg.injOn.comp e.injective.injOn (mapsTo_iff_image_subset.2 he.subset)) hmaps
  obtain ⟨R, hR⟩ := ((isCompact_closedBall _ _).image_of_continuousOn hγ).isBounded.subset_ball 0
  obtain ⟨Ψ, -, hΨ⟩ := exists_homeomorph_image_ball_euclidean one_pos
    (lt_max_of_lt_right one_lt_two : (1 : ℝ) < max R 2) hγ hi
    (mapsTo_iff_image_subset.2 (hR.trans (ball_subset_ball (le_max_left R 2))))
  have hD : IsOpenEmbedding (σ.symm ∘ Ψ.symm) :=
    (σ.symm.isOpenEmbedding (stereographic'_target _)).comp Ψ.symm.isOpenEmbedding
  have hball : (σ.symm ∘ Ψ.symm) '' ball 0 1 = g '' ball 0 1 := by
    have h : Ψ.symm '' ball 0 1 = (σ ∘ g ∘ e) '' ball 0 1 := by
      conv_lhs => rw [← hΨ, ← image_comp, Ψ.symm_comp_self, image_id]
    rw [image_comp, h, ← he', ← image_comp, ← image_comp]
    exact image_congr fun x hx => σ.left_inv (hmaps (ball_subset_closedBall hx))
  refine ⟨_, hD, hball, Subset.antisymm ?_ ?_⟩
  · rw [← closure_ball _ one_ne_zero]
    refine (image_closure_subset_closure_image hD.continuous).trans ?_
    rw [hball]
    exact closure_minimal (image_mono ball_subset_closedBall) hg.isCompact_image.isClosed
  · have hg' := hg.continuousOn
    rw [← closure_ball _ one_ne_zero] at hg' ⊢
    refine hg'.image_closure.trans ?_
    rw [← hball]
    exact closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall _ _).image hD.continuous).isClosed

variable {S : Type*} [TopologicalSpace S] {K : Set S}

/-- **Planar regions.**  Given discs in the sphere and a given map make a set a planar region
exactly when the discs are those of open embeddings of the plane, with disjoint closed discs, and
the map is a homeomorphism of the set with the complement of the open discs. -/
theorem isPlanarRegion_iff {ι : Type} {f : S → TwoSphere} {g : ι → ℂ → TwoSphere} :
    IsPlanarRegion K f g ↔ (∀ i, IsDiscMap (g i)) ∧
      ∃ D : ι → EuclideanSpace ℝ (Fin 2) → TwoSphere,
        (∀ i, IsOpenEmbedding (D i) ∧ D i '' ball 0 1 = g i '' ball 0 1 ∧
          D i '' closedBall 0 1 = g i '' closedBall 0 1) ∧
        (Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1)) ∧
        ∃ φ : K ≃ₜ ↥(⋃ i, D i '' ball 0 1)ᶜ, ∀ x, (φ x : TwoSphere) = f x := by
  constructor
  · intro h
    choose D hD hball hclosed using fun i => exists_isOpenEmbedding (h.isDiscMap i)
    have : CompactSpace K := isCompact_iff_compactSpace.1 h.isCompact
    have hf : IsEmbedding (K.domRestrict f) := ((continuousOn_iff_continuous_domRestrict.1
      h.continuousOn).isClosedEmbedding (injOn_iff_injective.1 h.injOn)).isEmbedding
    have hr : range (K.domRestrict f) = (⋃ i, D i '' ball 0 1)ᶜ := by
      simp only [range_domRestrict, h.image_eq, hball]
    refine ⟨h.isDiscMap, D, fun i => ⟨hD i, hball i, hclosed i⟩, fun i j hij => ?_,
      hf.toHomeomorph.trans (.setCongr hr), fun _ => rfl⟩
    simp only [hclosed]
    exact h.disjoint hij
  · rintro ⟨hg, D, hD, hd, φ, hφ⟩
    have hf : K.domRestrict f = fun x => (φ x : TwoSphere) := funext fun x => (hφ x).symm
    have hc : IsClosed (⋃ i, D i '' ball 0 1)ᶜ :=
      (isOpen_iUnion fun i => (hD i).1.isOpenMap _ isOpen_ball).isClosed_compl
    have := isCompact_iff_compactSpace.1 hc.isCompact
    refine ⟨isCompact_iff_compactSpace.2 φ.symm.compactSpace, ?_, ?_, hg, fun i j hij => ?_, ?_⟩
    · exact continuousOn_iff_continuous_domRestrict.2
        (hf ▸ continuous_subtype_val.comp φ.continuous)
    · exact injOn_iff_injective.2 (hf ▸ Subtype.val_injective.comp φ.injective)
    · simpa only [(hD _).2.2] using hd hij
    · rw [← range_domRestrict, hf, range_comp' Subtype.val φ, φ.range_coe, image_univ,
        Subtype.range_coe]
      simp only [(hD _).2.1]

/-- **Planar regions with `n` holes.**  A subset of a space is a planar region with `n` holes, for
some embedding in the sphere and some discs, exactly when it is a compact surface of genus zero with
`n` boundary circles. -/
theorem exists_isPlanarRegion_iff {n : ℕ} :
    (∃ (f : S → TwoSphere) (g : Fin n → ℂ → TwoSphere), IsPlanarRegion K f g) ↔
      IsOfType K 0 n 0 := by
  let e : standard 0 ≃ₜ TwoSphere := .setCongr standard_zero_eq_sphere
  constructor
  · rintro ⟨f, g, h⟩
    obtain ⟨-, D, hD, hd, φ, -⟩ := isPlanarRegion_iff.1 h
    refine ⟨fun i => e.symm ∘ D i, ∅, fun i => e.symm.isOpenEmbedding.comp (hD i).1,
      fun i j hij => ?_, fun _ => by simp, rfl,
      ⟨φ.trans ((e.symm.image _).trans (.setCongr ?_))⟩⟩
    · show Disjoint ((e.symm ∘ D i) '' _) ((e.symm ∘ D j) '' _)
      rw [image_comp, image_comp]
      exact disjoint_image_of_injective e.symm.injective (hd hij)
    · rw [image_compl_eq e.symm.bijective, image_iUnion, Finset.coe_empty, union_empty]
      simp only [image_comp]
  · rintro ⟨D, P, hD, hd, -, hP, ⟨φ⟩⟩
    obtain rfl := Finset.card_eq_zero.1 hP
    let ι : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
    have hι : ι '' closedBall 0 1 = closedBall 0 1 := by rw [ι.image_closedBall, map_zero]
    have hι' : ι '' ball 0 1 = ball 0 1 := by rw [ι.image_ball, map_zero]
    refine ⟨extend Subtype.val (fun x : K => e (φ x)) fun _ => e (stereoPlane 0),
      fun i => e ∘ D i ∘ ι, isPlanarRegion_iff.2 ⟨fun i => ⟨?_, ?_⟩, fun i => e ∘ D i,
        fun i => ⟨e.isOpenEmbedding.comp (hD i), ?_, ?_⟩, fun i j hij => ?_,
        φ.trans ((e.image _).trans (.setCongr ?_)), fun x => ?_⟩⟩
    · exact (e.continuous.comp ((hD i).continuous.comp ι.continuous)).continuousOn
    · exact (e.injective.comp ((hD i).injective.comp ι.injective)).injOn
    · rw [← comp_assoc, image_comp (e ∘ D i) ι, hι']
    · rw [← comp_assoc, image_comp (e ∘ D i) ι, hι]
    · show Disjoint ((e ∘ D i) '' _) ((e ∘ D j) '' _)
      rw [image_comp, image_comp]
      exact disjoint_image_of_injective e.injective (hd hij)
    · rw [image_compl_eq e.bijective, Finset.coe_empty, union_empty, image_iUnion]
      simp only [image_comp]
    · exact (Subtype.val_injective.extend_apply (fun x : K => (e (φ x) : TwoSphere)) _ x).symm

/-- **Planar sets.**  The planar regions are the compact surfaces of genus zero with any finite
number of boundary circles. -/
theorem isPlanar_iff : IsPlanar K ↔ ∃ n, IsOfType K 0 n 0 := by
  constructor
  · rintro ⟨f, ι, _, g, h⟩
    let e := Finite.equivFin ι
    exact ⟨_, exists_isPlanarRegion_iff.1 ⟨f, g ∘ e.symm, h.isCompact, h.continuousOn, h.injOn,
      fun i => h.isDiscMap _, fun i j hij => h.disjoint (e.symm.injective.ne hij),
      h.image_eq.trans (congrArg _ (e.symm.surjective.iUnion_comp _).symm)⟩⟩
  · rintro ⟨n, h⟩
    obtain ⟨f, g, h⟩ := exists_isPlanarRegion_iff.2 h
    exact ⟨f, _, inferInstance, g, h⟩

end Published2.Links.PlanarSubset
