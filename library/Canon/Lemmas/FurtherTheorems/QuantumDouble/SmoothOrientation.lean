import Canon.Lemmas.SharedLemmasB.UnderlyingManifold
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Surface.MappingClassGroup

/-!
# Diffeomorphisms of surfaces preserve orientation in local homology

* `FurtherTheorems.QuantumDouble.exists_orientation_preservesOn`: diffeomorphisms that preserve an
  orientation of the tangent bundle of a surface, with or without boundary, preserve an orientation
  in local homology.
-/

open AlgebraicTopology Module Set Topology TopManifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.QuantumDouble

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- **Diffeomorphisms that preserve an orientation of the tangent bundle** of a surface, with or
without boundary, preserve an orientation in local homology. -/
theorem exists_orientation_preservesOn (o : Manifold.Orientation (𝓡∂ 2) M) :
    ∃ o' : TopManifold.Orientation 2 M, ∀ h ∈ Surface.orientationPreserving o,
      o'.PreservesOn o' h univ := by
  suffices key : ∃ o' : TopManifold.Orientation (finrank ℝ (EuclideanSpace ℝ (Fin 2))) M,
      ∀ h ∈ Surface.orientationPreserving o, o'.PreservesOn o' h univ by
    rwa [finrank_euclideanSpace_fin] at key
  have hint : manifoldInterior (finrank ℝ (EuclideanSpace ℝ (Fin 2))) M = (𝓡∂ 2).interior M := by
    rw [finrank_euclideanSpace_fin, ← ModelWithCorners.compl_boundary, ← boundary_eq_modelBoundary]
    exact ext fun x => ⟨fun hx => hx, fun hx _ => hx⟩
  have hopen : IsOpen (manifoldInterior (finrank ℝ (EuclideanSpace ℝ (Fin 2))) M) := by
    rw [hint]
    exact ModelWithCorners.isOpen_interior (n := ∞) (by simp)
  let U : TopologicalSpace.Opens M := ⟨_, hopen⟩
  have hU : BoundarylessManifold (𝓡∂ 2) U :=
    ⟨fun x => ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 (hint.subset x.2)⟩
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 2)) ≠ 0 := by simp
  obtain ⟨μ, hμ, -⟩ :=
    SharedLemmasB.existsUnique_isHomologicalForm (I := 𝓡∂ 2) hn (o.restrictOpens U)
  refine ⟨⟨fun x => μ.toFun x, fun x => ?_⟩, fun h hh => ?_⟩
  · obtain ⟨e₀, he₀⟩ := SharedLemmasB.exists_euclideanChart (I := 𝓡∂ 2) (M := U) x
    obtain ⟨e, hx, het⟩ := exists_chart_target_eq_univ e₀ he₀
    obtain ⟨r, hr, μB, hB, hμB⟩ := homologyAlong.exists_ball_of_isLocallyConsistent ℤ
      μ.isLocallyConsistent (fun y => (μ.toFun y).span_eq_top) e hx
    exact ⟨e, hx, het, r, hr, μB, hB, hμB⟩
  · have hm : ∀ x : U, h x ∈ U := fun x _ => by
      rw [mem_boundary_iff_of_isOpenEmbedding h.isOpenEmbedding]
      exact x.2
    let k : U ≃ₜ U := h.subtype fun x => ⟨fun hx => hm ⟨x, hx⟩, fun hx _ hb =>
      hx ((mem_boundary_iff_of_isOpenEmbedding h.isOpenEmbedding x).2 hb)⟩
    have hk : ContMDiff (𝓡∂ 2) (𝓡∂ 2) 1 k := fun x =>
      (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
        (P := ContDiffWithinAtProp (𝓡∂ 2) (𝓡∂ 2) 1) k univ x).1
        (contMDiffAt_subtype_iff.2 ((hh.1 (x : M)).of_le (by simp)))
    have hp : ∀ x, Export.Manifold.PreservesOrientationAt μ μ k x := fun x =>
      ((SharedLemmasB.preservesAt_iff_preservesOrientationAt hn hμ hμ (hk x)).1
        (Manifold.Orientation.preserves_restrictOpens_of_comp (j := h) (Φ := k) (fun _ => rfl)
          (fun x => (hk x).mdifferentiableAt one_ne_zero)
          (fun x _ => (hh.1 x).mdifferentiableAt (by simp)) (fun x _ => hh.2.2 x) x)).2
    have he : IsOpenEmbedding ((univ : Set U).domRestrict k) :=
      k.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal
    rw [Orientation.preservesOn_iff_of_isOpen isOpen_univ]
    let w : {x : U // (x : M) ∈ (univ : Set M)} → ↥(univ : Set U) := fun x => ⟨x.1, trivial⟩
    have hw : IsOpenEmbedding w := IsOpenEmbedding.of_comp _
      isOpen_univ.isOpenEmbedding_subtypeVal
      (isOpen_univ.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal
    let g : {x : U // (x : M) ∈ (univ : Set M)} → U := fun x => ⟨h x.1, hm x.1⟩
    have hg : Continuous g := k.continuous.comp continuous_subtype_val
    have hgi : Function.Injective g := fun a b hab => Subtype.ext (k.injective hab)
    have h2 (x) (α : homologyAlong ℤ ({x} : Set {x : U // (x : M) ∈ (univ : Set M)})
        (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :
        (homologyAlong.map ℤ _ he.continuous he.injective (w x) _).hom
            ((homologyAlong.map ℤ w hw.continuous hw.injective x _).hom α) =
          (homologyAlong.map ℤ g hg hgi x _).hom α := by
      rw [homologyAlong.map_map]
      rfl
    refine ⟨fun x _ => hm x, hg, hgi, fun x => ?_⟩
    obtain ⟨β, hβ, hβ'⟩ := (Export.preservesOrientationAt_iff_matches isOpen_univ he μ μ
      (mem_univ x.1)).1 (hp x.1)
    obtain ⟨α, rfl⟩ := (homologyAlong.bijective_map ℤ w hw x _).2 β
    exact ⟨α, (homologyAlong.map_map ℤ w hw.continuous hw.injective _ _ _ x _ α).symm.trans hβ,
      (h2 x α).symm.trans hβ'⟩

end FurtherTheorems.QuantumDouble
