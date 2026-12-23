import Canon.Lemmas.FloerAnalysis.CONT.Transport.NearlySymmetric
import Canon.Sutured.Floer

/-!
# Sutured Floer homology under a biholomorphism of surfaces

A biholomorphism of the surfaces of two balanced diagrams that carries the circles to the circles
and the outer regions to the outer regions carries data and generic paths of the first diagram to
data and generic paths of the second with conjugate differentials modulo two.  So a diagram may
be given any complex structure pulled back from one that is diffeomorphic to it.

## Main results

* `FurtherProofs.DInvariant.Sutured.SurfaceFloerData.exists_map`: the image data.
-/

open scoped Manifold ContDiff Topology

open Set Filter Function HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
  FloerAnalysis.Transport

noncomputable section

namespace FurtherProofs.DInvariant.Sutured

open _root_.Sutured

namespace SurfaceFloerData

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {d : ℕ} {σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S'} {a b : Fin d → Set S} {a' b' : Fin d → Set S'}
  {π ρ : Equiv.Perm (Fin d)}

/-- A biholomorphism carries data to data. -/
theorem exists_map (ha : ∀ k, a' k = σ '' a (π k)) (hb : ∀ k, b' k = σ '' b (ρ k))
    (T : SurfaceFloerData a b) :
    ∃ T' : SurfaceFloerData a' b', T'.marked = σ '' T.marked ∧
      T'.nearDiagonal = symMap σ '' T.nearDiagonal ∧ IsImageMetric σ T.metric T'.metric := by
  obtain ⟨g, hg⟩ := exists_isImageMetric σ T.metric
  have hU : (⋃ k, a' k ∪ b' k) = σ '' ⋃ k, a k ∪ b k := by
    simp only [iUnion_union_distrib, image_union, image_iUnion, ha, hb]
    exact congrArg₂ (· ∪ ·) (π.iSup_comp (g := fun k => σ '' a k))
      (ρ.iSup_comp (g := fun k => σ '' b k))
  refine ⟨⟨σ '' T.marked, symMap σ '' T.nearDiagonal, g,
    exists_isNearlySymmetric_symMap ha hb rfl rfl hg T.exists_isNearlySymmetric,
    fun x hx => ?_, ?_, ?_⟩, rfl, rfl, hg⟩
  · obtain ⟨y, rfl⟩ := σ.surjective x
    obtain ⟨q, hq, hqy⟩ := T.meetsEveryRegion y fun hy => hx (hU ▸ mem_image_of_mem σ hy)
    refine ⟨σ q, mem_image_of_mem σ hq, ?_⟩
    have hy : y ∈ (⋃ k, a k ∪ b k)ᶜ := fun hy => hx (hU ▸ mem_image_of_mem σ hy)
    have h := σ.toHomeomorph.image_connectedComponentIn (s := (⋃ k, a k ∪ b k)ᶜ) hy
    rw [image_compl_eq σ.toHomeomorph.bijective] at h
    rw [hU]
    exact h.subset (mem_image_of_mem σ hqy)
  · obtain ⟨K, hK, hKV⟩ := T.exists_compact
    refine ⟨σ '' K, hK.image σ.continuous, fun p ⟨k, hk⟩ => ⟨_, hKV (fun j => σ.symm (p j))
      ⟨k, fun h => hk ⟨_, h, σ.apply_symm_apply (p k)⟩⟩, ?_⟩⟩
    simp
  · rw [show closure (symMap σ '' T.nearDiagonal) = symMap σ '' closure T.nearDiagonal from
      ((symMap (d := d) σ).toHomeomorph.image_closure _).symm, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ (hxT | hxT)
    · exact Set.disjoint_left.1 T.disjoint_closure hx
        (Or.inl ((symMap σ).symm_apply_apply x ▸ mapsTo_symMap_symm ha hxT))
    · exact Set.disjoint_left.1 T.disjoint_closure hx
        (Or.inr ((symMap σ).symm_apply_apply x ▸ mapsTo_symMap_symm hb hxT))

end SurfaceFloerData

end FurtherProofs.DInvariant.Sutured
