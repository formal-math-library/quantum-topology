/-
The tori of a decomposition as a family of bands.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.TopBandFamily

/-!
# The bands of a torus decomposition

The collar of the tori of a decomposition is a family of bands, one for each torus.  The manifold
cut along the family is the manifold cut along the collar, so both have the same pieces.

## Main results

* `UniversalPairing.exists_topBandFamily_of_subset`: some of the tori.
* `UniversalPairing.exists_topBandFamily_of_collar`: all tori.
-/

noncomputable section

open Set Function Topology
open scoped Manifold
open Canon (TwoSidedCut)
open Manifold3 (IsTorusDecomposition)
open NormalSurfaces NormalSurfaces.TorusUniqueness

namespace UniversalPairing

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- **Tori of a decomposition as a family of bands** with the same cut manifold. -/
theorem exists_topBandFamily_of_subset {𝒯 𝒰 : Set (Set M)} (h : IsTorusDecomposition (𝓡∂ 3) 𝒯)
    (h𝒰 : 𝒰 ⊆ 𝒯) {C : TwoSidedCut M} (hC : C.surface = ⋃₀ 𝒰)
    (hint : range C.collar ⊆ (𝓡∂ 3).interior M) :
    ∃ F : TopBandFamily M, F.cut = cutSet C.collar ∧
      F.ends = C.collar '' {p | p.2 = 1 ∨ p.2 = -1} := by
  obtain ⟨S, c, hS, hc, h0⟩ := C
  subst hC
  have hfin := (TorusFamily.finite h).subset h𝒰
  have := hfin.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin 𝒰
  have hT (T : 𝒰) := TorusFamily.isIncompressibleTorus_of_mem h (h𝒰 T.2)
  let τ (T : 𝒰) : Circle × Circle ≃ₜ T.1 := (TorusFamily.nonempty_homeomorph (hT T)).some
  let ι (T : 𝒰) : Circle × Circle → ↥(⋃₀ 𝒰) := inclusion (subset_sUnion_of_mem T.2) ∘ τ T
  have hdis {T T' : 𝒰} {y : M} (hy : y ∈ T.1) (hy' : y ∈ T'.1) : T = T' :=
    Subtype.ext (by_contra fun hne =>
      disjoint_left.1 (TorusFamily.pairwiseDisjoint h (h𝒰 T.2) (h𝒰 T'.2) hne) hy hy')
  have hι (T : 𝒰) : IsOpenEmbedding (ι T) := by
    refine ⟨(IsEmbedding.inclusion _).comp (τ T).isEmbedding, ?_⟩
    have hcl : IsClosed (⋃₀ (𝒰 \ {T.1})) := by
      rw [sUnion_eq_biUnion]
      exact hfin.sdiff.isClosed_biUnion fun R hR => (TorusFamily.isCompact (hT ⟨R, hR.1⟩)).isClosed
    convert hcl.isOpen_compl.preimage continuous_subtype_val using 1
    ext y
    constructor
    · rintro ⟨k, rfl⟩ ⟨R, hR, hkR⟩
      exact hR.2 (congrArg Subtype.val (hdis (T := ⟨R, hR.1⟩) (T' := T) hkR (τ T k).2))
    · intro hy
      obtain ⟨R, hR, hyR⟩ := y.2
      obtain rfl : R = T.1 := by_contra fun hne => hy ⟨R, ⟨hR, hne⟩, hyR⟩
      obtain ⟨k, hk⟩ := (τ T).surjective ⟨y, hyR⟩
      exact ⟨k, Subtype.ext (congrArg Subtype.val hk :)⟩
  let F : TopBandFamily M :=
    { n := n
      band i := c ∘ Prod.map (ι (e.symm i)) id
      isOpenEmbedding i := hc.comp ((hι _).prodMap .id)
      pairwise_disjoint i j hij := disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ => hij (e.symm.injective
        (hdis (τ _ p.1).2 ((congrArg (fun r => (r.1 : M)) (hc.injective (hp.trans hq.symm))) ▸
          (τ _ q.1).2)))
      range_subset_interior i := by
        rw [TopManifold.other_manifoldInterior_eq_modelInterior]
        exact (range_comp_subset_range _ _).trans hint
      isPi1Injective i := by
        have hr : range (fun k => c (ι (e.symm i) k, 0)) = (e.symm i).1 := by
          simp only [h0]
          exact ((τ (e.symm i)).surjective.range_comp Subtype.val).trans Subtype.range_coe
        exact hr ▸ TorusFamily.isPi1Injective (hT (e.symm i)) }
  have key (A : Set ℝ) : ⋃ i, F.band i '' {p | p.2 ∈ A} = c '' {p | p.2 ∈ A} := by
    refine (iUnion_subset fun i => ?_).antisymm ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact mem_image_of_mem c hp
    · rintro _ ⟨⟨⟨y, T, hyT, hy⟩, t⟩, ht, rfl⟩
      obtain ⟨k, hk⟩ := (τ ⟨T, hyT⟩).surjective ⟨y, hy⟩
      refine mem_iUnion.2 ⟨e ⟨T, hyT⟩, (k, t), ht, congrArg (fun q => c (q, t)) ?_⟩
      rw [e.symm_apply_apply]
      exact Subtype.ext (congrArg Subtype.val hk :)
  exact ⟨F, congrArg compl (key _), key {t | t = 1 ∨ t = -1}⟩

/-- **The tori of a decomposition as a family of bands** with the same cut manifold. -/
theorem exists_topBandFamily_of_collar {𝒯 : Set (Set M)} (h : IsTorusDecomposition (𝓡∂ 3) 𝒯)
    {C : TwoSidedCut M} (hC : C.surface = ⋃₀ 𝒯) (hint : range C.collar ⊆ (𝓡∂ 3).interior M) :
    ∃ F : TopBandFamily M, F.cut = cutSet C.collar ∧
      F.ends = C.collar '' {p | p.2 = 1 ∨ p.2 = -1} :=
  exists_topBandFamily_of_subset h subset_rfl hC hint

end UniversalPairing
