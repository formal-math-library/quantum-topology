/-
The cup pairing and the cocycles with compact support of an open subspace.
-/
import Canon.Lemmas.Duality.CupPairingInvariance
import Canon.Lemmas.Duality.Oriented.CupPairing
import Canon.Lemmas.FurtherProofs.RationalSurgery.Duality.OrientationPullback
import Canon.Lemmas.FurtherProofs.RationalSurgery.Duality.PairingCohomology
import Canon.Lemmas.FurtherProofs.RationalSurgery.RelativeCohomology.Excision

/-!
# Open embeddings of oriented manifolds

Let `ι : Y → M` be an open embedding which carries the orientation `O'` of `Y` to `O`.  A
cocycle with compact support in the image pulls back to a cocycle with compact support, the cup
pairing is kept, and by excision every cocycle with compact support of `Y` arises in this way up
to a coboundary.

## Main results

* `AlgebraicTopology.mapsOrientation_pullbackOrientation_self`.
* `AlgebraicTopology.exists_mem_compactSupportCocycles_range_sub_mem`: extension by zero.
* `AlgebraicTopology.Oriented.cupPairing_singularCochainMap_of_isOpenEmbedding`.
-/

open Set Topology CategoryTheory Simplicial Opposite

noncomputable section

namespace FurtherProofs.RationalSurgery.AlgebraicTopology

open _root_.AlgebraicTopology

variable {Y M : Type} [TopologicalSpace Y] [TopologicalSpace M] {n k : ℕ} {ι : C(Y, M)}

/-- An injective map carries the pull-back of an orientation to that orientation. -/
theorem mapsOrientation_pullbackOrientation_self {O : singularChain M n → M → Prop}
    (hO : IsOrientation O) (hι : Function.Injective ι) :
    MapsOrientation ι (pullbackOrientation ι O) O := by
  rintro z y ⟨V, -, -, -, z', -, hzz', hOz'⟩
  have h := hzz'.singularChainPush_compl hι
  rw [image_singleton] at h
  exact hO.of_homologousRel hOz' h.symm

variable (hι : IsOpenEmbedding ι)

include hι

/-- The pull-back of a cocycle with compact support in the image of an open embedding has compact
support. -/
theorem singularCochainMap_mem_compactSupportCocycles_of_subset {φ : singularCochain M ℚ k}
    (hφ : φ ∈ compactSupportCocycles (range ι) k) :
    singularCochainMap ℚ ℚ k ι φ ∈ compactSupportCocycles (univ : Set Y) k := by
  obtain ⟨K, hK, hKι, hφK⟩ := hφ.1
  refine ⟨⟨ι ⁻¹' K, hι.isInducing.isCompact_preimage' hK hKι, subset_univ _,
    IsVanishingOn.singularCochainMap ℚ ι hφK⟩, ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← singularCochainMap_singularCoboundary,
    (mem_compactSupportCocycles.1 hφ).2, map_zero]

/-- **Extension by zero.**  Every cocycle with compact support of the source of an open embedding
is, up to a coboundary, the pull-back of a cocycle with compact support in the image. -/
theorem exists_mem_compactSupportCocycles_range_sub_mem [T2Space M] {φ' : singularCochain Y ℚ k}
    (hφ' : φ' ∈ compactSupportCocycles (univ : Set Y) k) :
    ∃ φ ∈ compactSupportCocycles (range ι) k,
      singularCochainMap ℚ ℚ k ι φ - φ' ∈ singularCoboundariesB ℚ Y ℚ k := by
  have hrel : ∀ {X : Type} [TopologicalSpace X] {S : Set X} {φ : singularCochain X ℚ k},
      φ ∈ relativeCochains ℚ X ℚ S k ↔ IsVanishingOn φ S := by
    intro X _ S φ
    have hker : φ ∈ relativeCochains ℚ X ℚ S k ↔
        singularCochainMap ℚ ℚ k (ContinuousMap.restrict S (ContinuousMap.id X)) φ = 0 := by
      exact Iff.rfl
    rw [hker]
    constructor
    · intro h σ hσ
      have hσ' : ∀ x, SingularSimplex.toMap σ x ∈ S := by
        exact hσ
      let g : C(stdSimplex ℝ (Fin (k + 1)), S) :=
        ⟨fun x => ⟨SingularSimplex.toMap σ x, hσ' x⟩,
          (SingularSimplex.toMap σ).continuous.subtype_mk hσ'⟩
      have h₁ := congr_fun h ((TopCat.toSSetObjEquiv (TopCat.of S) (op ⦋k⦌)).symm g)
      refine Eq.trans (congrArg φ ?_) h₁
      exact (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋k⦌)).injective
        (ContinuousMap.ext fun _ => rfl)
    · intro h
      refine funext fun σ => IsVanishingOn.singularCochainMap ℚ
        (ContinuousMap.restrict S (ContinuousMap.id X)) h σ ?_
      exact fun x => (SingularSimplex.toMap σ x).2
  obtain ⟨K, hK, -, hφK⟩ := hφ'.1
  have hK' : IsCompact (ι '' K) := hK.image ι.continuous
  have hpre : ι ⁻¹' (ι '' K)ᶜ = Kᶜ := by rw [preimage_compl, preimage_image_eq _ hι.injective]
  have hφK' : φ' ∈ relativeCochains ℚ Y ℚ Kᶜ k := hrel.2 hφK
  have hmem : φ' ∈ relativeCocycles ℚ Y ℚ (ι ⁻¹' (ι '' K)ᶜ) k := by
    rw [hpre]
    exact ⟨hφK', hφ'.2⟩
  have hUV : interior (range ι) ∪ interior (ι '' K)ᶜ = univ := by
    rw [hι.isOpen_range.interior_eq, hK'.isClosed.isOpen_compl.interior_eq, eq_univ_iff_forall]
    exact fun x => (em (x ∈ ι '' K)).imp (fun h => image_subset_range _ _ h) id
  obtain ⟨c, hc⟩ := (relativeCohomology.bijective_map_excision ℚ ℚ ι hι.isEmbedding (ι '' K)ᶜ hUV k
    (mapsTo_preimage ι _)).2 (Submodule.Quotient.mk ⟨φ', hmem⟩)
  obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_mk_iff] at hc
  have hφ₁ : φ ∈ relativeCochains ℚ M ℚ (ι '' K)ᶜ k := hφ.1
  have hφ₂ : IsVanishingOn φ (ι '' K)ᶜ := hrel.1 hφ₁
  refine ⟨φ, ⟨⟨ι '' K, hK', image_subset_range _ _, hφ₂⟩, hφ.2⟩, ?_⟩
  cases k with
  | zero =>
    exact (Submodule.mem_bot ℚ).2 (mem_relativeCoboundaries_zero_iff.1 hc)
  | succ m =>
    obtain ⟨η, -, hη⟩ := mem_relativeCoboundaries_succ_iff.1 hc
    exact ⟨η, hη⟩

namespace Oriented

open _root_.AlgebraicTopology.Oriented

variable [T2Space Y] [T2Space M] {O' : singularChain Y n → Y → Prop}
  {O : singularChain M n → M → Prop}

/-- **The cup pairing along an open embedding.**  The pull-backs of a cocycle and of a cocycle
with compact support in the image have the cup pairing of the two. -/
theorem cupPairing_singularCochainMap_of_isOpenEmbedding (hO' : IsOrientation O')
    (hO : IsOrientation O) (hor : MapsOrientation ι O' O) {j q : ℕ} (hjq : j + q = n)
    {ψ : singularCochain M ℚ j} (hψ : ψ ∈ singularCocyclesB ℚ M ℚ j)
    {φ : singularCochain M ℚ q} (hφ : φ ∈ compactSupportCocycles (range ι) q) :
    cupPairing O' univ (singularCochainMap ℚ ℚ j ι ψ) (singularCochainMap ℚ ℚ q ι φ) =
      cupPairing O univ ψ φ := by
  obtain ⟨K, hK, hKι, hφK⟩ := hφ.1
  have hKc : IsCompact (ι ⁻¹' K) := hι.isInducing.isCompact_preimage' hK hKι
  obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain hO' hKc
  have hpush := hz.singularChainPush hι.injective hor
  rw [image_preimage_eq_of_subset hKι] at hpush
  have hmem : ∀ {X : Type} [TopologicalSpace X] (c : singularChain X n),
      c ∈ singularChainsIn X univ n := fun c =>
    (mem_singularChainsIn_iff c).2 fun _ _ _ => mem_univ _
  rw [cupPairing_eq hO' isOpen_univ hjq
      (by rw [← preimage_univ (f := ι)]
          exact singularCochainMap_mem_cocyclesOn ι (by rw [cocyclesOn_univ]; exact hψ))
      (singularCochainMap_mem_compactSupportCocycles_of_subset hι hφ).2 hKc (subset_univ _)
      (IsVanishingOn.singularCochainMap ℚ ι hφK) (hmem z) hz,
    cupPairing_eq hO isOpen_univ hjq (by rw [cocyclesOn_univ]; exact hψ) hφ.2 hK (subset_univ _)
      hφK (hmem _) hpush,
    ← singularCochainMap_cochainCupAux, ← linearCombination_singularCochainMap_eq (R := ℚ)]

end Oriented

end FurtherProofs.RationalSurgery.AlgebraicTopology
