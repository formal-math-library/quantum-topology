import Canon.Lemmas.Duality.SmallCochains
import Canon.Lemmas.RelativeCohomology.Excision
import Canon.Lemmas.RelativeCohomology.TriadCup
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Tactic.FindSyntax
import Mathlib.Tactic.Have

/-!
# Extension by zero, keeping the support

An open embedding `ι : Y → M` into a Hausdorff space lets one extend a cocycle of `Y` which
vanishes off a compact set `K` to one of `M` which vanishes off `ι '' K`; the pull-back of the
extension differs from the given cocycle by the coboundary of a cochain which itself vanishes off
`K`.

## Main results

* `FurtherProofs.DInvariant.AlgebraicTopology.exists_isVanishingOn_compl_image_extension`.
-/

open Set Topology CategoryTheory Simplicial Opposite

noncomputable section

namespace FurtherProofs.DInvariant.AlgebraicTopology

open _root_.AlgebraicTopology

variable {Y M : Type} [TopologicalSpace Y] [TopologicalSpace M] {k : ℕ} {ι : C(Y, M)}

/-- **Extension by zero, with the support.**  A cocycle vanishing off a compact `K` is, up to the
coboundary of a cochain vanishing off `K`, the pull-back of one vanishing off the image of `K`. -/
theorem exists_isVanishingOn_compl_image_extension [T2Space M] (hι : IsOpenEmbedding ι)
    {K : Set Y} (hK : IsCompact K) {φ' : singularCochain Y ℚ (k + 1)}
    (hφK : IsVanishingOn φ' Kᶜ) (hφ : singularCoboundary ℚ Y ℚ (k + 1) φ' = 0) :
    ∃ φ : singularCochain M ℚ (k + 1), IsVanishingOn φ (ι '' K)ᶜ ∧
      singularCoboundary ℚ M ℚ (k + 1) φ = 0 ∧
      ∃ η : singularCochain Y ℚ k, IsVanishingOn η Kᶜ ∧
        singularCochainMap ℚ ℚ (k + 1) ι φ = φ' + singularCoboundary ℚ Y ℚ k η := by
  have hK' : IsCompact (ι '' K) := hK.image ι.continuous
  have hpre : ι ⁻¹' (ι '' K)ᶜ = Kᶜ := by rw [preimage_compl, preimage_image_eq _ hι.injective]
  have hmem : φ' ∈ relativeCocycles ℚ Y ℚ (ι ⁻¹' (ι '' K)ᶜ) (k + 1) := by
    rw [hpre]
    exact ⟨mem_relativeCochains_iff_isVanishingOn.2 hφK, hφ⟩
  have hUV : interior (range ι) ∪ interior (ι '' K)ᶜ = univ := by
    rw [hι.isOpen_range.interior_eq, hK'.isClosed.isOpen_compl.interior_eq, eq_univ_iff_forall]
    exact fun x => (em (x ∈ ι '' K)).imp (fun h => image_subset_range _ _ h) id
  obtain ⟨c, hc⟩ := (relativeCohomology.bijective_map_excision ℚ ℚ ι hι.isEmbedding (ι '' K)ᶜ hUV
    (k + 1) (mapsTo_preimage ι _)).2 (Submodule.Quotient.mk ⟨φ', hmem⟩)
  obtain ⟨⟨φ, hφ'⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_mk_iff] at hc
  obtain ⟨η, hη, hη'⟩ := mem_relativeCoboundaries_succ_iff.1 hc
  refine ⟨φ, mem_relativeCochains_iff_isVanishingOn.1 hφ'.1, hφ'.2, η, ?_, ?_⟩
  · have h := mem_relativeCochains_iff_isVanishingOn.1 hη
    rwa [hpre] at h
  · rw [hη', add_sub_cancel]
    rfl

end FurtherProofs.DInvariant.AlgebraicTopology
