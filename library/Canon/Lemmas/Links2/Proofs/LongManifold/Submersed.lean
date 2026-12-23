import Canon.CobordismProgram.StructuredFamily
import Canon.Lemmas.CobordismProgram.LongManifold.Projection

/-!
# Families of manifolds submersed onto the simplex

The proofs consider sets of points of `ℝ^r × ℝ^d × |Δ^l|_e` that are submersed onto the extended
simplex. This file proves that they are the submanifolds whose tangent spaces are mapped onto the
directions of the simplex, and that the official families are those of them that are proper over
their domain.

## Main results

* `Published2.Links.LongManifold.isSubmersed_iff`
* `Published2.Links.LongManifold.isFamily_iff`
-/

open CobordismProgram CobordismProgram.LongManifold HigherBord

namespace Published2.Links.LongManifold

variable {r n d l : ℕ} {M : Set (Total r d l)}

/-- **Submersed families.** A set of points of `ℝ^r × ℝ^d × |Δ^l|_e` is a submersed family of
`n`-manifolds in the proofs exactly when it is officially a submanifold of dimension `n + l` whose
tangent spaces are mapped onto the directions of the extended simplex. -/
theorem isSubmersed_iff : IsSubmersed n M ↔
    IsSubmanifold (n + l) (Total.toAmbient '' M) ∧ ∀ x ∈ M,
      (tangentSpace (Total.toAmbient '' M) x.toAmbient).map (simplexProj r d l) =
        simplexDirection l := by
  refine ⟨fun h => ⟨?_, fun x hx => ?_⟩, fun h x hx => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ((isSubmersiveOnAt_iff_map_tangentSpace (Set.mem_image_of_mem _ hx)).1 (h x hx)).1
  · exact ((isSubmersiveOnAt_iff_map_tangentSpace (Set.mem_image_of_mem _ hx)).1 (h x hx)).2
  · have hx' := Set.mem_image_of_mem Total.toAmbient hx
    exact (isSubmersiveOnAt_iff_map_tangentSpace hx').2 ⟨h.1 _ hx', h.2 x hx⟩

/-- **Official families.** A set of points of `ℝ^r × ℝ^d × |Δ^l|_e` is officially a smooth family of
`n`-manifolds over `Ω` exactly when it lies over `Ω`, is proper over `Ω`, and is a submersed family
in the proofs. -/
theorem isFamily_iff {Ω : Set ((Fin d → ℝ) × ExtSimplex l)} : IsFamily n Ω M ↔
    (∀ x ∈ M, x.2 ∈ Ω) ∧ (∀ K ⊆ Ω, IsCompact K → IsCompact (M ∩ Prod.snd ⁻¹' K)) ∧
      IsSubmersed n M :=
  ⟨fun h => ⟨h.mem_domain, h.isCompact_inter, h.submersion⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

end Published2.Links.LongManifold
