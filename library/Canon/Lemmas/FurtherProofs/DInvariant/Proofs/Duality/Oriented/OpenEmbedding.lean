import Canon.Lemmas.Duality.CompactSupport
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound

/-!
# Open embeddings of oriented manifolds

Let `ι : Y → M` be an open embedding which carries the orientation `O'` of `Y` to `O`.  A
cocycle with compact support in the image pulls back to a cocycle with compact support, the cup
pairing is kept, and by excision every cocycle with compact support of `Y` arises in this way up
to a coboundary.
-/

open Set Topology CategoryTheory Simplicial Opposite

noncomputable section

namespace FurtherProofs.DInvariant.AlgebraicTopology

open _root_.AlgebraicTopology

variable {Y M : Type} [TopologicalSpace Y] [TopologicalSpace M] {n k : ℕ} {ι : C(Y, M)}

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

end FurtherProofs.DInvariant.AlgebraicTopology
