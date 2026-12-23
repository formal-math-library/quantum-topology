import Canon.Lemmas.HandleCalculus.Proofs.Wall.Isotopy
import Canon.Manifold.CompactIsotopy

/-!
# Ambient isotopies of closed four-manifolds

The proofs on trisections and on spheres in closed four-manifolds use smooth isotopies of the
identity with support in a set `U`.  These are the official compactly supported isotopies
`Manifold.IsCompactlySupportedIsotopy` whose points outside some compact subset of `U` are fixed;
for the whole manifold the two notions are the same.

## Main results

* `Published2.Links.FourIsotopy.isAmbientIsotopy_iff`: for every set `U`.
* `Published2.Links.FourIsotopy.isAmbientIsotopy_univ_iff`: for the whole manifold.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Links.FourIsotopy

open HandleCalculus.Wall

variable {Z : ClosedFour} {U : Set Z.carrier}
  {Φ : ℝ → Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier}

/-- For every subset `U` of every closed four-manifold, an ambient isotopy in `U` in the sense of
the proofs is an official compactly supported isotopy that fixes the points outside some compact
subset of `U`. -/
theorem isAmbientIsotopy_iff :
    IsAmbientIsotopy Z U Φ ↔ Manifold.IsCompactlySupportedIsotopy (𝓡∂ 4) Φ ∧
      ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ t, ∀ x ∉ K, Φ t x = x := by
  constructor
  · rintro ⟨h, h0, K, hK, hKU, hfix⟩
    exact ⟨⟨h, Diffeomorph.ext h0, K, hK, hfix⟩, K, hK, hKU, hfix⟩
  · rintro ⟨⟨h, h0, -⟩, hK⟩
    exact ⟨h, fun x => by rw [h0]; rfl, hK⟩

/-- In every closed four-manifold the ambient isotopies of the proofs without a condition on the
support are the official compactly supported isotopies. -/
theorem isAmbientIsotopy_univ_iff :
    IsAmbientIsotopy Z univ Φ ↔ Manifold.IsCompactlySupportedIsotopy (𝓡∂ 4) Φ := by
  refine isAmbientIsotopy_iff.trans (and_iff_left_of_imp fun h => ?_)
  obtain ⟨K, hK, hfix⟩ := h.2.2
  exact ⟨K, hK, subset_univ K, hfix⟩

end Published2.Links.FourIsotopy
