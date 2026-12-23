import Canon.Surface.MappingClassGroup

/-!
# Diffeomorphisms of a marked surface and Mathlib's diffeomorphisms

The group of diffeomorphisms of a marked manifold consists of self-homeomorphisms. Its members
are exactly the maps that underlie a diffeomorphism in the sense of Mathlib with the properties
asked for: `FurtherNotions.mem_diffeoGroup_iff_exists_diffeomorph`.
-/

open scoped Manifold ContDiff

namespace FurtherNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- Agreement with Mathlib. A self-homeomorphism of the oriented manifold `S` belongs to the group
`Diff⁺(S, ∂S; P)` exactly when it underlies a diffeomorphism, in Mathlib's sense, that preserves
the orientation, fixes the boundary pointwise and maps `P` onto itself. -/
theorem mem_diffeoGroup_iff_exists_diffeomorph (o : Manifold.Orientation I S) (P : Set S)
    (f : S ≃ₜ S) :
    f ∈ Surface.diffeoGroup o P ↔ ∃ φ : S ≃ₘ^∞⟮I, I⟯ S, φ.toHomeomorph = f ∧
      o.Preserves o φ ∧ (∀ x ∈ I.boundary S, φ x = x) ∧ φ '' P = P := by
  constructor
  · rintro ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩
    exact ⟨⟨f.toEquiv, h1, h2⟩, Homeomorph.ext fun _ => rfl, h3, h4, h5⟩
  · rintro ⟨φ, rfl, h3, h4, h5⟩
    exact ⟨⟨⟨φ.contMDiff, φ.symm.contMDiff, h3⟩, h4⟩, h5⟩

end FurtherNotions
