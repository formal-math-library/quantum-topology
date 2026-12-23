import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Complements of subschemes

A closed subscheme has an open complement, and an open subscheme has a closed complement.
-/

universe u

open AlgebraicGeometry CategoryTheory

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {X Z U : Scheme.{u}} (i : Z ⟶ X) (j : U ⟶ X) [IsClosedImmersion i] [IsOpenImmersion j]

/-- A closed subscheme has an open complement. -/
theorem exists_isCompl_range_ι : ∃ V : X.Opens, IsCompl (Set.range i) (Set.range V.ι) :=
  ⟨⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩, by
    rw [Scheme.Opens.range_ι]
    exact isCompl_compl⟩

/-- An open subscheme has a closed complement. -/
theorem exists_isCompl_range : ∃ (Z : Scheme.{u}) (i : Z ⟶ X), IsClosedImmersion i ∧
    IsCompl (Set.range i) (Set.range j) :=
  ⟨_, (Scheme.IdealSheafData.vanishingIdeal j.opensRange.compl).subschemeι, inferInstance, by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact isCompl_compl.symm⟩

end ComparisonTheorems.GeometricCanonicalBasis
