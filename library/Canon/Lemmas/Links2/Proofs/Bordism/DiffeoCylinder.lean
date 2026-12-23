/-
Morphisms of the bordism category that come from diffeomorphisms.
-/
import Canon.Lemmas.Links2.Proofs.Bordism.Category
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Exchange
import Canon.Published2.Bordism.DiffeoCylinder

/-!
# Cylinders of diffeomorphisms

In the proofs a morphism of the oriented bordism category is the cylinder of a diffeomorphism
(`Canon.TQFT.IsDiffeoHom`) exactly when its image in the official bordism category is induced by a
diffeomorphism (`Published2.Bordism.IsCylinderOfDiffeo`).  The functor between the two categories is
an equivalence, so this compares all morphisms.
-/

namespace Published2.Links.Bordism

open Canon (Bord)

/-- **A morphism of the bordism category of the proofs is the cylinder of an orientation-preserving
diffeomorphism if and only if the same morphism of the official bordism category is**, in every
dimension. -/
theorem isDiffeoHom_iff {m : ℕ} {X Y : Bord m} (f : X ⟶ Y) : Canon.TQFT.IsDiffeoHom f ↔
    Published2.Bordism.IsCylinderOfDiffeo ((toOfficial m).map f) := by
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨φ, (Manifold.Orientation.preserves_ofOther_iff _ _ _).2 hφ,
      (officialHom_ofDiffeomorph φ hφ).symm⟩
  · rintro ⟨φ, hφ, h⟩
    exact ⟨φ, (Manifold.Orientation.preserves_ofOther_iff _ _ _).1 hφ, (toOfficial m).map_injective
      (h.symm.trans (officialHom_ofDiffeomorph φ _).symm)⟩

end Published2.Links.Bordism
