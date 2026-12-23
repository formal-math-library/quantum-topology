import Canon.Lemmas.GeometricCanonicalBasis.AffineBundle
import Canon.Lemmas.GeometricCanonicalBasis.Dimension.Smooth

/-!
# Bundles of affine spaces over an irreducible scheme

Bundles of affine spaces are smooth, and irreducible if the base is.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {X Y : Scheme.{u}} {g : X ⟶ Y} {e : ℕ} (hg : IsAffineBundle g e)
include hg

/-- Bundles of affine spaces are smooth. -/
theorem IsAffineBundle.smooth : Smooth g := by
  have : IsZariskiLocalAtTarget (@Smooth) := HasRingHomProperty.instIsZariskiLocalAtTarget _
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict fun y ↦ ?_
  obtain ⟨U, hy, P, _, x, -, sq⟩ := hg y
  have := smoothOfRelativeDimension_affineSpace_over U P
  have : Smooth (𝔸(P; U) ↘ U) := SmoothOfRelativeDimension.smooth (Nat.card P) _
  refine ⟨U, hy, ?_⟩
  rw [← (isPullback_morphismRestrict g U).flip.isoIsPullback_hom_snd _ _ sq]
  infer_instance

/-- A bundle of affine spaces over an irreducible scheme is irreducible. -/
theorem IsAffineBundle.irreducibleSpace [IrreducibleSpace Y] : IrreducibleSpace X := by
  have := hg.smooth
  have h (y : Y) : IsIrreducible (g ⁻¹' {y}) := by
    obtain ⟨U, hy, P, _, x, -, sq⟩ := hg y
    obtain ⟨y, rfl⟩ : y ∈ Set.range U.ι := by simpa using hy
    have h₁ := (𝔸(P; U) ↘ U).isIrreducible_preimage (AffineSpace.isOpenMap_over U)
      (isIrreducible_singleton (x := y))
    have h₂ := Scheme.image_preimage_eq_of_isPullback sq.flip {y}
    rw [Set.image_singleton] at h₂
    exact h₂ ▸ h₁.image _ x.continuous.continuousOn
  have h₁ := (IrreducibleSpace.isIrreducible_univ Y).preimage_of_isPreirreducible_fiber g
    g.isOpenMap (fun y ↦ (h y).isPreirreducible) (by
      obtain ⟨x, -⟩ := (h (Nonempty.some inferInstance)).nonempty
      exact ⟨g x, trivial, x, rfl⟩)
  exact (irreducibleSpace_def X).2 h₁

end ComparisonTheorems.GeometricCanonicalBasis
