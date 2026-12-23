import Canon.Published3.Hyperbolic.TranslationLattice
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.GaugeExistence.CuspScalar

/-!
# The translation lattice of a cusp

Some proofs take the translations of a cusp as the complex numbers `l` for which the conjugate of
the translation by `l` by the coordinate of the cusp is in the group. These are the elements of the
official translation lattice.
-/

namespace Published3.Links.Hyperbolic

open _root_.Hyperbolic SpineCalculus.InfinitesimalRigidity
open scoped MatrixGroups

/-- **The translation lattice** of the proofs is the official one. -/
theorem translationLattice_eq (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (H : SL(2, ℂ)) :
    VolumeConjecture.Expansion.translationLattice Γ H =
      Published3.Hyperbolic.translationLattice Γ H := by
  refine AddSubgroup.ext fun l => ⟨fun h => ⟨_, h, cuspTranslation_apply H l⟩, ?_⟩
  rintro ⟨γ, hγ, h⟩
  have e : γ = cuspTranslation H l := IsometryEquiv.ext fun p => by
    obtain ⟨q, rfl⟩ := (moebius H).surjective p
    exact (h q).trans (cuspTranslation_apply H l q).symm
  change cuspTranslation H l ∈ Γ
  exact e ▸ hγ

end Published3.Links.Hyperbolic
