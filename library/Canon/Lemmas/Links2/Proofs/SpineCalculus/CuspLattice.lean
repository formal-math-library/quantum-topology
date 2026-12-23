import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.CuspCocycle
import Canon.Published3.Hyperbolic.TranslationLattice

/-!
# The translations of a cusp

## Main statements

* `Published2.Links.SpineCalculus.cuspLattice_eq`: the translations of a group in a coordinate at a
  cusp are the official ones.
-/

open Hyperbolic
open scoped MatrixGroups

namespace Published2.Links.SpineCalculus

open _root_.SpineCalculus.InfinitesimalRigidity Hyperbolic.UpperHalfSpace

/-- **The translations of a cusp.** For every group of isometries of hyperbolic 3-space and every
coordinate, the translations in the group are the official lattice of translations. -/
theorem cuspLattice_eq (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (g : SL(2, ℂ)) :
    cuspLattice Γ g = Published3.Hyperbolic.translationLattice Γ g := by
  have h (l : ℂ) (p : UpperHalfSpace) :
      cuspTranslation g l (g • p) = g • UpperHalfSpace.shift l p :=
    (cuspTranslation_apply g l p).trans
      (congrArg (g • ·) (UpperHalfSpace.ext (by simp [shift]) (by simp [shift])))
  ext l
  refine ⟨fun hl => ⟨_, hl, h l⟩, fun ⟨γ, hγ, hl⟩ => ?_⟩
  have e : cuspTranslation g l = γ := IsometryEquiv.ext fun q => by
    rw [← smul_inv_smul g q, h, hl]
  change cuspTranslation g l ∈ Γ
  rwa [e]

end Published2.Links.SpineCalculus
