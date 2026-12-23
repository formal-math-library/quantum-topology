/-
Resolutions of sectors by relaxed morphisms.
-/
import Canon.Lemmas.ConformalNet.Dual.SectorConjugate
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeCanonical.PairEnds
import Canon.Lemmas.FurtherTheory.ConformalNets.InterchangeMaps

/-!
# Resolutions by relaxed morphisms

A vacuum sector is faithful on the closed complement of the middle third around either defect
point. So a sector is resolved into the vacuum sector of its lower, or of its upper, defect by
morphisms relaxed around the other point.

## Main results

* `FurtherTheory.ConformalNets.exists_resolution_upperRelaxed`,
  `FurtherTheory.ConformalNets.exists_resolution_lowerRelaxed`: the resolutions.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra
open FieldTheoryResults.ConformalNets

noncomputable section

namespace FurtherTheory.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open BiInterval

variable {A B : Net} {D E : BicolouredNet A B}

/-- **A sector is resolved into the vacuum sector below it by maps relaxed around the upper
point.** -/
theorem exists_resolution_upperRelaxed (H : Sector D E) {H₀ : Sector E E} (hH₀ : H₀.IsVacuum)
    (hA : A.IsConformal) (hB : B.IsConformal) (hE : E.IsDefect) :
    ∃ (ι : Type) (T : ι → (H.space →L[ℂ] H₀.space)), IsResolution T ∧
      ∀ i, IsUpperRelaxedMap (DefectIsoOver.id E) H H₀ (T i) := by
  let I := awayFromDefect
  have hI : I.IsUpper := isUpper_awayFromDefect
  have hL : I.reverse.IsLower := isLower_awayFromDefect_reverse
  obtain ⟨j, hj⟩ := exists_conjugation (H := H₀.space)
  have hinj : Function.Injective (H₀.lower I.reverse hL) := fun y y' h => by
    obtain ⟨x, rfl⟩ := BicolouredNet.map_flip_surjective (D := E) I y
    obtain ⟨x', rfl⟩ := BicolouredNet.map_flip_surjective (D := E) I y'
    exact congrArg (E.map I.flip) (injective_upper_of_both (hH₀.turned hj) hA hB hE hI
      ((Sector.turned_upper _ hj I hI x).trans
        ((congrArg (transpose j) h).trans (Sector.turned_upper _ hj I hI x').symm)))
  obtain ⟨ι, T, hT, hTl⟩ := exists_resolution (H.lower _ hL) (H.lower_normal _ hL)
    (H₀.lower _ hL) (H₀.lower_normal _ hL) hinj
  exact ⟨ι, T, hT, hTl⟩

/-- **A sector is resolved into the vacuum sector above it by maps relaxed around the lower
point.** -/
theorem exists_resolution_lowerRelaxed (H : Sector D E) {H₀ : Sector D D} (hH₀ : H₀.IsVacuum)
    (hA : A.IsConformal) (hB : B.IsConformal) (hD : D.IsDefect) :
    ∃ (ι : Type) (T : ι → (H.space →L[ℂ] H₀.space)), IsResolution T ∧
      ∀ i, IsLowerRelaxedMap (DefectIsoOver.id D) H H₀ (T i) :=
  exists_resolution (H.upper _ isUpper_awayFromDefect) (H.upper_normal _ _)
    (H₀.upper _ isUpper_awayFromDefect) (H₀.upper_normal _ _)
    (injective_upper_of_both hH₀ hA hB hD isUpper_awayFromDefect)

end FurtherTheory.ConformalNets

end
