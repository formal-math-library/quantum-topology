import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.FullyFaithfulExact
import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.InfinityCat.FullyFaithfulHo
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AlgebrasFullyFaithful

/-!
# Pullback fully faithful on homotopy categories

Pullback of sheaves is exact, so it is fully faithful as soon as it is so on homotopy categories.
Restriction of sections of algebras is then bijective on morphisms of their homotopy categories.

## Main results

* `LanglandsSpectral.isFullyFaithful_underlyingPullback_of_full_faithful`: from homotopy
  categories to mapping spaces.
* `LanglandsSpectral.bijective_map_algebraRestriction`: on sections of algebras.
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open InfinityCat DerivedGeometry DerivedGeometry.Prestack
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {X Y : Prestack k} (φ : X ⟶ Y)
  [(sheafPullback φ).Full] [(sheafPullback φ).Faithful]

/-- **Pullback of sheaves that is fully faithful on homotopy categories is fully faithful.** -/
theorem isFullyFaithful_underlyingPullback_of_full_faithful :
    InfinityCat.IsFullyFaithful (underlyingPullback φ) := by
  have hY := isStableCategory_qcoh Y
  have hX := isStableCategory_qcoh X
  have := hY.quasicategory
  have := hX.quasicategory
  exact isFullyFaithful_iff.2 fun x y => isHomotopyEquivalence_mapSpaceMap_of_bijective_map hY hX
    (preservesSmallColimits_underlyingPullback_field φ) (fun _ => inferInstance)
    (fun z => ((Functor.FullyFaithful.ofFullyFaithful (sheafPullback φ)).map_bijective
      (HomotopyCategory.mk x) (HomotopyCategory.mk z))) y

/-- **Restriction of sections of algebras along a map with fully faithful pullback of sheaves is
bijective on morphisms of homotopy categories.** -/
theorem bijective_map_algebraRestriction
    (a b : (MarkedPair.sectionsOver (algebraFamilyProj k) (dgPoints.algebra Y)) _⦋0⦌) :
    Function.Bijective fun m : HomotopyCategory.mk
        (V := (truncation 2).obj (MarkedPair.sectionsOver (algebraFamilyProj k)
          (dgPoints.algebra Y))) a ⟶ HomotopyCategory.mk b =>
      (mapHomotopyCategory ((truncation 2).map (MarkedPair.restriction (algebraFamilyProj k)
        (dgPointsMap φ) (dgPointsMap_algebra φ)))).map m := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hp := (isCoCartesianFibration_algebraFamilyProj k).1
  have := MarkedPair.quasicategory_sectionsOver hp (dgPoints.algebra X)
  have := MarkedPair.quasicategory_sectionsOver hp (dgPoints.algebra Y)
  have h := isFullyFaithful_algebraRestriction φ
    (isFullyFaithful_underlyingPullback_of_full_faithful φ)
  have := full_mapHomotopyCategory_of_isFullyFaithful h.toQuasicategory
  have := faithful_mapHomotopyCategory_of_isFullyFaithful h.toQuasicategory
  exact (Functor.FullyFaithful.ofFullyFaithful _).map_bijective _ _

end LanglandsSpectral

end
