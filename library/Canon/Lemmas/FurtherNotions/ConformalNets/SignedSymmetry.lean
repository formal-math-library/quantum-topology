/-
Nets, defects and sectors with signs in the symmetry of sectors.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.SignedBraiding
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Base
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalTensor
import Canon.FieldTheoryResults.ConformalNets.TensorStructure

/-!
# Signs in the symmetry of sectors

With signs in the braiding of sectors, as for super vector spaces, upper and lower defects are still
symmetric monoidal functors. But this structure is not the one of tensor products of sectors: on an
odd line the braiding is `-1`.

## Main definitions

* `FurtherNotions.ConformalNets.signedCells`: nets, defects and sectors with this symmetry.

## Main results

* `FurtherNotions.ConformalNets.sectorObj_ne`: it belongs to no tensor products.
-/

open CategoryTheory MonoidalCategory ConformalNet VonNeumannAlgebra FieldTheoryResults FieldTheoryResults.ConformalNets
open FieldTheoryResults.ConformalNets.SectorObj (upperFunctor lowerFunctor)

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

section Cells

/-- The signed symmetry of the chosen tensor products. -/
abbrev chosenSymmetry : @SymmetricCategory SectorObj _ SectorObj.monoidalCategory :=
  signedSymmetry spatialTensor

attribute [local instance] SectorObj.monoidalCategory chosenSymmetry FiniteNet.monoidalCategory
  FiniteNet.symmetricCategory DefectObj.monoidalCategory DefectObj.symmetricCategory
  DefectObj.srcBraided DefectObj.tgtBraided

/-- The upper defect respects the signed braiding. -/
abbrev signedUpper : upperFunctor.Braided where
  toMonoidal := SectorObj.upperBraided.toMonoidal
  braided H K := (Category.id_comp _).trans ((upper_signedBraiding spatialTensor H K).trans
    (Category.comp_id _).symm)

/-- The lower defect respects the signed braiding. -/
abbrev signedLower : lowerFunctor.Braided where
  toMonoidal := SectorObj.lowerBraided.toMonoidal
  braided H K := (Category.id_comp _).trans ((lower_signedBraiding spatialTensor H K).trans
    (Category.comp_id _).symm)

attribute [local instance] signedUpper signedLower

/-- **Nets, defects and sectors with signs in the symmetry of sectors.** -/
def signedCells : Dicategory.Cells ConcreteTwoCategory.smc.{1, 0} where
  C₀ := netCells.C₀
  C₁ := netCells.C₁
  C₂ := ⟨SectorObj, ⟨SectorObj.monoidalCategory, chosenSymmetry⟩⟩
  s₀ := netCells.s₀
  t₀ := netCells.t₀
  s₁ := ⟨upperFunctor, signedUpper⟩
  t₁ := ⟨lowerFunctor, signedLower⟩
  target_source := ConcreteTwoCategory.hom_eq_of_sigma <| sigma_braided_ext
    (J := lowerFunctor ⋙ DefectObj.srcFunctor) (K := upperFunctor ⋙ DefectObj.srcFunctor)
    (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
    ((Category.comp_id _).trans rfl) fun _ _ => (Category.comp_id _).trans rfl
  target_target := ConcreteTwoCategory.hom_eq_of_sigma <| sigma_braided_ext
    (J := lowerFunctor ⋙ DefectObj.tgtFunctor) (K := upperFunctor ⋙ DefectObj.tgtFunctor)
    (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
    ((Category.comp_id _).trans rfl) fun _ _ => (Category.comp_id _).trans rfl
  isIso₀ := netCells.isIso₀
  isIso₁ := netCells.isIso₁
  fibration₁ := netCells.fibration₁
  fibration₂ := netCells.fibration₂

end Cells

/-- **No tensor products of sectors give the signed braiding.** -/
theorem sectorObj_ne (T : SpatialTensor) : T.sectorObj ≠ signedCells.C₂ := fun h => by
  have hT : ∀ S : ConcreteTwoCategory.SymMonStr SectorObj, SectorTensor T = S →
      (S.symmetric.braiding lineSector lineSector).hom.toCLM = ContinuousLinearMap.id ℂ _ := by
    rintro _ rfl
    exact braiding_lineSector T
  exact signedBraiding_lineSector_ne spatialTensor
    (hT ⟨SectorObj.monoidalCategory, chosenSymmetry⟩ (by injection h))

end FurtherNotions.ConformalNets
