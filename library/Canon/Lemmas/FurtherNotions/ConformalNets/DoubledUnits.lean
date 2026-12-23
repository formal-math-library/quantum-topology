/-
The cells of nets with doubled unitors of sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.DicategoryObject
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalTensor
import Canon.Lemmas.FieldTheoryResults.Dicategory.ChangedUnit
import Canon.FieldTheoryResults.ConformalNets.TensorStructure

/-!
# The cells of nets with doubled unitors of sectors

Doubling both unitors of sectors gives another symmetric monoidal category, isomorphic to the given
one through the identity functor, and so another dicategory object with the same functors and cells.
The unitors of spatial tensor products are isometric, so this structure is not one of them.

## Main definitions

* `FurtherNotions.ConformalNets.doubledUnits`: the cells.

## Main results

* `FurtherNotions.ConformalNets.sectorObj_ne_doubledUnits`: the sectors have no spatial tensor products.
-/

open CategoryTheory MonoidalCategory ConformalNet VonNeumannAlgebra FieldTheoryResults FieldTheoryResults.ConformalNets
open FieldTheoryResults.ConcreteTwoCategory (smc changedUnit)
open FieldTheoryResults.ConformalNets.SectorObj (unit unitSpace)
open VonNeumannAlgebra.HilbertTensor

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar
  SectorObj.monoidalCategory SectorObj.symmetricCategory

/-- A multiple of a morphism of sectors. -/
def scaled (z : ℂ) {H K : SectorObj} (f : H ⟶ K) : H ⟶ K :=
  ({ f with
    toCLM := z • f.toCLM
    comm_white := fun J h x => by
      rw [ContinuousLinearMap.smul_comp, f.comm_white, ContinuousLinearMap.comp_smul]
    comm_black := fun J h x => by
      rw [ContinuousLinearMap.smul_comp, f.comm_black, ContinuousLinearMap.comp_smul]
    comm_upper := fun I h x => by
      rw [ContinuousLinearMap.smul_comp, f.comm_upper, ContinuousLinearMap.comp_smul]
    comm_lower := fun I h x => by
      rw [ContinuousLinearMap.smul_comp, f.comm_lower, ContinuousLinearMap.comp_smul] } :
    SectorHom H K)

/-- Multiples of the identity compose to the identity when the factors are inverse. -/
theorem scaled_comp_scaled {z w : ℂ} (h : w * z = 1) (H : SectorObj) :
    scaled z (𝟙 H) ≫ scaled w (𝟙 H) = 𝟙 H :=
  SectorHom.ext rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) <| ContinuousLinearMap.ext fun v => by
    show w • z • v = v
    rw [smul_smul, h, one_smul]

/-- The unit sector multiplied by two. -/
def doubling : unit ≅ unit where
  hom := scaled 2 (𝟙 unit)
  inv := scaled 2⁻¹ (𝟙 unit)
  hom_inv_id := scaled_comp_scaled (by norm_num) unit
  inv_hom_id := scaled_comp_scaled (by norm_num) unit

/-- **The cells of nets with doubled unitors of sectors.** -/
def doubledUnits (C : LawfulChoices) : Dicategory.Transformations smc.{1, 0} :=
  C.transformations.restructure (changedUnit doubling)

/-- They satisfy the axioms of a dicategory object. -/
theorem exists_dicategory_doubledUnits (C : LawfulChoices) :
    ∃ D : Dicategory smc.{1, 0}, D.toTransformations = doubledUnits C :=
  ⟨C.dicategory.restructure (changedUnit doubling), rfl⟩

/-- The removal of the line is isometric. -/
theorem norm_rightUnitor (T : SpatialTensor) (H : SectorObj)
    (v : (T.obj₂ H unit).sector.sector.space) : ‖(T.rightUnitor₂ H).toCLM v‖ = ‖v‖ := by
  have h : v = (T.space₂ H unit).symm
      (tensorVector ((T.rightUnitor₂ H).toCLM v) (unitSpace.symm 1)) :=
    (T.bijective_rightUnitor₂ H).1 (by
      rw [T.rightUnitor_apply₂, LinearIsometryEquiv.apply_symm_apply, one_smul])
  conv_rhs => rw [h]
  rw [LinearIsometryEquiv.norm_map, HilbertTensor.norm_tensorVector, LinearIsometryEquiv.norm_map,
    norm_one, mul_one]

/-- **Sectors with doubled unitors have no spatial tensor products.** -/
theorem sectorObj_ne_doubledUnits (C : LawfulChoices) (T : SpatialTensor) :
    T.sectorObj ≠ (doubledUnits C).C₂ := fun h => by
  have hT : ∀ S : ConcreteTwoCategory.SymMonStr SectorObj, SectorTensor T = S →
      ∀ v, ‖(S.monoidal.rightUnitor unit).hom.toCLM v‖ = ‖v‖ := by
    rintro _ rfl
    exact norm_rightUnitor T unit
  have h2 := hT (changedUnit doubling).str (by injection h) ((SectorObj.space unit unit).symm
    (tensorVector (unitSpace.symm 1) (unitSpace.symm 1)))
  have h3 : ((changedUnit doubling).str.monoidal.rightUnitor unit).hom.toCLM
      ((SectorObj.space unit unit).symm (tensorVector (unitSpace.symm 1) (unitSpace.symm 1))) =
        (2 : ℂ) • unitSpace.symm 1 := by
    show (SectorObj.removal unit).toCLM ((SectorObj.tensorMap (𝟙 unit) (scaled 2 (𝟙 unit))).toCLM
      ((SectorObj.space unit unit).symm (tensorVector (unitSpace.symm 1) (unitSpace.symm 1)))) = _
    rw [SectorObj.tensorMap_apply, SectorObj.removal_apply]
    show unitSpace ((2 : ℂ) • unitSpace.symm 1) • unitSpace.symm (1 : ℂ) = _
    rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  have h4 : ‖(2 : ℂ) • unitSpace.symm (1 : ℂ)‖ = ‖(SectorObj.space unit unit).symm
      (tensorVector (unitSpace.symm (1 : ℂ)) (unitSpace.symm (1 : ℂ)))‖ := h3 ▸ h2
  rw [LinearIsometryEquiv.norm_map, norm_tensorVector, norm_smul, LinearIsometryEquiv.norm_map,
    norm_one, mul_one, mul_one, RCLike.norm_ofNat] at h4
  norm_num at h4

end FurtherNotions.ConformalNets
