/-
The Hopf monoid of a QUE algebra.
-/
import Canon.Lemmas.Quantization.BimonQUE
import Canon.Lemmas.StandardForms.LieQuantization.Limit
import Mathlib.CategoryTheory.Monoidal.Hopf_

/-!
# The Hopf monoid of a QUE algebra

A quantized universal enveloping algebra, given by the coefficients of its structure maps, is a Hopf
monoid in the symmetric monoidal category of modules and series of linear maps.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.queHopfObj`: the Hopf monoid.
-/

noncomputable section

universe u v

open CategoryTheory MonoidalCategory
open FormalHom (SeriesModule const comp_assoc const_comp_const rTensor_const lTensor_const)
open FormalHom.SeriesModule (envObj lidEquiv ridEquiv series_tensorHom series_tensorμ)
open FormalLinearMap (seriesComp seriesTensor seriesConst seriesTensor_id id_seriesTensor
  seriesComp_eq_comp seriesConst_eq_const seriesComp_assoc seriesConst_seriesComp_seriesConst)
open scoped TensorProduct

namespace FurtherTheorems.EtingofKazhdan

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g] (A : QUEAlgebra k g)

/-- The unit of a QUE algebra, as a morphism out of the unit object. -/
def queOne : 𝟙_ (SeriesModule.{u, v} k) ⟶ envObj k g :=
  ⟨seriesComp A.unit (seriesConst (ULift.moduleEquiv : ULift.{v} k ≃ₗ[k] k).toLinearMap)⟩

/-- The counit of a QUE algebra, as a morphism to the unit object. -/
def queCounit : envObj k g ⟶ 𝟙_ (SeriesModule.{u, v} k) :=
  ⟨seriesComp (seriesConst (ULift.moduleEquiv : ULift.{v} k ≃ₗ[k] k).symm.toLinearMap) A.counit⟩

/-- The multiplication of a QUE algebra, as a morphism. -/
def queMul : envObj k g ⊗ envObj k g ⟶ envObj k g :=
  ⟨A.mul⟩

/-- The comultiplication of a QUE algebra, as a morphism. -/
def queComul : envObj k g ⟶ envObj k g ⊗ envObj k g :=
  ⟨A.comul⟩

/-- The antipode of a QUE algebra, as a morphism. -/
def queAntipode : envObj k g ⟶ envObj k g :=
  ⟨A.antipode⟩

/-- The comultiplication is unital. -/
theorem queOne_comul :
    queOne A ≫ queComul A = (λ_ (𝟙_ (SeriesModule.{u, v} k))).inv ≫ (queOne A ⊗ₘ queOne A) := by
  refine SeriesModule.hom_ext ?_
  rw [SeriesModule.series_comp, SeriesModule.series_comp, series_tensorHom]
  change seriesComp A.comul (seriesComp A.unit _) =
    seriesComp (seriesTensor (seriesComp A.unit _) (seriesComp A.unit _))
      (const (lidEquiv.{u, v} (k := k) (ULift.{v} k)).symm.toLinearMap)
  rw [← seriesComp_assoc, A.comul_unit, ← seriesConst_eq_const,
    ← FormalLinearMap.seriesTensor_comp_seriesTensor, FormalLinearMap.seriesTensor_seriesConst,
    seriesComp_assoc, seriesComp_assoc, seriesConst_seriesComp_seriesConst,
    seriesConst_seriesComp_seriesConst]
  exact congrArg (seriesComp _) (congrArg seriesConst (LinearMap.ext fun c => rfl))

/-- The counit is multiplicative. -/
theorem mul_queCounit : queMul A ≫ queCounit A =
    (queCounit A ⊗ₘ queCounit A) ≫ (λ_ (𝟙_ (SeriesModule.{u, v} k))).hom := by
  refine SeriesModule.hom_ext ?_
  rw [SeriesModule.series_comp, SeriesModule.series_comp, series_tensorHom]
  change seriesComp (seriesComp _ A.counit) A.mul =
    seriesComp (const (lidEquiv.{u, v} (k := k) (ULift.{v} k)).toLinearMap)
      (seriesTensor (seriesComp _ A.counit) (seriesComp _ A.counit))
  rw [seriesComp_assoc, A.counit_mul, ← seriesConst_eq_const,
    ← FormalLinearMap.seriesTensor_comp_seriesTensor, FormalLinearMap.seriesTensor_seriesConst,
    ← seriesComp_assoc, ← seriesComp_assoc, seriesConst_seriesComp_seriesConst,
    seriesConst_seriesComp_seriesConst]
  exact congrArg (seriesComp · _) (congrArg seriesConst (TensorProduct.ext' fun a b => rfl))

/-- The counit is unital. -/
theorem queOne_counit : queOne A ≫ queCounit A = 𝟙 (𝟙_ (SeriesModule.{u, v} k)) := by
  refine SeriesModule.hom_ext ?_
  change seriesComp (seriesComp _ A.counit) (seriesComp A.unit _) = const LinearMap.id
  rw [seriesComp_assoc, ← seriesComp_assoc A.counit, A.counit_unit, FormalLinearMap.id_seriesComp,
    seriesConst_seriesComp_seriesConst, ← seriesConst_eq_const]
  exact congrArg seriesConst (LinearMap.ext fun c => rfl)

/-- The unit after the counit. -/
theorem series_queCounit_queOne :
    (queCounit A ≫ queOne A).series = seriesComp A.unit A.counit := by
  change seriesComp (seriesComp A.unit _) (seriesComp _ A.counit) = _
  rw [seriesComp_assoc, ← seriesComp_assoc (seriesConst _), seriesConst_seriesComp_seriesConst]
  exact congrArg (seriesComp _) (FormalLinearMap.id_seriesComp _)

/-- The Hopf monoid of a QUE algebra. -/
@[instance_reducible]
def queHopfObj : HopfObj (envObj k g) where
  one := queOne A
  mul := queMul A
  counit := queCounit A
  comul := queComul A
  antipode := queAntipode A
  one_mul := by
    have h := A.unit_mul
    rw [seriesTensor_id, seriesConst_eq_const] at h
    refine SeriesModule.hom_ext ?_
    change FormalHom.comp A.mul (FormalHom.rTensor _ (FormalHom.comp A.unit _)) = _
    rw [FormalHom.rTensor_comp, seriesConst_eq_const, rTensor_const, ← comp_assoc]
    refine (congrArg (FormalHom.comp · _) h).trans ((const_comp_const _ _).trans ?_)
    exact congrArg const (TensorProduct.ext' fun c x => rfl)
  mul_one := by
    have h := A.mul_unit
    rw [id_seriesTensor, seriesConst_eq_const] at h
    refine SeriesModule.hom_ext ?_
    change FormalHom.comp A.mul (FormalHom.lTensor _ (FormalHom.comp A.unit _)) = _
    rw [FormalHom.lTensor_comp, seriesConst_eq_const, lTensor_const, ← comp_assoc]
    refine (congrArg (FormalHom.comp · _) h).trans ((const_comp_const _ _).trans ?_)
    exact congrArg const (TensorProduct.ext' fun x c => rfl)
  mul_assoc := by
    have h := A.mul_assoc
    rw [seriesTensor_id, id_seriesTensor, seriesConst_eq_const] at h
    exact SeriesModule.hom_ext (h.trans (comp_assoc _ _ _).symm)
  counit_comul := by
    have h := A.counit_comul
    rw [seriesTensor_id, seriesConst_eq_const] at h
    refine SeriesModule.hom_ext ?_
    change FormalHom.comp (FormalHom.rTensor _ (FormalHom.comp _ A.counit)) A.comul = _
    rw [FormalHom.rTensor_comp, seriesConst_eq_const, rTensor_const, comp_assoc]
    refine (congrArg (FormalHom.comp _) h).trans ((const_comp_const _ _).trans ?_)
    exact congrArg const (LinearMap.ext fun x => rfl)
  comul_counit := by
    have h := A.comul_counit
    rw [id_seriesTensor, seriesConst_eq_const] at h
    refine SeriesModule.hom_ext ?_
    change FormalHom.comp (FormalHom.lTensor _ (FormalHom.comp _ A.counit)) A.comul = _
    rw [FormalHom.lTensor_comp, seriesConst_eq_const, lTensor_const, comp_assoc]
    refine (congrArg (FormalHom.comp _) h).trans ((const_comp_const _ _).trans ?_)
    exact congrArg const (LinearMap.ext fun x => rfl)
  comul_assoc := by
    have h := A.coassoc
    rw [seriesTensor_id, id_seriesTensor, seriesConst_eq_const] at h
    exact SeriesModule.hom_ext (h.symm.trans (comp_assoc _ _ _).symm)
  mul_comul := by
    have h := A.comul_mul
    rw [seriesConst_eq_const] at h
    refine SeriesModule.hom_ext (h.trans ?_)
    simp only [SeriesModule.series_comp, series_tensorHom, series_tensorμ, seriesComp_eq_comp]
    exact (comp_assoc _ _ _).symm
  one_comul := queOne_comul A
  mul_counit := mul_queCounit A
  one_counit := queOne_counit A
  antipode_left := by
    have h := A.antipode_left
    rw [seriesTensor_id, ← series_queCounit_queOne] at h
    exact SeriesModule.hom_ext ((comp_assoc _ _ _).trans h)
  antipode_right := by
    have h := A.antipode_right
    rw [id_seriesTensor, ← series_queCounit_queOne] at h
    exact SeriesModule.hom_ext ((comp_assoc _ _ _).trans h)

end FurtherTheorems.EtingofKazhdan
