/-
Right exact tensor products on some monoidal categories.
-/
import Canon.Lemmas.PrOperad.ModuleCat
import Canon.Lemmas.TensorCat.RigidBilinear
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.Lemmas.TensorCat.ZeroMonoidal
import Canon.Lemmas.TensorCat.Dual.VectTensorator
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

/-!
# Right exact tensor products

* `TensorCat.hasFiniteColimits_of_isLocallyFinite`: a locally finite category has finite
  colimits.
* `TensorCat.isRightExactBilinear_curriedTensor_of_equivalence`: a right exact bilinear tensor
  product passes along monoidal linear equivalences.
* `TensorCat.isRightExactBilinear_curriedTensor_modules`,
  `TensorCat.isRightExactBilinear_curriedTensor_zeroCat`,
  `TensorCat.isRightExactBilinear_curriedTensor_arrows`: all vector spaces, the zero category and
  the arrows of finite-dimensional vector spaces with the pointwise product.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat

variable (k : Type w) [Field k]

/-- A locally finite category has all finite colimits. -/
theorem hasFiniteColimits_of_isLocallyFinite (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [h : IsLocallyFinite k C] : HasFiniteColimits C := by
  obtain ⟨a, -⟩ := h.abelian
  infer_instance

variable {k} in
/-- A right exact bilinear tensor product passes along monoidal linear equivalences. -/
theorem isRightExactBilinear_curriedTensor_of_equivalence {B B' : Type u} [Category.{v} B]
    [Preadditive B] [Linear k B] [MonoidalCategory B] [Category.{v} B'] [Preadditive B']
    [Linear k B'] [MonoidalCategory B'] (e : B' ⥤ B) [e.IsEquivalence] [e.Monoidal] [e.Additive]
    [e.Linear k] (h : IsRightExactBilinear k (curriedTensor B)) :
    IsRightExactBilinear k (curriedTensor B') := by
  have he : IsRightExactLinear k e.asEquivalence.functor :=
    ⟨(inferInstance : e.Additive), (inferInstance : e.Linear k),
      (inferInstance : PreservesFiniteColimits e)⟩
  have he' := IsRightExactLinear.inverse e.asEquivalence he
  refine ⟨fun X => ?_, fun Y => ?_⟩
  · refine IsRightExactLinear.of_iso (F := e ⋙ tensorLeft (e.obj X) ⋙ e.asEquivalence.inverse) ?_
      (he.comp ((h.1 (e.obj X)).comp he'))
    exact Functor.isoWhiskerRight (Functor.Monoidal.commTensorLeft e X) e.asEquivalence.inverse ≪≫
      Functor.isoWhiskerLeft (tensorLeft X) e.asEquivalence.unitIso.symm
  · refine IsRightExactLinear.of_iso (F := e ⋙ tensorRight (e.obj Y) ⋙ e.asEquivalence.inverse) ?_
      (he.comp ((h.2 (e.obj Y)).comp he'))
    exact Functor.isoWhiskerRight (Functor.Monoidal.commTensorRight e Y) e.asEquivalence.inverse ≪≫
      Functor.isoWhiskerLeft (tensorRight Y) e.asEquivalence.unitIso.symm

/-- The tensor product of all vector spaces is right exact in each variable. -/
theorem isRightExactBilinear_curriedTensor_modules (K : Type u) [Field K] :
    IsRightExactBilinear K (curriedTensor (ModuleCat.{u} K)) := by
  refine ⟨fun X => ?_, fun Y => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := PrTensor.additive_linear_preservesColimits_curriedTensor_obj K X
    exact ⟨h₁, h₂, inferInstance⟩
  · obtain ⟨h₁, h₂, h₃⟩ := PrTensor.additive_linear_preservesColimits_curriedTensor_flip_obj K Y
    exact ⟨h₁, h₂, inferInstance⟩

/-- The tensor product of the zero category is right exact in each variable. -/
theorem isRightExactBilinear_curriedTensor_zeroCat :
    IsRightExactBilinear k (curriedTensor ZeroCat.{v, u}) :=
  isRightExactBilinear_curriedTensor_of_rigid k _ ⟨inferInstance⟩

/-- The pointwise tensor product of arrows of finite-dimensional vector spaces is right exact in
each variable. -/
theorem isRightExactBilinear_curriedTensor_arrows (K : Type u) [Field K] :
    IsRightExactBilinear K (curriedTensor (ComposableArrows (FGModuleCat.{u} K) 1)) := by
  have hV := isRightExactBilinear_curriedTensor_fgModuleCat K
  refine ⟨fun X => ⟨⟨by intros; apply NatTrans.ext; funext i; simp; rfl⟩,
      ⟨by intros; apply NatTrans.ext; funext i; simp; rfl⟩, ?_⟩,
    fun Y => ⟨⟨by intros; apply NatTrans.ext; funext i; simp; rfl⟩,
      ⟨by intros; apply NatTrans.ext; funext i; simp; rfl⟩, ?_⟩⟩
  · refine PreservesFiniteColimits.mk fun J _ _ => preservesColimitsOfShape_of_evaluation _ J
      fun i => ?_
    have h₁ : PreservesFiniteColimits (tensorLeft (X.obj i)) := (hV.1 (X.obj i)).2.2
    have h₂ : PreservesColimitsOfShape J (tensorLeft (X.obj i)) := h₁.preservesFiniteColimits J
    exact preservesColimitsOfShape_of_natIso
      (NatIso.ofComponents (fun _ => Iso.refl _)
        (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) :
        (evaluation _ _).obj i ⋙ tensorLeft (X.obj i) ≅
          (curriedTensor _).obj X ⋙ (evaluation _ (FGModuleCat.{u} K)).obj i)
  · refine PreservesFiniteColimits.mk fun J _ _ => preservesColimitsOfShape_of_evaluation _ J
      fun i => ?_
    have h₁ : PreservesFiniteColimits (tensorRight (Y.obj i)) := (hV.2 (Y.obj i)).2.2
    have h₂ : PreservesColimitsOfShape J (tensorRight (Y.obj i)) := h₁.preservesFiniteColimits J
    exact preservesColimitsOfShape_of_natIso
      (NatIso.ofComponents (fun _ => Iso.refl _)
        (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) :
        (evaluation _ _).obj i ⋙ tensorRight (Y.obj i) ≅
          (curriedTensor _).flip.obj Y ⋙ (evaluation _ (FGModuleCat.{u} K)).obj i)

end TensorCat

end
