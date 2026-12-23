/-
The category of finite matrices is a modular category.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.GroupDatum
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.Lemmas.SemisimpleAbelian.Indecomposable
import Canon.Lemmas.TensorCat.Premodular
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.Lemmas.TensorCat.VecFusion
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The finite matrices form a modular category

The category of finite complex matrices, in which the orbifold data of finite groups live, is
equivalent to that of finite-dimensional vector spaces.  With the exchange of factors and the
trivial twist it is a modular category of dimension `1`.

## Main definitions

* `FurtherTheory.matrixFunctor K`: matrices as linear maps between spaces of functions.

## Main results

* `FurtherTheory.isFusion_hMat`: the finite matrices form a fusion category.
* `FurtherTheory.isModular_hMat`, `FurtherTheory.premodularDim_hMat`: it is modular, of
  dimension `1`.
* `FurtherTheory.endScalar_ribbonTrace_hMat`: the trace is the sum of the diagonal.
-/

noncomputable section

namespace FurtherTheory

open CategoryTheory MonoidalCategory Limits SLnSkein DefectTQFT.RelationModel

universe u

section Vector

variable (K : Type u) [Field K]

/-- A finite set of indices as the space of functions on it, a matrix as a linear map. -/
def matrixFunctor : RMat K ⥤ FGModuleCat K where
  obj X := FGModuleCat.of K (X.ι → K)
  map f := FGModuleCat.ofHom (Matrix.toLinearMapRight' f)
  map_id X := by
    ext : 1
    exact Matrix.toLinearMapRight'_one
  map_comp f g := by
    ext : 1
    exact Matrix.toLinearMapRight'_mul _ _

instance faithful_matrixFunctor : (matrixFunctor K).Faithful where
  map_injective h := Matrix.toLinearMapRight'.injective (congrArg (fun f => f.hom.hom) h)

instance full_matrixFunctor : (matrixFunctor K).Full where
  map_surjective f := ⟨Matrix.toLinearMapRight'.symm f.hom.hom, by
    ext : 1
    exact Matrix.toLinearMapRight'.apply_symm_apply _⟩

instance essSurj_matrixFunctor : (matrixFunctor K).EssSurj where
  mem_essImage V := ⟨⟨Fin (Module.finrank K V)⟩,
    ⟨(LinearEquiv.toFGModuleCatIso (Module.finBasis K V).equivFun).symm⟩⟩

instance isEquivalence_matrixFunctor : (matrixFunctor K).IsEquivalence where

instance isIdempotentComplete_rMat : IsIdempotentComplete (RMat K) :=
  (Idempotents.isIdempotentComplete_iff_of_equivalence
    (matrixFunctor K).asEquivalence).2 inferInstance

instance hasFiniteBiproducts_rMat : HasFiniteBiproducts (RMat K) :=
  have : HasFiniteProducts (RMat K) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (matrixFunctor K)⟩
  HasFiniteBiproducts.of_hasFiniteProducts

variable {K} in
/-- Every matrix has a generalised inverse. -/
theorem exists_comp_comp_eq {X Y : RMat K} (f : X ⟶ Y) : ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  have := TensorCat.fgModuleCat_isFusion (k := K)
  obtain ⟨g, hg⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple K ((matrixFunctor K).map f)
  exact ⟨(matrixFunctor K).preimage g, (matrixFunctor K).map_injective (by simpa using hg)⟩

end Vector

attribute [local instance] braided rightRigid

/-- The row of ones into an object. -/
def onesRow (X : HMat) : 𝟙_ HMat ⟶ X := fun _ _ => 1

/-- The row of ones into an object that is not zero is not zero. -/
theorem onesRow_ne_zero {X : HMat} (hX : 𝟙 X ≠ 0) : onesRow X ≠ 0 := fun h => hX (by
  ext i j
  exact absurd (congrFun (congrFun h PUnit.unit) i) one_ne_zero)

/-- The finite matrices form a fusion category. -/
instance isFusion_hMat : TensorCat.IsFusion ℂ HMat := by
  refine SemisimpleAbelian.isFusion_of_regular ℂ exists_comp_comp_eq
    (fun X Y => inferInstanceAs (Module.Finite ℂ (Matrix X.ι Y.ι ℂ))) (fun _ : Unit => 𝟙_ HMat)
    (fun A hA => ⟨(), onesRow A, onesRow_ne_zero hA⟩)
    ⟨BraidedCategory.rigidCategoryOfRightRigidCategory⟩ inferInstance inferInstance
    ⟨fun a b h => ?_, fun f => ⟨f PUnit.unit PUnit.unit, ?_⟩⟩
  · rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h
    have := congrFun (congrFun h PUnit.unit) PUnit.unit
    change a * (1 : Matrix PUnit PUnit ℂ) _ _ = b * (1 : Matrix PUnit PUnit ℂ) _ _ at this
    simpa using this
  · rw [Algebra.algebraMap_eq_smul_one]
    refine RMat.hom_ext fun i j => ?_
    change f PUnit.unit PUnit.unit * (1 : Matrix PUnit PUnit ℂ) PUnit.unit PUnit.unit = _
    rw [Matrix.one_apply_eq, mul_one]
    rfl

/-- Every simple finite matrix object is isomorphic to the unit. -/
theorem nonempty_iso_unit_hMat (X : HMat) [Simple X] : Nonempty (X ≅ 𝟙_ HMat) := by
  have : Simple (𝟙_ HMat) := TensorCat.IsFusion.simple_unit ℂ HMat
  have := TensorCat.IsLocallyFinite.hasKernels ℂ HMat
  have := isIso_of_hom_simple (onesRow_ne_zero (id_nonzero X))
  exact ⟨(asIso (onesRow X)).symm⟩

/-- There is one class of simple objects. -/
theorem subsingleton_simpleClass_hMat : Subsingleton (TensorCat.SimpleClass HMat) :=
  ⟨fun a b => TensorCat.SimpleClass.eq_of_nonempty_out_iso
    ⟨(nonempty_iso_unit_hMat a.out).some ≪≫ (nonempty_iso_unit_hMat b.out).some.symm⟩⟩

/-- The finite matrices form a modular category. -/
theorem isModular_hMat : TensorCat.IsModular ℂ (Iso.refl (𝟭 HMat)) := by
  classical
  have := subsingleton_simpleClass_hMat
  let _ := Fintype.ofFinite (TensorCat.SimpleClass HMat)
  refine ⟨⟨isFusion_hMat, isRibbon_refl⟩, inferInstance,
    Matrix.nondegenerate_of_det_ne_zero ?_⟩
  rw [Matrix.det_eq_elem_of_subsingleton _ (TensorCat.SimpleClass.unit ℂ HMat),
    TensorCat.sMatrix_unit_left, TensorCat.ribbonScalarDim_unit_out ℂ _ isRibbon_refl.1]
  exact one_ne_zero

/-- Their dimension is `1`. -/
theorem premodularDim_hMat : TensorCat.premodularDim ℂ (Iso.refl (𝟭 HMat)) = 1 := by
  have : Simple (𝟙_ HMat) := TensorCat.IsFusion.simple_unit ℂ HMat
  rw [TensorCat.IsPremodular.premodularDim_eq isModular_hMat.1,
    TensorCat.premodularDimAux_eq_sum_of_complete ℂ (fun _ : Unit => 𝟙_ HMat) (fun _ _ _ => rfl)
      fun X _ => ⟨(), nonempty_iso_unit_hMat X⟩]
  simp [isRibbon_refl.1.ribbonScalarDim_unit ℂ (id_nonzero (𝟙_ HMat))]

/-- Exchanging the factors does not change the pairing of equal indices. -/
theorem braiding_evaluation_hMat (X : HMat) :
    (β_ X X).hom ≫ ε_ X (Xᘁ : HMat) = ε_ X (Xᘁ : HMat) := by
  ext ⟨a, b⟩ ⟨⟩
  change (RMat.perm (X := X ⊗ X) (Y := X ⊗ X) Prod.swap ≫ cap X) (a, b) PUnit.unit =
    cap X (a, b) PUnit.unit
  rw [RMat.perm_comp_apply]
  simp [cap, eq_comm]

/-- The Drinfeld morphism of the finite matrices is the identity. -/
theorem drinfeldMorphism_hMat (X : HMat) : TensorCat.drinfeldMorphism X = 𝟙 X := by
  unfold TensorCat.drinfeldMorphism
  rw [← comp_whiskerRight_assoc]
  erw [braiding_evaluation_hMat X]
  rw [Iso.inv_comp_eq, Category.comp_id]
  have h := congrArg (· ≫ (λ_ (Xᘁ : HMat)).hom) (ExactPairing.coevaluation_evaluation X (Xᘁ))
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
  exact h

/-- The trace of a matrix is the sum of its diagonal. -/
theorem ribbonTrace_hMat {X : HMat} (f : X ⟶ X) :
    TensorCat.ribbonTrace (Iso.refl (𝟭 HMat)) f = (∑ i, f i i) • 𝟙 (𝟙_ HMat) := by
  have h : TensorCat.ribbonTrace (Iso.refl (𝟭 HMat)) f = cup X ≫ f ▷ X ≫ cap X := by
    change η_ X (Xᘁ : HMat) ≫ (f ≫ 𝟙 X ≫ TensorCat.drinfeldMorphism X) ▷ X ≫ _ = _
    rw [drinfeldMorphism_hMat]
    erw [Category.comp_id, Category.comp_id]
    rfl
  rw [h]
  refine RMat.hom_ext fun i j => ?_
  rw [RMat.comp_apply, RMat.sum_tensorObj]
  simp only [RMat.whiskerRight_comp_apply, cup, cap]
  rw [RMat.smul_apply, RMat.id_apply, if_pos (Subsingleton.elim (α := PUnit) i j)]
  simp

/-- The scalar of the trace of a matrix is the sum of its diagonal. -/
theorem endScalar_ribbonTrace_hMat {X : HMat} (f : X ⟶ X) :
    TensorCat.endScalar ℂ (TensorCat.ribbonTrace (Iso.refl (𝟭 HMat)) f) = ∑ i, f i i := by
  have : Simple (𝟙_ HMat) := TensorCat.IsFusion.simple_unit ℂ HMat
  rw [ribbonTrace_hMat]
  exact TensorCat.endScalar_smul_id ℂ (id_nonzero _) _

end FurtherTheory
