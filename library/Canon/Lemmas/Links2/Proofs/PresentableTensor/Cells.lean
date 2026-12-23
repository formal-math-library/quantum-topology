/-
Tensor categories and bimodule categories in the presentable setting: the structures of the proofs
and the official ones.
-/
import Canon.Bridge.Proofs.PrTensor.Cells
import Canon.Other.Proofs.HigherCategory.BraidedMorita.BimoduleComposition
import Canon.PrTensor.TensorCategory

/-!
# Tensor categories and their bimodule categories in the presentable setting

Let `k` be a field in the universe `u`, and let all categories have objects in `Type (u + 1)` and
morphisms in `Type u`, as in the official definitions.  Then the tensor categories `Canon.TensorCat`
of the proofs are the linear monoidal categories with the official property
`PrTensor.IsTensorCategory`, their bimodule categories `Canon.TensorCatBimodule` are the official
`PrTensor.BimodCatB`, and the regular bimodule categories agree.  All the bijections keep the
underlying categories, tensor products and actions.

## Main definitions and statements

* `Published2.Links.PresentableTensor.tensorCatEquivIsTensorCategory`: tensor categories, against
  the official property.
* `Published2.Links.PresentableTensor.tensorCatEquiv`: the same against the official structure.
* `Published2.Links.PresentableTensor.bimoduleEquiv`: bimodule categories.
* `Published2.Links.PresentableTensor.bimoduleEquiv_regularBimodule`: regular bimodule categories.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Canon.Bridge.PrTensorCells

namespace Published2.Links.PresentableTensor

universe u

variable {k : Type u} [Field k]

/-- A tensor category of the proofs is the same as a tensor category of the official structure
`PrTensor.TensCat`, with the same underlying category and tensor product. -/
def tensorCatEquiv : Canon.TensorCat.{u, u, u + 1} k ≃ PrTensor.TensCat k where
  toFun := tensBack
  invFun := tens
  left_inv _ := rfl
  right_inv _ := rfl

/-- A linear monoidal category with the official property of a tensor category has a tensor product
that is additive, linear and cocontinuous in each variable, in the form used by the official
structure `PrTensor.TensCat`. -/
theorem isPrTensor_of_isTensorCategory {A : Type (u + 1)} [Category.{u} A] [Preadditive A]
    [Linear k A] [MonoidalCategory A] (h : PrTensor.IsTensorCategory k A) :
    PrTensor.IsPrTensor k A := by
  obtain ⟨hA, hl, hr⟩ := h
  have hl : ∀ x : A, PrTensor.IsCocontinuousLinear k (tensorLeft x) := hl
  have hr : ∀ y : A, PrTensor.IsCocontinuousLinear k (tensorRight y) := hr
  have hmp : MonoidalPreadditive A :=
    { whiskerLeft_zero := fun {x y z} => have := (hl x).1; (tensorLeft x).map_zero y z
      zero_whiskerRight := fun {x y z} => have := (hr x).1; (tensorRight x).map_zero y z
      whiskerLeft_add := fun {x y z} f g => have := (hl x).1; (tensorLeft x).map_add
      add_whiskerRight := fun {x y z} f g => have := (hr x).1; (tensorRight x).map_add }
  exact
    { locallyPresentable := hA
      monoidalPreadditiveB := hmp
      monoidalLinear :=
        { whiskerLeft_smul := fun x {y z} a f =>
            have := (hl x).1
            have := (hl x).2.1
            (tensorLeft x).map_smul a f
          smul_whiskerRight := fun a {x y} f z =>
            have := (hr z).1
            have := (hr z).2.1
            (tensorRight z).map_smul a f }
      preservesColimits_tensorLeft := fun x => (hl x).2.2
      preservesColimits_tensorRight := fun y => (hr y).2.2 }

/-- A tensor category of the proofs is the same as a linear monoidal category that is a tensor
category in the official sense, with the same underlying category and tensor product. -/
def tensorCatEquivIsTensorCategory : Canon.TensorCat.{u, u, u + 1} k ≃
    Σ' (A : Type (u + 1)) (_ : Category.{u} A) (_ : Preadditive A) (_ : Linear k A)
      (_ : MonoidalCategory A), PrTensor.IsTensorCategory k A where
  toFun C := ⟨C.carrier, inferInstance, inferInstance, inferInstance, inferInstance,
    C.isLocallyPresentable, (isPrTensor_carrier C).isCocontinuousBilinear_curriedTensor⟩
  invFun := fun ⟨A, _, _, _, _, h⟩ => tens ⟨A, isPrTensor_of_isTensorCategory h⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A bimodule category of the proofs between two tensor categories is the same as an official one,
with the same underlying category, actions and middle associator. -/
def bimoduleEquiv (C D : Canon.TensorCat.{u, u, u + 1} k) :
    Canon.TensorCatBimodule C D ≃ PrTensor.BimodCatB (tensorCatEquiv C) (tensorCatEquiv D) where
  toFun := bimodBack (C := tensorCatEquiv C) (D := tensorCatEquiv D)
  invFun := bimod
  left_inv _ := rfl
  right_inv _ := rfl

/-- The regular bimodule category of a tensor category of the proofs is the official one. -/
theorem bimoduleEquiv_regularBimodule (C : Canon.TensorCat.{u, u, u + 1} k) :
    bimoduleEquiv C C C.regularBimodule = PrTensor.BimodCatB.regular (tensorCatEquiv C) :=
  rfl

end Published2.Links.PresentableTensor
