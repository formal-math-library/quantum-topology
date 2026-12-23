import Canon.Bridge.Proofs.TensorCat.Fusion
import Canon.CategoryTheory.Monoidal.Fusion.BraidedEquivalenceBicategory
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Other.Proofs.Category.Fusion.Braided

/-!
# Braided fusion categories with and without chosen duals

`Canon.BraidedFusionCat` bundles a braided fusion category together with a dual of each object on
either side. In `CategoryTheory.BraidedFusionCat` duals exist, and none is chosen. A braided fusion
category in the first sense is one in the second sense with a choice of duals.

## Main definitions and results

* `Published.Links.BraidedFusionCat.equiv`: the bijection between the braided fusion categories in
  the first sense and the pairs of one in the second sense and a choice of duals. It keeps the
  objects, the morphisms and the linear, monoidal and braided structures.
* `Published.Links.BraidedFusionCat.forget_surjective`: every braided fusion category in the second
  sense comes from one in the first.
-/

universe w v u

noncomputable section

namespace Published.Links.BraidedFusionCat

open CategoryTheory

variable {k : Type w} [Field k]

/-- The braided fusion category in the sense of `CategoryTheory.BraidedFusionCat` that is left when
the duals chosen in a `Canon.BraidedFusionCat` are forgotten. -/
def forget (S : Canon.BraidedFusionCat.{w, v, u} k) : BraidedFusionCat.{w, v, u} k where
  carrier := S.carrier
  braided := S.braided
  isFusion := TensorCat.IsFusion.of_otherFusionCategory k S.carrier

/-- A braided fusion category in the sense of `CategoryTheory.BraidedFusionCat` with a choice of
duals, as a `Canon.BraidedFusionCat`. -/
def withDuals (A : BraidedFusionCat.{w, v, u} k) (r : RigidCategory A.carrier) :
    Canon.BraidedFusionCat.{w, v, u} k :=
  let a : Abelian A.carrier := TensorCat.IsLocallyFinite.toAbelian k A.carrier
  let p : MonoidalPreadditive A.carrier := TensorCat.IsMultitensor.monoidalPreadditiveB k
  let l : MonoidalLinear k A.carrier := TensorCat.IsMultitensor.monoidalLinear
  { carrier := A.carrier
    abelian := a
    linear := A.linear
    monoidal := A.monoidal
    monoidalPreadditive := p
    monoidalLinear := l
    rigid := r
    isFusionCategory := TensorCat.IsFusion.toOtherFusionCategory k A.carrier
    braided := A.braided }

/-- **The two notions of a braided fusion category agree up to the choice of duals.** A
`Canon.BraidedFusionCat` is the same as a `CategoryTheory.BraidedFusionCat`, with the same objects,
morphisms, linear structure, tensor product and braiding, together with a choice of duals. -/
def equiv : Canon.BraidedFusionCat.{w, v, u} k ≃
    Σ A : BraidedFusionCat.{w, v, u} k, RigidCategory A.carrier where
  toFun S := ⟨forget S, S.rigid⟩
  invFun A := withDuals A.1 A.2
  left_inv _ := rfl
  right_inv _ := rfl

section

variable (S : Canon.BraidedFusionCat.{w, v, u} k)

theorem carrier_equiv : (equiv S).1.carrier = S.carrier := rfl

theorem category_equiv : (equiv S).1.category = S.category := rfl

theorem preadditive_equiv : (equiv S).1.preadditive = S.abelian.toPreadditive := rfl

theorem linear_equiv : (equiv S).1.linear = S.linear := rfl

theorem monoidal_equiv : (equiv S).1.monoidal = S.monoidal := rfl

theorem braided_equiv : (equiv S).1.braided = S.braided := rfl

theorem rigid_equiv : (equiv S).2 = S.rigid := rfl

end

/-- Duals can be chosen in every braided fusion category in the sense of
`CategoryTheory.BraidedFusionCat`. -/
theorem forget_surjective :
    Function.Surjective (forget : Canon.BraidedFusionCat.{w, v, u} k → BraidedFusionCat k) :=
  fun A => ⟨withDuals A (TensorCat.IsMultitensor.rigid k).some, rfl⟩

end Published.Links.BraidedFusionCat
