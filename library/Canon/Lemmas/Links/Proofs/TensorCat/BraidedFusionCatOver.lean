import Canon.CategoryTheory.Monoidal.Fusion.BraidedEquivalenceBicategory
import Canon.CategoryTheory.Monoidal.Fusion.OverSymmetric
import Canon.Lemmas.Links.TensorCategory.FusionCategory
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Published.TensorCategory.FusionOver

/-!
# Braided fusion categories over a symmetric fusion category, with and without chosen duals

Let `E` be a symmetric fusion category. A `CategoryTheory.BraidedFusionCatOver k E` bundles a
braided fusion category, a dual of each object on either side, and an embedding of `E` in the Müger
centre. In `Published.TensorCategory.BraidedFusionCategoryOver k E C` the category `C` is given and
no duals are chosen. The first is a category `C` with the second and a choice of duals.

## Main definitions and results

* `Published.Links.BraidedFusionCatOver.equiv`: the bijection between the bundles and the triples of
  a braided fusion category, an embedding of `E` and a choice of duals. It keeps the objects, the
  morphisms, the linear, monoidal and braided structures and the embedding.
* `Published.Links.BraidedFusionCatOver.forget_surjective`: every braided fusion category over `E`
  comes from a bundle.
-/

universe w v u v₁ u₁

noncomputable section

namespace Published.Links.BraidedFusionCatOver

open CategoryTheory TensorCategory

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E] [Abelian E] [Linear k E]
  [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear k E] [RigidCategory E]
  [IsFusionCategory k E] [SymmetricCategory E]

/-- The braided fusion category of a `CategoryTheory.BraidedFusionCatOver`, with its embedding of
`E` but without the chosen duals. -/
def forget (C : BraidedFusionCatOver.{w, v, u, v₁, u₁} k E) :
    Σ A : BraidedFusionCat.{w, v, u} k, BraidedFusionCategoryOver k E A.carrier :=
  let h := isFusion_of_isFusionCategory k C.carrier
  ⟨{ carrier := C.carrier, braided := C.braided },
    { C.η with isFusion := h, full := C.full, faithful := C.faithful }⟩

/-- A braided fusion category over `E` in the sense of
`Published.TensorCategory.BraidedFusionCategoryOver`, with a choice of duals, as a
`CategoryTheory.BraidedFusionCatOver`. -/
def withDuals (A : BraidedFusionCat.{w, v, u} k) (D : BraidedFusionCategoryOver k E A.carrier)
    (r : RigidCategory A.carrier) : BraidedFusionCatOver.{w, v, u, v₁, u₁} k E :=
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
    isFusion := isFusionCategory_of_isFusion k A.carrier
    braided := A.braided
    η := D.toBraidedCategoryOver
    full := D.full
    faithful := D.faithful }

/-- **The two notions of a braided fusion category over `E` agree up to the choice of duals.** A
`CategoryTheory.BraidedFusionCatOver` is the same as a braided fusion category over `E` in the sense
of `Published.TensorCategory.BraidedFusionCategoryOver` together with a choice of duals. -/
def equiv : BraidedFusionCatOver.{w, v, u, v₁, u₁} k E ≃
    Σ A : Σ A : BraidedFusionCat.{w, v, u} k, BraidedFusionCategoryOver k E A.carrier,
      RigidCategory A.1.carrier where
  toFun C := ⟨forget C, C.rigid⟩
  invFun A := withDuals A.1.1 A.1.2 A.2
  left_inv _ := rfl
  right_inv _ := rfl

section

variable (C : BraidedFusionCatOver.{w, v, u, v₁, u₁} k E)

theorem carrier_equiv : (equiv C).1.1.carrier = C.carrier := rfl

theorem category_equiv : (equiv C).1.1.category = C.str := rfl

theorem preadditive_equiv : (equiv C).1.1.preadditive = C.abelian.toPreadditive := rfl

theorem linear_equiv : (equiv C).1.1.linear = C.linear := rfl

theorem monoidal_equiv : (equiv C).1.1.monoidal = C.monoidal := rfl

theorem braided_equiv : (equiv C).1.1.braided = C.braided := rfl

theorem embedding_equiv : (equiv C).1.2.toBraidedCategoryOver = C.η := rfl

theorem rigid_equiv : (equiv C).2 = C.rigid := rfl

end

/-- Duals can be chosen in every braided fusion category over `E` in the sense of
`Published.TensorCategory.BraidedFusionCategoryOver`. -/
theorem forget_surjective :
    Function.Surjective (forget : BraidedFusionCatOver.{w, v, u, v₁, u₁} k E → _) :=
  fun A => ⟨withDuals A.1 A.2 (TensorCat.IsMultitensor.rigid k).some, rfl⟩

end Published.Links.BraidedFusionCatOver
