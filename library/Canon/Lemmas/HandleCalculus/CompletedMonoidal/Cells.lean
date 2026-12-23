/-
Cells of the bicategory of Cauchy complete linear categories, from functors and transformations.
-/
import Canon.HandleCalculus.CompletedTensor

/-!
# 1-cells and 2-cells of `TwoVect`

A linear functor between the categories of two objects of `TwoVect k` is a 1-cell
(`CompletedTensor.homMk`), every 1-cell gives a linear functor, and natural isomorphisms give
invertible 2-cells (`CompletedTensor.homIsoMk`).
-/

universe u

open CategoryTheory Bicategory

namespace HandleCalculus.CompletedTensor

variable {k : Type u} [Field k] {C D : TwoVect.{u, u, u + 1} k}

instance linFunctor_additive (F : C ⟶ D) : (linFunctor F).Additive :=
  F.2.choose

instance linFunctor_linear (F : C ⟶ D) : (linFunctor F).Linear k :=
  F.2.choose_spec

/-- The 1-cell of a linear functor. -/
@[reducible]
def homMk (F : Ob C ⥤ Ob D) [F.Additive] [F.Linear k] : C ⟶ D :=
  ⟨InducedBicategory.mkHom F.toCatHom,
    ⟨inferInstanceAs F.Additive, inferInstanceAs (F.Linear k)⟩⟩

/-- The 2-cell of a natural transformation. -/
def homCellMk {F G : C ⟶ D} (α : linFunctor F ⟶ linFunctor G) : F ⟶ G :=
  InducedBicategory.mkHom₂ α.toCatHom₂

/-- The invertible 2-cell of a natural isomorphism. -/
def homIsoMk {F G : C ⟶ D} (e : linFunctor F ≅ linFunctor G) : F ≅ G where
  hom := homCellMk e.hom
  inv := homCellMk e.inv
  hom_inv_id := InducedBicategory.Hom₂.ext (congrArg NatTrans.toCatHom₂ e.hom_inv_id :)
  inv_hom_id := InducedBicategory.Hom₂.ext (congrArg NatTrans.toCatHom₂ e.inv_hom_id :)

/-- Two 2-cells with the same components are equal. -/
theorem cell_eq {F G : C ⟶ D} {η θ : F ⟶ G}
    (h : η.hom.toNatTrans = θ.hom.toNatTrans) : η = θ :=
  InducedBicategory.Hom₂.ext (Cat.Hom₂.ext h)

end HandleCalculus.CompletedTensor
