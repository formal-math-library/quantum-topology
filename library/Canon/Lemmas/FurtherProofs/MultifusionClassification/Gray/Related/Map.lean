/-
The functoriality of the linear Gray category of pairs.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Related.Hom

/-!
# Morphisms of relations and the linear Gray categories of pairs

## Main definitions

* `Related.Hom.grayMap Φ`: the strict functor of the linear Gray categories of pairs.
* `Related.Hom.catMap Φ`: this functor over the central functors.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells GrayRelation

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {i j : ι}

namespace Related.Hom

variable {A B : Related.{w, u} k ι E} (Φ : Hom A B)

/-- The strict functor of the linear Gray categories of pairs. -/
abbrev grayMap : A.rel.gray ⟶ B.rel.gray := Φ.toMap.gray

/-- The first member of the value of a pair of endomorphisms of units. -/
theorem endMap_fst (z : A.rel.gray.EndUnit i) :
    PairPredicates.Hom.fst ((Φ.grayMap.endMap i).obj z) =
      (Φ.left.functor.endMap i).obj (PairPredicates.Hom.fst z) :=
  (CategoryTheory.Functor.congr_obj (Φ.grayMap.endMap_comp_eq B.rel.fstFunctor i) z).symm.trans
    (CategoryTheory.Functor.congr_obj (A.rel.fstFunctor.endMap_comp_eq Φ.left.functor i) z)

/-- The comparisons with the central functors. -/
def valueIso (i : ι) (e : E) :
    (Φ.grayMap.endMap i).obj ((A.cat.central.fn i).obj e) ≅ (B.cat.central.fn i).obj e :=
  homIso (eqToIso (Φ.endMap_fst (A.value i e)) ≪≫ compatIso Φ.left i e ≪≫ eqToIso rfl)

/-- The first members of the comparisons with the central functors. -/
theorem valueIso_fst (i : ι) (e : E) :
    Cells.mapFun (B.rel.fstFunctor.fn i i) (Cells.cell (Φ.valueIso i e).hom) =
      Cells.cell (compatIso Φ.left i e).hom :=
  cell_eqToIso_trans (B := B.left.toGrayCat.hom i i) _ _ _

/-- The first members of the values of 2-morphisms. -/
theorem fst_mapFun (c : Cells (A.rel.gray.hom i j)) :
    Cells.mapFun (B.rel.fstFunctor.fn i j) (Cells.mapFun (Φ.grayMap.fn i j) c) =
      Cells.mapFun (Φ.left.functor.fn i j) (Cells.mapFun (A.rel.fstFunctor.fn i j) c) := by
  have e : (Cells.mapFun (B.rel.fstFunctor.fn i j)).comp (Cells.mapFun (Φ.grayMap.fn i j)) =
      (Cells.mapFun (Φ.left.functor.fn i j)).comp (Cells.mapFun (A.rel.fstFunctor.fn i j)) :=
    hom_ext fun _ => rfl
  exact DFunLike.congr_fun e c

/-- The morphism of the linear Gray categories of pairs with their central functors. -/
def catMap : A.cat ⟶ B.cat :=
  centralHom (X := A.cat) (Y := B.cat) Φ.grayMap Φ.valueIso
    (fun i e e' a => by
      rw [← cell_endMap, ← Cells.cell_comp, ← Cells.cell_comp]
      refine cell_of_fst rfl rfl HEq.rfl HEq.rfl ?_
      rw [Cells.cell_comp, Cells.cell_comp, cell_endMap, map_mul, map_mul, fst_mapFun, valueIso_fst,
        valueIso_fst]
      exact compatIso_natural Φ.left i a)
    (fun i => by
      rw [← cell_endMap, ← Cells.cell_comp]
      refine cell_of_fst rfl rfl (heq_of_eq (Φ.grayMap.endMap_id i)) HEq.rfl ?_
      rw [Cells.cell_comp, cell_endMap, map_mul, fst_mapFun, valueIso_fst]
      exact compatIso_unit Φ.left i)
    (fun i e e' => by
      rw [← cell_endMap, right_cell, left_cell, ← Cells.cell_comp, ← Cells.cell_comp,
        ← Cells.cell_comp]
      refine cell_of_fst rfl rfl (heq_of_eq (Φ.grayMap.endMap_comp i _ _)) HEq.rfl ?_
      rw [Cells.cell_comp, Cells.cell_comp, Cells.cell_comp, cell_endMap, map_mul, map_mul,
        map_mul, fst_mapFun, valueIso_fst, ← right_cell, ← left_cell, right_fst, left_fst,
        valueIso_fst, valueIso_fst]
      refine (compatIso_mul Φ.left i e e').trans ?_
      exact congrArg (fun f => Cells.right f (Cells.cell (compatIso Φ.left i e).hom) * _ * _)
        (Φ.endMap_fst (A.value i e')).symm)
    (fun e i j a => by
      have e₁ : Cells.mapFun (Φ.grayMap.fn i j) (Cells.cell (A.cat.central.halfBraiding e a).hom) *
            tensorLeft B.rel.gray (Φ.grayMap.obj i j a) (Cells.cell (Φ.valueIso j e).hom) =
          Cells.cell (((Φ.grayMap.fn i j).map a a).map (A.cat.central.halfBraiding e a).hom ≫
              eqToHom (CategoryTheory.Functor.congr_obj (Φ.grayMap.actLeft_comp_fn a) _) ≫
              (B.rel.gray.actLeft (Φ.grayMap.obj i j a)).map (Φ.valueIso j e).hom) := by
        rw [Cells.cell_comp, Cells.cell_comp, Cells.cell_eqToHom, one_mul, Cells.cell_actLeft,
          mapFun_cell]
      rw [← Cells.cell_actRight, ← Cells.cell_comp]
      refine e₁.trans (cell_of_fst rfl rfl (heq_of_eq (CategoryTheory.Functor.congr_obj
        (Φ.grayMap.actRight_comp_fn a) _)) HEq.rfl ?_)
      rw [← e₁, Cells.cell_comp, Cells.cell_actRight, map_mul, map_mul, fst_mapFun,
        mapFun_tensorLeft, mapFun_tensorRight, valueIso_fst, valueIso_fst]
      refine (congrArg (fun c => Cells.mapFun (Φ.left.functor.fn i j) c * _)
        (A.half_fst e a)).trans ((compatIso_half Φ.left e (PairPredicates.Obj.fst a)).trans ?_)
      exact congrArg (_ * ·) (B.half_fst e (Φ.toMap.mapObj a)).symm)

end Related.Hom

end FurtherProofs.MultifusionClassification
