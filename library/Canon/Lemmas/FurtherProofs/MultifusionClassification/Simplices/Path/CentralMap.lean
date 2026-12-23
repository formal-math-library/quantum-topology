/-
The functoriality of the squares between points over a braided category.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Simplices.Path.Projections

/-!
# Morphisms over a braided category and squares between points

## Main definitions

* `pathCatMap Φ h`: the action of a morphism that preserves the points on squares.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells GrayWords PathObj

variable {k : Type w} [Field k] {ι : Type} {t i j : ι} {E : Type u₁} [Category.{v₁} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E]
  {X Y : CentralCat.{w, u} k ι E} {p : ∀ i, X.toGrayCat.hom i t} {p' : ∀ i, Y.toGrayCat.hom i t}
  (Φ : X ⟶ Y) (h : ∀ i, Φ.functor.obj i t (p i) = p' i)

/-- The first side of the value of an endomorphism of a unit square. -/
theorem endMap_fst (z : (pathGray X.toGrayCat p).EndUnit i) :
    Hom.fst (((pathGrayMap Φ.functor h).endMap i).obj z) = (Φ.functor.endMap i).obj (Hom.fst z) :=
  (CategoryTheory.Functor.congr_obj
    ((pathGrayMap Φ.functor h).endMap_comp_eq pathGrayFst i) z).symm.trans
    (CategoryTheory.Functor.congr_obj (pathGrayFst.endMap_comp_eq Φ.functor i) z)

/-- The isomorphisms on squares of the compatibility of the central functors. -/
def mapIso (i : ι) (e : E) : ((pathGrayMap Φ.functor h).endMap i).obj
    (((pathCat X p).central.fn i).obj e) ≅ ((pathCat Y p').central.fn i).obj e :=
  homIso (eqToIso (endMap_fst Φ h (centralEnd p i X.central e)) ≪≫ compatIso Φ i e ≪≫
    eqToIso rfl)

/-- The isomorphisms on squares are those of the first sides. -/
theorem mapIso_fst (i : ι) (e : E) : mapFun (pathGrayFst.fn i i) (Cells.cell (mapIso Φ h i e).hom) =
    Cells.cell (compatIso Φ i e).hom :=
  cell_eqToIso_trans (B := Y.toGrayCat.hom i i) _ _ _

/-- Forgetting squares is natural on 2-morphisms. -/
theorem fst_mapFun (c : Cells ((pathGray X.toGrayCat p).hom i j)) :
    mapFun (pathGrayFst.fn i j) (mapFun ((pathGrayMap Φ.functor h).fn i j) c) =
      mapFun (Φ.functor.fn i j) (mapFun (pathGrayFst.fn i j) c) := by
  have e : (mapFun (pathGrayFst.fn i j)).comp (mapFun ((pathGrayMap Φ.functor h).fn i j)) =
      (mapFun (Φ.functor.fn i j)).comp (mapFun (pathGrayFst.fn i j)) := hom_ext fun _ => rfl
  exact DFunLike.congr_fun e c

/-- The action of a morphism that preserves the points on squares. -/
def pathCatMap : pathCat X p ⟶ pathCat Y p' :=
  centralHom (X := pathCat X p) (Y := pathCat Y p') (pathGrayMap Φ.functor h) (mapIso Φ h)
    (fun i e e' a => by
      rw [← cell_endMap, ← Cells.cell_comp, ← Cells.cell_comp]
      refine cell_of_fst rfl rfl HEq.rfl HEq.rfl ?_
      rw [Cells.cell_comp, Cells.cell_comp, cell_endMap, map_mul, map_mul, fst_mapFun, mapIso_fst,
        mapIso_fst]
      exact compatIso_natural Φ i a)
    (fun i => by
      rw [← cell_endMap, ← Cells.cell_comp]
      refine cell_of_fst rfl rfl (heq_of_eq ((pathGrayMap Φ.functor h).endMap_id i)) HEq.rfl ?_
      rw [Cells.cell_comp, cell_endMap, map_mul, fst_mapFun, mapIso_fst]
      exact compatIso_unit Φ i)
    (fun i e e' => by
      rw [← cell_endMap, right_cell, left_cell, ← Cells.cell_comp, ← Cells.cell_comp,
        ← Cells.cell_comp]
      refine cell_of_fst rfl rfl (heq_of_eq ((pathGrayMap Φ.functor h).endMap_comp i _ _))
        HEq.rfl ?_
      rw [Cells.cell_comp, Cells.cell_comp, Cells.cell_comp, cell_endMap, map_mul, map_mul, map_mul,
        fst_mapFun, mapIso_fst, ← right_cell, ← left_cell, right_fst, left_fst, mapIso_fst,
          mapIso_fst]
      refine (compatIso_mul Φ i e e').trans ?_
      exact congrArg (fun f => right f (Cells.cell (compatIso Φ i e).hom) * _ * _)
        (endMap_fst Φ h (centralEnd p i X.central e')).symm)
    (fun e i j x => by
      have e₁ : mapFun ((pathGrayMap Φ.functor h).fn i j)
          (Cells.cell ((pathCat X p).central.halfBraiding e x).hom) *
            tensorLeft (pathGray Y.toGrayCat p') ((pathGrayMap Φ.functor h).obj i j x)
              (Cells.cell (mapIso Φ h j e).hom) =
          Cells.cell ((((pathGrayMap Φ.functor h).fn i j).map x x).map
            ((pathCat X p).central.halfBraiding e x).hom ≫
              eqToHom (CategoryTheory.Functor.congr_obj
                ((pathGrayMap Φ.functor h).actLeft_comp_fn x) _) ≫
              ((pathGray Y.toGrayCat p').actLeft ((pathGrayMap Φ.functor h).obj i j x)).map
                (mapIso Φ h j e).hom) := by
        rw [Cells.cell_comp, Cells.cell_comp, Cells.cell_eqToHom, one_mul, Cells.cell_actLeft,
          mapFun_cell]
      rw [← Cells.cell_actRight, ← Cells.cell_comp]
      refine e₁.trans (cell_of_fst rfl rfl (heq_of_eq (CategoryTheory.Functor.congr_obj
        ((pathGrayMap Φ.functor h).actRight_comp_fn x) _)) HEq.rfl ?_)
      rw [← e₁, Cells.cell_comp, Cells.cell_actRight, map_mul, map_mul, fst_mapFun,
        mapFun_tensorLeft, mapFun_tensorRight, mapIso_fst, mapIso_fst]
      refine (congrArg (fun c => mapFun (Φ.functor.fn i j) c * _)
        (centralHalf_fst X.central e x)).trans ((compatIso_half Φ e (fst x)).trans ?_)
      exact congrArg (_ * ·) (centralHalf_fst Y.central e (value Φ.functor h x)).symm)

end FurtherProofs.MultifusionClassification
