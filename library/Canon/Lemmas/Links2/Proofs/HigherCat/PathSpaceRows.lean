/-
Mapping path spaces and homotopy fibres of maps of bisimplicial spaces.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.PairModel
import Canon.Lemmas.Links2.Proofs.HigherCat.FibreProductRows
import Canon.Published2.HomotopyFibreProduct.MappingPathMaps

/-!
# Path spaces of maps of bisimplicial spaces

For a map `s : Y ⟶ X` of bisimplicial spaces the proofs form, row by row, the space of paths of `X`
that start at the images of the points of `Y`, and the part of the paths that end at a given point.
Read as diagrams of spaces over pairs of simplices these are the official mapping path space and
the official homotopy fibre.

## Main definitions and results

* `Published2.Links.HigherCat.pathsIso`: the paths are the official mapping path space, with the
  same end points (`pathsIso_hom_endpoint`) and the same starting points (`pathsIso_hom_source`).
* `Published2.Links.HigherCat.diagramPointEquiv`: the points of level `(0, 0)` are the points of
  the diagram of all levels.
* `Published2.Links.HigherCat.fibreIso`: the paths that end at a point are the official homotopy
  fibre, with the same inclusion into all paths (`fibreIso_hom_incl`).
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open Published2.HomotopyFibreProduct

namespace Published2.Links.HigherCat

variable {X Y : SimplicialObject (SimplicialObject SSet.{u})} (s : Y ⟶ X)

/-- The paths of `X` that start at images of points of `Y` are the official mapping path space. -/
noncomputable def pathsIso :
    Functor.uncurry.obj (pairTotal s) ≅ mappingPathSpace (Functor.uncurry.map s) :=
  rowsIso s (𝟙 X)

/-- The end point of a path is the official one. -/
theorem pathsIso_hom_endpoint :
    (pathsIso s).hom ≫ mappingPathSpace.endpoint _ = Functor.uncurry.map (pairProj s) :=
  NatTrans.ext (funext fun _ => Category.id_comp _)

/-- The starting point of a path is the official one. -/
theorem pathsIso_hom_source :
    (pathsIso s).hom ≫ mappingPathSpace.source _ = Functor.uncurry.map (pairFst s) :=
  rowsIso_hom_fst s (𝟙 X)

/-- The points of level `(0, 0)` of a bisimplicial space are the points of the diagram of all its
levels: the degeneracies of a point of level `(0, 0)` are a compatible family, and every compatible
family is of this kind. -/
noncomputable def diagramPointEquiv : levelPoint X 0 ≃
    ((Functor.const (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ)).obj Δ[0] ⟶
      Functor.uncurry.obj X) where
  toFun y := Functor.uncurry.map (pointRows y)
  invFun z := SSet.yonedaEquiv (z.app (op ⦋0⦌, op ⦋0⦌))
  left_inv y := mapPoint_pointRows y
  right_inv z := by
    have key : ∀ w w' : (Functor.const (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ)).obj Δ[0] ⟶
        Functor.uncurry.obj X, w.app (op ⦋0⦌, op ⦋0⦌) = w'.app (op ⦋0⦌, op ⦋0⦌) → w = w' := by
      refine fun w w' h => NatTrans.ext (funext fun p => ?_)
      let φ : (op ⦋0⦌, op ⦋0⦌) ⟶ p :=
        ((SimplexCategory.const p.1.unop ⦋0⦌ 0).op, (SimplexCategory.const p.2.unop ⦋0⦌ 0).op)
      exact (Category.id_comp _).symm.trans ((w.naturality φ).trans ((congrArg (· ≫ _) h).trans
        ((w'.naturality φ).symm.trans (Category.id_comp _))))
    exact key _ _ (SSet.yonedaEquiv.injective (mapPoint_pointRows _))

/-- The paths that end at a point are the official homotopy fibre. -/
noncomputable def fibreIso (y : levelPoint X 0) :
    Functor.uncurry.obj (pairFibre s y) ≅
      homotopyFibre (Functor.uncurry.map s) (diagramPointEquiv y) :=
  rowsIso s (pointRows y ≫ 𝟙 X)

/-- The inclusion of the paths that end at a point into all paths is the official one. -/
theorem fibreIso_hom_incl (y : levelPoint X 0) :
    (fibreIso s y).hom ≫ homotopyFibre.incl _ _ =
      Functor.uncurry.map (pairIncl s y) ≫ (pathsIso s).hom :=
  NatTrans.ext (funext fun _ => (Category.id_comp _).trans (Category.comp_id _).symm)

end Published2.Links.HigherCat
