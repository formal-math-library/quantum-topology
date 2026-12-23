import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Pinned
import Canon.Published3.HigherCategory.ClassificationDiagram

/-!
# Classification diagrams

The proofs define the simplicial space of the maps from simplices to a simplicial set whose vertices
stay in a given subset, and its maps, a second time. They are the official classification diagrams
and their maps.

## Main results

* `Published3.Links.ClassificationDiagram.pinnedDiagram_eq`;
* `Published3.Links.ClassificationDiagram.pinnedDiagramMap_app`.
-/

universe u

open CategoryTheory

namespace Published3.Links.ClassificationDiagram

variable {S S' : SSet.{u}}

/-- The two simplicial spaces agree. -/
theorem pinnedDiagram_eq (T : S.Subcomplex) :
    Canon.pinnedDiagram T = Published3.classificationDiagram T := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun b c g => ?_
  change (Canon.pinnedDiagram T).map g = 𝟙 _ ≫ (Published3.classificationDiagram T).map g ≫ 𝟙 _
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine (cancel_mono (SSet.Subcomplex.ι _)).1 ?_
  change (Canon.pinnedMaps T _).ι ≫ (MonoidalClosed.pre (SSet.stdSimplex.map g.unop)).app S =
    (Canon.pinnedMaps T _).ι ≫ (MonoidalClosed.pre (SSet.stdSimplex.map g.unop)).app S ≫
      (ihom _).map (𝟙 S)
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- Their maps agree in every degree. -/
theorem pinnedDiagramMap_app {T : S.Subcomplex} {T' : S'.Subcomplex} (F : S ⟶ S')
    (h : T ≤ T'.preimage F) (m : SimplexCategoryᵒᵖ) :
    (Canon.pinnedDiagramMap F h).app m = (Published3.classificationDiagramMap F h).app m := by
  refine (cancel_mono (SSet.Subcomplex.ι _)).1 ?_
  change (Canon.pinnedMaps T _).ι ≫ (ihom _).map F = (Canon.pinnedMaps T _).ι ≫
    (MonoidalClosed.pre (𝟙 (SSet.stdSimplex.obj m.unop))).app S ≫ (ihom _).map F
  rw [MonoidalClosed.pre_id, NatTrans.id_app, Category.id_comp]

end Published3.Links.ClassificationDiagram
