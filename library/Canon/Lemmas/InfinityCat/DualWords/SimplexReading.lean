import Canon.Lemmas.InfinityCat.DualWords.CellReading
import Canon.Lemmas.InfinityCat.DualWords.SimplexEvaluation
import Canon.Lemmas.InfinityCat.DualWords.TwoVariables
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.ArrowClasses
import Canon.Lemmas.Supplements.PresentableMorita.Duals.SegalFamily

/-!
# The homotopy category of a monoidal infinity-category, read from simplices

A reading of the simplices of a simplicial infinity-category `X` in `A` gives a functor of two
variables to the homotopy category of `A`, for each level of `X`.

## Main definitions

* `Supplements.SimplexEvaluation.twoVariables`: the functor of two variables.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open HigherCat InfinityCat InfinityCat.HomotopyAction InfinityCat.DualWords
open AdditionalLemmas.SegalCompletion (classifyingFunctor)

noncomputable section

namespace Supplements

section Nerve

variable {D D' : Type u} [Category.{0} D] [Category.{0} D']

/-- The functor from a category to the homotopy category of its nerve. -/
def toNerveHo (D : Type u) [Category.{0} D] :
    D ⥤ ((truncation 2).obj (nerve D)).HomotopyCategory where
  obj d := HomotopyCategory.mk (nerveEquiv.symm d)
  map f := HomotopyCategory.homMk (nerve.edgeMk f).toTruncated
  map_id d := by
    rw [nerve.edgeMk_id]
    exact HomotopyCategory.homMk_id _
  map_comp f g := (HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.toTruncated
    (Edge.CompStruct.mk (ComposableArrows.mk₂ f g) (nerve.δ₂_mk₂_eq f g) (nerve.δ₀_mk₂_eq f g)
      (nerve.δ₁_mk₂_eq f g)))).symm

/-- It is natural. -/
theorem toNerveHo_comp (F : D ⥤ D') : toNerveHo D ⋙ toBaseHo (nerveMap F) = F ⋙ toNerveHo D' := by
  refine CategoryTheory.Functor.ext
    (fun d => congrArg (HomotopyCategory.mk (V := (truncation 2).obj (nerve D')))
      (show (nerveMap F).app (op ⦋0⦌) (nerveEquiv.symm d) = nerveEquiv.symm (F.obj d) from
        ComposableArrows.ext₀ rfl)) fun d d' f => ?_
  obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 (HomotopyCategory.congr_arrowMk_homMk
    ((nerve.edgeMk f).map (nerveMap F)).toTruncated (nerve.edgeMk (F.map f)).toTruncated
    (nerveMap_app_mk₁ F f))
  exact h

end Nerve

section Products

variable (K L : SSet.{u}) {K' L' : SSet.{u}}

/-- The functor from a product of homotopy categories to the homotopy category of the product. -/
def prodHo : ((truncation 2).obj K).HomotopyCategory × ((truncation 2).obj L).HomotopyCategory ⥤
    ((truncation 2).obj (K ⊗ L)).HomotopyCategory :=
  HomotopyCategory.BinaryProduct.inverse ((truncation 2).obj K) ((truncation 2).obj L)

variable {K} in
/-- It is natural in the first variable. -/
theorem prodHo_left (f : K ⟶ K') :
    (toBaseHo f).prod (𝟭 _) ⋙ prodHo K' L = prodHo K L ⋙ toBaseHo (f ▷ L) :=
  HomotopyCategory.BinaryProduct.mapHomotopyCategory_prod_id_comp_inverse
    ((truncation 2).obj L) ((truncation 2).map f)

variable {L} in
/-- It is natural in the second variable. -/
theorem prodHo_right (g : L ⟶ L') :
    (𝟭 _).prod (toBaseHo g) ⋙ prodHo K L' = prodHo K L ⋙ toBaseHo (K ◁ g) :=
  HomotopyCategory.BinaryProduct.id_prod_mapHomotopyCategory_comp_inverse
    ((truncation 2).obj K) ((truncation 2).map g)

/-- The second variable. -/
theorem prodHo_snd : prodHo K L ⋙ toBaseHo (snd K L) = CategoryTheory.Prod.snd _ _ :=
  HomotopyCategory.BinaryProduct.inverse_comp_mapHomotopyCategory_snd
    ((truncation 2).obj K) ((truncation 2).obj L)

end Products

namespace SimplexEvaluation

variable {X : SimplicialObject SSet.{u}} {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1}
  (E : SimplexEvaluation X p)

omit E in
/-- The objects under `[k]`, over `Δᵒᵖ`. -/
def underProj (k : SimplexCategoryᵒᵖ) :
    nerve (Under (simplexPoints.{u}.obj k)) ⟶ NDelta.{u} 1 :=
  nerveMap (Under.forget (simplexPoints.{u}.obj k))

/-- The functor of two variables that reads the simplices of dimension `k`. -/
def twoVariables (k : SimplexCategoryᵒᵖ) :
    ((truncation 2).obj (X.obj k)).HomotopyCategory × Under (simplexPoints.{u}.obj k) ⥤
      ((truncation 2).obj A).HomotopyCategory :=
  (𝟭 _).prod (toNerveHo _) ⋙ prodHo (X.obj k) (nerve (Under (simplexPoints.{u}.obj k))) ⋙
    toBaseHo (E.map k)

/-- It is compatible with the maps of simplices. -/
theorem twoVariables_comp {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) :
    (toBaseHo (X.map θ)).prod (𝟭 _) ⋙ E.twoVariables l =
      (𝟭 _).prod (Under.map (simplexPoints.map θ)) ⋙ E.twoVariables k :=
  prod_comp_eq (prodHo_left _ (X.map θ))
    (prodHo_right (X.obj k) (nerveMap (Under.map (simplexPoints.{u}.map θ))))
    (by rw [← toBaseHo_comp, ← toBaseHo_comp, E.map_naturality]) (toNerveHo_comp _)

omit E in
/-- The objects under `[k]`, over `Δᵒᵖ`, on homotopy categories. -/
theorem toNerveHo_base (k : SimplexCategoryᵒᵖ) :
    toNerveHo _ ⋙ baseFunctor (underProj.{u} k) = Under.forget _ := by
  refine CategoryTheory.Functor.ext (fun d => rfl) fun d d' f => ?_
  have : (baseFunctor (underProj.{u} k)).IsHomLift ((Under.forget _).map f)
      ((toNerveHo _).map f) := isHomLift_homMk (D := (DeltaN.{u} 1)ᵒᵖ)
    (show nerve (Under (simplexPoints.{u}.obj k)) ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from underProj.{u} k)
    (nerve.edgeMk f) ((Under.forget _).map f) (nerveMap_app_mk₁ (Under.forget _) f)
  obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1
    (arrowMk_eq_of_isHomLift (baseFunctor (underProj.{u} k)) ((Under.forget _).map f)
      ((toNerveHo _).map f))
  exact h

/-- It lies over the second variable. -/
theorem twoVariables_base (k : SimplexCategoryᵒᵖ) : E.twoVariables k ⋙ baseFunctor p =
    CategoryTheory.Prod.snd _ _ ⋙ Under.forget _ := by
  have h : E.map k ≫ p = snd _ _ ≫ underProj.{u} k := E.map_proj k
  exact prod_comp_base (by rw [toBaseHo_comp_baseFunctor, h, ← toBaseHo_comp_baseFunctor])
    (prodHo_snd _ _) (toNerveHo_base k)

end SimplexEvaluation

end Supplements

end
