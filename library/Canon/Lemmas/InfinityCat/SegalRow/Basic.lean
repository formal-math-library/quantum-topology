import Canon.HigherCat.InftyNCat
import Canon.InfinityCat.CatInfty
import Canon.InfinityCat.GammaClassifyingDiagram
import Canon.Lemmas.AdditionalLemmas.SegalCompletion.Completion
import Canon.Lemmas.HigherCat.OneFoldSegal

/-!
# The infinity-category of a complete Segal space

A complete Segal space has a replacement with fibrant restrictions, whose first row is an
infinity-category. In the other direction an infinity-category has a classifying diagram. Both are
functors, and there are natural maps from a complete Segal space and from the classifying diagram of
its infinity-category to a third complete Segal space.

## Main definitions

* `InfinityCat.segalRow`: the infinity-category of a complete Segal space.
* `InfinityCat.classifying`: the classifying diagram as a complete Segal space.
* `InfinityCat.segalHull`, `InfinityCat.toSegalHull`, `InfinityCat.fromSegalRow`: the third complete
  Segal space and the maps to it.
* `InfinityCat.toSegalRow`: the map from an infinity-category to that of its classifying diagram.
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace AdditionalLemmas.SegalCompletion

noncomputable section

namespace InfinityCat

/-- The simplicial space that a 1-uple one is. -/
def simplicialRow : NUpleSimplicialSpace.{u} 1 ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
  (Functor.whiskeringLeft _ _ _).obj (Functor.pi' fun _ : Fin 1 => 𝟭 SimplexCategory).op

/-- The multi-indices of length 1 are the simplices. -/
def singleIndexIso : Pi.eval (fun _ : Fin 1 => SimplexCategory) 0 ⋙
    Functor.pi' (fun _ : Fin 1 => 𝟭 SimplexCategory) ≅ 𝟭 _ :=
  NatIso.ofComponents fun k =>
    { hom := fun i => match i with | 0 => 𝟙 _
      inv := fun i => match i with | 0 => 𝟙 _ }

/-- The simplicial space of a complete Segal space is a complete Segal space. -/
theorem isCompleteSegalSpace_simplicialRow {X : NUpleSimplicialSpace.{u} 1}
    (h : IsCompleteNFoldSegal X) : IsCompleteSegalSpace (simplicialRow.obj X) := by
  have e : HigherCat.sliceFunctor 0 (zeroAfter 0 (zeroIndex 1)) =
      Functor.pi' fun _ : Fin 1 => 𝟭 SimplexCategory :=
    Functor.pi_ext _ _ fun j => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl
  have key := h.2.2 0 (zeroIndex 1)
  rwa [slice, e] at key

/-- The replacement of a complete Segal space is one. -/
theorem isCompleteSegalSpace_replacement {Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}}
    (h : IsCompleteSegalSpace Y) : IsCompleteSegalSpace (replacement.obj Y) :=
  (isCompleteSegalSpace_iff_of_isWeakEquivalence (replacementUnit.app Y)
    (fun _ => isWeakEquivalence_replacementUnit_app_app Y _) h.1.1
      fun _ => (hasFibrantRestrictions_replacement Y).kanComplex _).1 h

/-- The infinity-category of a complete Segal space: the first row of its replacement. -/
def segalRow : InftyNCat.{u} 1 ⥤ CatObj.{u} where
  obj X := (⟨(replacement.obj (simplicialRow.obj X.obj)).flip.obj (op ⦋0⦌), quasicategory_flip_obj
    (hasFibrantRestrictions_replacement _) (isCompleteSegalSpace_replacement
      (isCompleteSegalSpace_simplicialRow X.property)).1 _⟩ : SSet.QCat.{u})
  map f := firstRowMap (replacement.map (simplicialRow.map f.hom))
  map_id X := congrArg (fun g => firstRowMap g) (replacement.map_id (simplicialRow.obj X.obj))
  map_comp f g := congrArg (fun g => firstRowMap g)
    (replacement.map_comp (simplicialRow.map f.hom) (simplicialRow.map g.hom))

/-- The classifying diagram of an infinity-category, as a complete Segal space. -/
def classifying : CatObj.{u} ⥤ InftyNCat.{u} 1 :=
  ObjectProperty.lift _ ({ obj := CatObj.carrier, map := fun f => f } ⋙ classifyingSegalSpace)
    fun X => (isCompleteNFoldSegal_ofSimplicial_iff (classifyingDiagram X.carrier)).2
      (AdditionalLemmas.InfinityTwo.isCompleteSegalSpace_classifyingDiagram _)

/-- The complete Segal space of the spaces of simplices of all rows. -/
def segalHull : InftyNCat.{u} 1 ⥤ InftyNCat.{u} 1 :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ simplicialRow ⋙ replacement ⋙ coreDiagonal ⋙
    replacement ⋙ ofSimplicial) fun X => (isCompleteNFoldSegal_ofSimplicial_iff _).2
      (isCompleteSegalSpace_replacement_coreDiagonal (hasFibrantRestrictions_replacement _)
        (isCompleteSegalSpace_replacement (isCompleteSegalSpace_simplicialRow X.property)).1).1

/-- The classifying diagrams of the first rows map to the diagonals, naturally. -/
def fromFirstRow : (flipFunctor _ _ _ ⋙ (evaluation _ _).obj (op ⦋0⦌)) ⋙
    classifyingFunctor.{u} ⟶ coreDiagonal where
  app := fromClassifyingDiagram
  naturality _ _ φ := NatTrans.ext (funext fun k => toDiag.naturality ((cores.map φ).app k))

/-- A simplicial space maps to the replacement of the diagonals of its replacement, naturally. -/
def toDiagonalReplacement : 𝟭 (SimplexCategoryᵒᵖ ⥤ SSet.{u}) ⟶
    replacement ⋙ coreDiagonal ⋙ replacement :=
  replacementUnit ≫ Functor.whiskerLeft replacement
    (toCoreDiagonal ≫ Functor.whiskerLeft coreDiagonal replacementUnit)

/-- A complete Segal space maps to the spaces of simplices of all rows. -/
def toSegalHull : 𝟭 _ ⟶ segalHull.{u} where
  app X := ObjectProperty.homMk (Functor.whiskerRight (NatTrans.op singleIndexIso.hom) X.obj ≫
    ofSimplicial.map (toDiagonalReplacement.app (simplicialRow.obj X.obj)))
  naturality X Y f := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun K => by
    have h := NatTrans.congr_app (toDiagonalReplacement.naturality (simplicialRow.map f.hom))
      (op (K.unop 0))
    refine (f.hom.naturality_assoc (singleIndexIso.hom.app K.unop).op _).symm.trans ?_
    exact (congrArg (X.obj.map (singleIndexIso.hom.app K.unop).op ≫ ·) h).trans
      (Category.assoc _ _ _).symm))

/-- The classifying diagram of the first row maps to the spaces of simplices of all rows. -/
def fromSegalRow : segalRow ⋙ classifying ⟶ segalHull.{u} where
  app X := ObjectProperty.homMk (ofSimplicial.map
    ((fromFirstRow ≫ Functor.whiskerLeft coreDiagonal replacementUnit).app
      (replacement.obj (simplicialRow.obj X.obj))))
  naturality _ _ f := ObjectProperty.hom_ext _ (congrArg (fun g => ofSimplicial.map g)
    ((fromFirstRow ≫ Functor.whiskerLeft coreDiagonal replacementUnit).naturality
      (replacement.map (simplicialRow.map f.hom))))

/-- The simplices of an infinity-category are the points of its classifying diagram. -/
def toPoints (X : CatObj.{u}) :
    X.carrier ⟶ (simplicialRow.obj (classifying.obj X).obj).flip.obj (op ⦋0⦌) :=
  firstRowMap (toCoreDiagonal.app (X.carrier ⋙ SimplicialObject.const _))

/-- The points of the classifying diagram are natural. -/
theorem toPoints_naturality {X Y : CatObj.{u}} (f : X ⟶ Y) :
    (show X.carrier ⟶ Y.carrier from f) ≫ toPoints Y =
      toPoints X ≫ firstRowMap (simplicialRow.map (classifying.map f).hom) :=
  congrArg (fun φ => firstRowMap φ) (toCoreDiagonal.naturality (Functor.whiskerRight
    (show X.carrier ⟶ Y.carrier from f) (SimplicialObject.const _)))

/-- An infinity-category maps to the infinity-category of its classifying diagram. -/
def toSegalRow : 𝟭 CatObj.{u} ⟶ classifying ⋙ segalRow where
  app X := show X.carrier ⟶ (segalRow.obj (classifying.obj X)).carrier from
    toPoints X ≫ firstRowMap (replacementUnit.app (simplicialRow.obj (classifying.obj X).obj))
  naturality X Y f := by
    let g := simplicialRow.map (classifying.map f).hom
    let r (X : CatObj.{u}) := firstRowMap (replacementUnit.app
      (simplicialRow.obj (classifying.obj X).obj))
    have h : firstRowMap g ≫ r Y = r X ≫ firstRowMap (replacement.map g) :=
      congrArg (fun φ => firstRowMap φ) (replacementUnit.naturality g)
    exact (congrArg (· ≫ r Y) (toPoints_naturality f)).trans ((Category.assoc _ _ _).trans
      ((congrArg (toPoints X ≫ ·) h).trans (Category.assoc (toPoints X) (r X) _).symm))

end InfinityCat

end
