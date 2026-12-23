/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointedObjects
import Canon.Published3.HigherCat.ChangeOfObjects

/-!
# Change of objects in a diagram

The proofs change the objects of a diagram of (n+1)-uple simplicial spaces along a natural map.  At
each index of the diagram this is the official change of objects.

## Main results

* `Published3.Links.ChangeOfObjects.repointed_obj`: the value at an index.
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat BraidedDualizability.FramedPart

namespace Published3.Links.ChangeOfObjects

variable {n : ℕ} {J : Type w} [Category.{v} J]

/-- The uncurried levels of a diagram at a fixed index are those of its value. -/
theorem uncurry_map_id (F : J ⥤ SimplicialObject (NUpleSimplicialSpace.{u} n)) (j : J)
    {a a' : SimplexCategoryᵒᵖ} (φ : a ⟶ a') {k k' : (Fin n → SimplexCategory)ᵒᵖ} (ψ : k ⟶ k') :
    (Functor.uncurry.obj (Functor.uncurry.obj F)).map (Prod.mkHom (Prod.mkHom (𝟙 j) φ) ψ) =
      (Functor.uncurry.obj (F.obj j)).map (Prod.mkHom φ ψ) := by
  simp

/-- Equal maps of cospans induce equal maps of homotopy fibre products. -/
theorem hoPullback_map_congr {X Y Z X' Y' Z' : SSet.{u}} {f : X ⟶ Z} {f' : X' ⟶ Z'} {i : Y ⟶ Z}
    {i' : Y' ⟶ Z'} {a a' : X ⟶ X'} {b b' : Y ⟶ Y'} {c c' : Z ⟶ Z'} (ha : a = a') (hb : b = b')
    (hc : c = c') (h₁ h₁' h₂ h₂') :
    hoPullback.map (f := f) (f' := f') (g := i) (g' := i') a b c h₁ h₂ =
      hoPullback.map a' b' c' h₁' h₂' := by
  subst ha hb hc
  rfl

variable (A : J ⥤ NUpleSimplicialSpace.{u} (n + 1)) {Q : J ⥤ SSet.{u}}
  (g : Q ⟶ A ⋙ objectSpace n) (j : J)

/-- The images of the new objects are the same. -/
theorem markMap_app : (markMap A g).app j = degenerateImages (A.obj j)
    (g.app j ≫ (A.obj j).map (relabelFirst n (zeroIndex (n + 1))).op) := by
  refine NatTrans.ext (funext fun k => ?_)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (g.app j ≫ ·) (Eq.trans ?_ ((A.obj j).map_comp _ _))
  refine congrArg (fun t => (A.obj j).map (Quiver.Hom.op t)) (funext fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
  · exact Subsingleton.elim (α := k.unop i ⟶ ⦋0⦌) _ _

/-- The value at an index `j` of the change of objects of a diagram `A` along `g` is the change of
objects of the value of `A` along the value of `g`. -/
theorem repointed_obj : (repointed A g).obj j = changeOfObjects (A.obj j)
    (g.app j ≫ (A.obj j).map (relabelFirst n (zeroIndex (n + 1))).op) := by
  let P (m : (Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj (Q.obj j) ⟶ (A.obj j).curry _⦋0⦌) :=
    hoPullbackFunctor (Functor.uncurry.map ((vertexMaps n).app (A.obj j).curry))
      (Functor.uncurry.map ((vertexPowers n).map m))
  refine Eq.trans (b := (joinFirst n).obj (Functor.curry.obj (P ((markMap A g).app j)))) ?_
    (congrArg (fun m => (joinFirst n).obj (Functor.curry.obj (P m))) (markMap_app A g j))
  have h {a a' : SimplexCategoryᵒᵖ} (φ : a ⟶ a') {k k' : (Fin n → SimplexCategory)ᵒᵖ}
      (ψ : k ⟶ k') :
      (hoPullbackFunctor (vertexLegs A) (markLegs A g)).map (Prod.mkHom (Prod.mkHom (𝟙 j) φ) ψ) =
        (P ((markMap A g).app j)).map (Prod.mkHom φ ψ) := by
    refine hoPullback_map_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact uncurry_map_id _ _ _ _
    · exact uncurry_map_id _ _ _ _
    · exact uncurry_map_id _ _ _ _
    · exact ((vertexLegs A).naturality _).symm
    · exact ((Functor.uncurry.map ((vertexMaps n).app (A.obj j).curry)).naturality _).symm
    · exact ((markLegs A g).naturality _).symm
    · exact ((Functor.uncurry.map ((vertexPowers n).map ((markMap A g).app j))).naturality _).symm
  refine CategoryTheory.Functor.ext (fun K => rfl) fun K K' Φ => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact congrArg₂ (· ≫ ·) (h _ _) (h _ _)

end Published3.Links.ChangeOfObjects
