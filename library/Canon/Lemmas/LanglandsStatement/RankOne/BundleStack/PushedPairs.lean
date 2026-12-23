import Canon.Lemmas.ClassicalLanglands.WeilPairing.FibreLine
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.PushedDiagrams
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.TensorArrows

/-!
# Line bundles and points over tensor products

A line bundle `E` on `X_R` and a point `x` of `X` over `A` have inverse images over `R ⊗ A`.  They
form a diagram of points of `Pic × X`.

## Main definitions

* `LanglandsStatement.pushedPairs D`: the diagram, for a diagram `D` of points of `X`.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry ClassicalLanglands
open DerivedGeometry.ClassicalPrestack

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {J : Type (u + 1)}
  [Category.{u} J] (D : J ⥤ (schemePrestack X).obj)

/-- The tensor products of the algebras of line bundles and of points. -/
abbrev pairAlgebras : (picardPrestack X).obj × J ⥤ CommAlgCat.{u} k :=
  (picardPrestack X).p.prod (D ⋙ (schemePrestack X).p) ⋙ tensor (CommAlgCat.{u} k)

/-- The inverse image of a line bundle over a tensor product. -/
def pushedBundle (d : (picardPrestack X).obj × J) : (picardPrestack X).obj :=
  (⟨(pairAlgebras D).obj d,
    ((picardPoints X).map ((DerivedGeometry.tensorLeft k).app
      (d.1.base, (D.obj d.2).1)).toLoc).toFunctor.obj d.1.fiber⟩ :
        Pseudofunctor.Grothendieck (picardPoints X))

/-- The map of a line bundle to its inverse image. -/
def toPushedBundle (d : (picardPrestack X).obj × J) : d.1 ⟶ pushedBundle D d :=
  show Pseudofunctor.Grothendieck.Hom _ _ from
    { base := (DerivedGeometry.tensorLeft k).app (d.1.base, (D.obj d.2).1)
      fiber := 𝟙 _ }

/-- **The inverse images of line bundles over the tensor products.** -/
def pushedBundles : (picardPrestack X).obj × J ⥤ (picardPrestack X).obj :=
  pushed (CategoryTheory.Prod.fst _ _) (toPushedBundle D) (fun f => (pairAlgebras D).map f)
    (fun f => ((DerivedGeometry.tensorLeft k).naturality
      (((picardPrestack X).p.prod (D ⋙ (schemePrestack X).p)).map f)).symm)
    (fun _ => (pairAlgebras D).map_id _) (fun _ _ => (pairAlgebras D).map_comp _ _)

/-- The line bundles map to their inverse images. -/
def toPushedBundles : CategoryTheory.Prod.fst _ _ ⟶ pushedBundles D :=
  toPushed (CategoryTheory.Prod.fst _ _) (toPushedBundle D) (fun f => (pairAlgebras D).map f)
    (fun f => ((DerivedGeometry.tensorLeft k).naturality
      (((picardPrestack X).p.prod (D ⋙ (schemePrestack X).p)).map f)).symm)
    (fun _ => (pairAlgebras D).map_id _) (fun _ _ => (pairAlgebras D).map_comp _ _)

/-- The inverse image of a point over a tensor product. -/
def pushedPoint (d : (picardPrestack X).obj × J) : (schemePrestack X).obj :=
  Functor.elementsMk _ ((pairAlgebras D).obj d)
    (((Scheme.schemePoints (CommRingCat.of k)).obj X).map ((DerivedGeometry.tensorRight k).app
      (d.1.base, (D.obj d.2).1)) (D.obj d.2).2)

/-- The map of a point to its inverse image. -/
def toPushedPoint (d : (picardPrestack X).obj × J) : D.obj d.2 ⟶ pushedPoint D d :=
  CategoryOfElements.homMk _ _ ((DerivedGeometry.tensorRight k).app (d.1.base, (D.obj d.2).1)) rfl

/-- **The inverse images of points over the tensor products.** -/
def pushedPoints : (picardPrestack X).obj × J ⥤ (schemePrestack X).obj :=
  pushed (CategoryTheory.Prod.snd _ _ ⋙ D) (toPushedPoint D) (fun f => (pairAlgebras D).map f)
    (fun f => ((DerivedGeometry.tensorRight k).naturality
      (((picardPrestack X).p.prod (D ⋙ (schemePrestack X).p)).map f)).symm)
    (fun _ => (pairAlgebras D).map_id _) (fun _ _ => (pairAlgebras D).map_comp _ _)

/-- The points map to their inverse images. -/
def toPushedPoints : CategoryTheory.Prod.snd _ _ ⋙ D ⟶ pushedPoints D :=
  toPushed (CategoryTheory.Prod.snd _ _ ⋙ D) (toPushedPoint D) (fun f => (pairAlgebras D).map f)
    (fun f => ((DerivedGeometry.tensorRight k).naturality
      (((picardPrestack X).p.prod (D ⋙ (schemePrestack X).p)).map f)).symm)
    (fun _ => (pairAlgebras D).map_id _) (fun _ _ => (pairAlgebras D).map_comp _ _)

/-- The inverse images of line bundles lie over the tensor products. -/
theorem pushedBundles_comp : pushedBundles D ⋙ (picardPrestack X).p = pairAlgebras D :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f =>
    (map_pushedMap (V := picardPrestack X) _ _ _ _ f).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The inverse images of points lie over the tensor products. -/
theorem pushedPoints_comp : pushedPoints D ⋙ (schemePrestack X).p = pairAlgebras D :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f =>
    (map_pushedMap (V := schemePrestack X) _ _ _ _ f).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **Line bundles and points over the tensor products**, as points of `Pic × X`. -/
def pushedPairs :
    (picardPrestack X).obj × J ⥤ ((picardPrestack X).prod (schemePrestack X)).obj :=
  prodDiagram (pushedBundles D) (pushedPoints D)
    ((pushedBundles_comp D).trans (pushedPoints_comp D).symm)

end LanglandsStatement

end
