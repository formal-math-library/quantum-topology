/-
The diagram of homotopy categories of a symmetric monoidal Segal space.
-/
import Canon.Bridge.Proofs.HigherCat.HomotopyCategory.Monoidal
import Canon.Lemmas.Links3.Proofs.HigherCat.SegalHomotopy

/-!
# The diagram of homotopy categories

For a symmetric monoidal Segal space `A` the proofs form a diagram of categories over Segal's
category from the homotopy categories of the levels of `A`.  It is isomorphic to the diagram of the
official homotopy categories and of the official functors between them.

## Main definitions

* `Published3.Links.HomotopyDiagram.levelIso`: the homotopy categories of a level.
* `Published3.Links.HomotopyDiagram.diagramIso`: the diagrams.

## Main result

* `Published3.Links.HomotopyDiagram.map_comp_levelIso`: the functors of the diagrams.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherCat.Bridge

namespace Published3.Links.HomotopyDiagram

/-- A multi-index with one entry is determined by that entry. -/
private theorem eval_comp_pi' : Pi.eval (fun _ : Fin 1 => SimplexCategory) 0 ⋙
    Functor.pi' (fun j : Fin 1 => if j = 0 then 𝟭 SimplexCategory
      else (Functor.const SimplexCategory).obj ⦋0⦌) = 𝟭 _ := by
  refine Functor.pi_ext _ _ fun j => ?_
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rfl

/-- A 1-uple simplicial space is the simplicial space of its only direction. -/
noncomputable def directionIso (X : NUpleSimplicialSpace.{0} 1) :
    ofSimplicial.obj (Canon.MultiSimplicialSpace.direction X 0 fun _ => ⦋0⦌) ≅ X :=
  Functor.isoWhiskerRight (NatIso.op (eqToIso eval_comp_pi'.symm)) X

/-- The identification of a 1-uple simplicial space with its only direction is natural. -/
theorem directionIso_naturality {X Y : NUpleSimplicialSpace.{0} 1} (f : X ⟶ Y) :
    ofSimplicial.map (Functor.whiskerLeft _ f) ≫ (directionIso Y).hom = (directionIso X).hom ≫ f :=
  NatTrans.ext (funext fun _ => (f.naturality _).symm)

/-- Isomorphic spaces have isomorphic homotopy categories. -/
noncomputable def hoIso {n : ℕ} {X Y : NUpleSimplicialSpace.{0} (n + 1)} (e : X ≅ Y) :
    Cat.of (hoCat X) ≅ Cat.of (hoCat Y) where
  hom := (hoCat.map e.hom).toCatHom
  inv := (hoCat.map e.inv).toCatHom
  hom_inv_id := Cat.ext ((hoCat.map_comp e.hom e.inv).symm.trans
    ((congrArg hoCat.map e.hom_inv_id).trans (hoCat.map_id X)))
  inv_hom_id := Cat.ext ((hoCat.map_comp e.inv e.hom).symm.trans
    ((congrArg hoCat.map e.inv_hom_id).trans (hoCat.map_id Y)))

variable {A : Canon.GammaSpace.{0} 1} (hA : A.IsSymmetricMonoidalNFoldSegalSpace)

/-- The homotopy category of a level of a symmetric monoidal Segal space is the official one. -/
noncomputable def levelIso (m : Canon.SegalGamma) :
    (A.homotopyGammaCategory hA).diagram.obj m ≅
      Cat.of (hoCat ((ofGammaSpace A).obj (fromCanonGamma.obj m))) :=
  SegalHomotopy.homotopyCategoryIso (hA.isSegalSpace_segalSpaces m) ≪≫
    hoIso (directionIso (A.levels.obj m))

/-- The functors of the diagram are the official functors of homotopy categories. -/
theorem map_comp_levelIso {m m' : Canon.SegalGamma} (f : m ⟶ m') :
    (A.homotopyGammaCategory hA).diagram.map f ≫ (levelIso hA m').hom =
      (levelIso hA m).hom ≫
        (hoCat.map ((ofGammaSpace A).map (fromCanonGamma.map f))).toCatHom := by
  have h : (hoCat.map (ofSimplicial.map (A.segalSpaces.map f))).toCatHom ≫
      (hoIso (directionIso (A.levels.obj m'))).hom = (hoIso (directionIso (A.levels.obj m))).hom ≫
        (hoCat.map (A.levels.map f)).toCatHom :=
    Cat.ext ((hoCat.map_comp _ _).symm.trans
      ((congrArg hoCat.map (directionIso_naturality (A.levels.map f))).trans (hoCat.map_comp _ _)))
  rw [show (ofGammaSpace A).map (fromCanonGamma.map f) = A.levels.map f from
    congrArg A.levels.map (toCanonGamma_map_fromCanonGamma f)]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (SegalHomotopy.map_agreement
    (hA.isSegalSpace_segalSpaces m) (hA.isSegalSpace_segalSpaces m') (A.segalSpaces.map f))).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm)))

/-- **The diagram of homotopy categories** of a symmetric monoidal Segal space. -/
noncomputable def diagramIso :
    (A.homotopyGammaCategory hA).diagram ≅ fromCanonGamma ⋙ hoDiagram (ofGammaSpace A) :=
  NatIso.ofComponents (levelIso hA) (map_comp_levelIso hA)

end Published3.Links.HomotopyDiagram
