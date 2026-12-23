import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.Whisker
import Canon.Lemmas.HigherFusion.FusionTwo.Module.CompositeModifications

/-!
# The comparisons of whiskered module transformations are modifications

The cells `postComparison` and `preComparison` of a module transformation whiskered by a module
2-functor satisfy the law of a modification.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

open CategoryTheory Bicategory SymBicatComp
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}

/-- The comparison of a transformation followed by a module 2-functor is a modification. -/
theorem postComparison_naturality {F F' : ModuleTwoFunctor A B} (θ : Transformation F F')
    (G : ModuleTwoFunctor B D) {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m') :
    D.actHom f (G.map (F.map x)) ◁ (postComparison θ G c' m').hom ≫
        (pasteNat (D.actNat (idNat f) ((postHom θ.trans G.toPseudofunctor).naturality x))
          (compχNat F' G f x)).hom =
      (pasteNat (compχNat F G f x)
          ((postHom θ.trans G.toPseudofunctor).naturality (A.actHom f x))).hom ≫
        (postComparison θ G c m).hom ▷ G.map (F'.map (A.actHom f x)) := by
  have key : aux2_IsoNat
      (pasteNat (compχNat F G f x)
        (G.toPseudofunctor.mapSquare (θ.trans.naturality (A.actHom f x))))
      (pasteNat (D.actNat (idNat f) (G.toPseudofunctor.mapSquare (θ.trans.naturality x)))
        (compχNat F' G f x))
      (postComparison θ G c m).hom (postComparison θ G c' m').hom := by
    refine aux2_comp (aux2_assoc _ _ _) ?_
    refine aux2_comp (aux2_whiskerLeft _ (aux2_comp
      (aux2_inv (aux2_mapComp G.toPseudofunctor _ _))
      (aux2_comp (aux2_map₂ G.toPseudofunctor
        (θ.comparison_naturality f x : aux2_IsoNat _ _ _ _))
        (aux2_mapComp G.toPseudofunctor _ _)))) ?_
    refine aux2_comp (aux2_inv (aux2_assoc _ _ _)) ?_
    refine aux2_comp (aux2_whiskerRight _ (aux2_inv (χNat_move G f (θ.trans.naturality x)))) ?_
    exact aux2_assoc _ _ _
  exact key

/-- The comparison of a module 2-functor followed by a transformation is a modification. -/
theorem preComparison_naturality (F : ModuleTwoFunctor A B) {G G' : ModuleTwoFunctor B D}
    (θ : Transformation G G') {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m') :
    D.actHom f (G.map (F.map x)) ◁ (preComparison F θ c' m').hom ≫
        (pasteNat (D.actNat (idNat f) ((preHom F.toPseudofunctor θ.trans).naturality x))
          (compχNat F G' f x)).hom =
      (pasteNat (compχNat F G f x)
          ((preHom F.toPseudofunctor θ.trans).naturality (A.actHom f x))).hom ≫
        (preComparison F θ c m).hom ▷ G'.map (F.map (A.actHom f x)) := by
  have key : aux2_IsoNat
      (pasteNat (compχNat F G f x) (θ.trans.naturality (F.map (A.actHom f x))))
      (pasteNat (D.actNat (idNat f) (θ.trans.naturality (F.map x))) (compχNat F G' f x))
      (preComparison F θ c m).hom (preComparison F θ c' m').hom := by
    refine aux2_comp (aux2_assoc _ _ _) ?_
    refine aux2_comp (aux2_whiskerLeft _ (aux2_strongNat θ.trans (F.χNat f x))) ?_
    refine aux2_comp (aux2_inv (aux2_assoc _ _ _)) ?_
    refine aux2_comp (aux2_whiskerRight _
      (θ.comparison_naturality f (F.map x) : aux2_IsoNat _ _ _ _)) ?_
    exact aux2_assoc _ _ _
  exact key

end HigherFusion.ModuleTwoFunctor
