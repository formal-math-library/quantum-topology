/-
Restriction of bimodule categories of `Alg₁(Cat_k)` and of their composites along right exact
monoidal functors.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Composite
import Canon.Lemmas.TensorCat.Dual.AveragingRestrict
import Canon.Published3.TensorCat.RestrictBimodule

/-!
# Restricted bimodule categories

Right exact monoidal functors `J : A ⥤ C` and `K : B ⥤ D` turn a bimodule category over `C` and `D`
into one over `A` and `B`.  The balanced functor of a composite of bimodule categories remains one
when the tensor categories are restricted.  It need not be universal any more.

* `HigherFusion.BimodCatC.restrict`: the restriction of a 1-morphism of `Alg₁(Cat_k)`.
* `HigherFusion.BimodCatC.Composite.restrictFunctor`: the balanced functor of a composite.
* `HigherFusion.BimodCatC.Composite.isBimoduleBalanced_restrictFunctor`: it commutes with the outer
  actions.
-/

open CategoryTheory MonoidalCategory TensorCat

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe w

namespace HigherFusion.BimodCatC

variable {k : Type w} [Field k]

section

variable {A B C D : TensorCatC k} {J : A.carrier ⥤ C.carrier} [J.Monoidal]
  (hJ : IsRightExactLinear k J) {K : B.carrier ⥤ D.carrier} [K.Monoidal]
  (hK : IsRightExactLinear k K)

attribute [local instance] endofunctorMonoidalCategory in
/-- A 1-morphism `P : D → C` of `Alg₁(Cat_k)`, restricted along right exact monoidal functors
`J : A ⥤ C` and `K : B ⥤ D`. -/
def restrict (P : BimodCatC k D C) : BimodCatC k B A where
  carrier := P.carrier
  leftAction := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
    (J ⋙ MonoidalLeftAction.curriedActionMop C.carrier P.carrier)
  rightAction := MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
    (K ⋙ MonoidalRightAction.curriedAction D.carrier P.carrier)
  bimodule :=
    letI := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
      (J ⋙ MonoidalLeftAction.curriedActionMop C.carrier P.carrier)
    letI := MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
      (K ⋙ MonoidalRightAction.curriedAction D.carrier P.carrier)
    { middleAssocIso a m b := BimoduleCategory.middleAssocIso (J.obj a) m (K.obj b)
      middleAssocIso_hom_naturality f g h := by
        have e := BimoduleCategory.middleAssocIso_hom_naturality (J.map f) g (K.map h)
        simp only [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] at e
        exact e
      pentagon_left a a' m b :=
        (congrArg (· ≫ _) (MonoidalRightAction.comp_actionHomLeft ..)).trans <|
          (Category.assoc ..).trans <| (congrArg (_ ≫ ·)
            (BimoduleCategory.pentagon_left (J.obj a) (J.obj a') m (K.obj b))).trans <|
          (Category.assoc ..).symm.trans <| (congrArg (· ≫ _)
            (BimoduleCategory.actionHomLeft_middleAssocIso_hom (δ J a a') m (K.obj b))).trans
              (Category.assoc ..)
      pentagon_right a m b b' :=
        (congrArg (_ ≫ ·) (MonoidalLeftAction.actionHomRight_comp ..)).trans <|
          (Category.assoc ..).symm.trans <| (congrArg (· ≫ _) (Eq.symm
            (BimoduleCategory.actionHomRight_middleAssocIso_hom (J.obj a) m (δ K b b')))).trans <|
          (Category.assoc ..).trans <| (congrArg (_ ≫ ·)
            (BimoduleCategory.pentagon_right (J.obj a) m (K.obj b) (K.obj b'))).trans
              (Category.assoc ..).symm
      triangle_left m b :=
        (Category.assoc ..).symm.trans <| (congrArg (· ≫ _) (Eq.symm
            (BimoduleCategory.actionHomLeft_middleAssocIso_hom (η J) m (K.obj b)))).trans <|
          (Category.assoc ..).trans <| (congrArg (_ ≫ ·)
            (BimoduleCategory.triangle_left m (K.obj b))).trans
              (MonoidalRightAction.comp_actionHomLeft ..).symm
      triangle_right a m :=
        (congrArg (_ ≫ ·) (MonoidalLeftAction.actionHomRight_comp ..)).trans <|
          (Category.assoc ..).symm.trans <| (congrArg (· ≫ _) (Eq.symm
            (BimoduleCategory.actionHomRight_middleAssocIso_hom (J.obj a) m (η K)))).trans <|
          (Category.assoc ..).trans <| congrArg (_ ≫ ·)
            (BimoduleCategory.triangle_right (J.obj a) m) }
  leftAction_bilinear :=
    ⟨fun a => P.leftAction_bilinear.1 (J.obj a), fun m => hJ.comp (P.leftAction_bilinear.2 m)⟩
  rightAction_bilinear :=
    ⟨fun b => P.rightAction_bilinear.1 (K.obj b), fun m => hK.comp (P.rightAction_bilinear.2 m)⟩

end

namespace Composite

variable {A B C A' B' C' : TensorCatC k}
  {J : A.carrier ⥤ A'.carrier} [J.Monoidal] (hJ : IsRightExactLinear k J)
  {K : B.carrier ⥤ B'.carrier} [K.Monoidal] (hK : IsRightExactLinear k K)
  {L : C.carrier ⥤ C'.carrier} [L.Monoidal] (hL : IsRightExactLinear k L)
  {M : BimodCatC k A' B'} {N : BimodCatC k B' C'} {P : BimodCatC k A' C'} (c : Composite M N P)

/-- The balanced functor of a composite, with all actions restricted along monoidal functors. -/
def restrictFunctor :
    BalancedFunctor k B.carrier (restrict hL hK N).carrier (restrict hK hJ M).carrier
      (restrict hL hJ P).carrier :=
  show BalancedFunctor k B.carrier (RestrictAlong K N.carrier) (RestrictAlong K M.carrier)
    P.carrier from c.functor.restrict K

/-- The restricted balanced functor commutes with the left actions. -/
instance leftLinear_restrictFunctor (m : (restrict hK hJ M).carrier) :
    Functor.LeftLinear ((c.restrictFunctor hJ hK hL).functor.flip.obj m) C.carrier :=
  Published3.restrictLeftLinear (M := N.carrier) (N := P.carrier) L
    (c.functor.functor.flip.obj (show M.carrier from m))

/-- The restricted balanced functor commutes with the right actions. -/
instance rightLinear_restrictFunctor (n : (restrict hL hK N).carrier) :
    Functor.RightLinear ((c.restrictFunctor hJ hK hL).functor.obj n) A.carrier :=
  Published3.restrictRightLinear (M := M.carrier) (N := P.carrier) J
    (c.functor.functor.obj (show N.carrier from n))

/-- The restricted balanced functor is one of bimodule categories. -/
theorem isBimoduleBalanced_restrictFunctor :
    (c.restrictFunctor hJ hK hL).IsBimoduleBalanced C.carrier A.carrier := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := c.isBimoduleBalanced
  exact ⟨fun x n _ _ g => h₁ (L.obj x) n g, fun f m y => h₂ f m (J.obj y),
    fun x n m y => h₃ (L.obj x) n m (J.obj y), fun x n b m => h₄ (L.obj x) n (K.obj b) m,
    fun n b m y => h₅ n (K.obj b) m (J.obj y)⟩

end Composite

end HigherFusion.BimodCatC
