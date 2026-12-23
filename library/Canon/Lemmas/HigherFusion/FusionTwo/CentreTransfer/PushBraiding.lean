/-
Half-braidings pushed forward along a monoidal homomorphism: the transformation.
-/
import Canon.Lemmas.Bicategory.LiftPseudofunctor
import Canon.Lemmas.Bicategory.OverUnder
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.Pull

/-!
# The braiding under a braiding

Let `H` be homomorphism data that are an equivalence on every category of 1-cells, with chosen
ends `E` of the identity of the target, `k` a half-braiding of `X` and `e : P ⟶ H X` an
equivalence.  The braidings of `k` at the chosen objects have 1-cells under them, pseudonatural in
the object of the target (`pushBraid`), and they lie under squares at all 1-cells `z ⟶ H x`
(`pushSquare`) under which the naturality cells correspond.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace HigherFusion

open CategoryTheory.Bicategory.MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
  {H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit}
  (E : Pseudofunctor.Ends H.toPseudofunctor (Pseudofunctor.id M'))
  {P : M'} {X : M} {e : P ⟶ H.obj X} (he : Bicategory.IsEquivalence e)
  (k : TwoHalfBraiding MB X)

include he in
/-- The end of `e` and a chosen end is an equivalence. -/
theorem isEquivalence_chosenRight (z : M') :
    Bicategory.IsEquivalence (H.tensorEnd e (E.app z)) :=
  isEquivalence_tensorEnd he (E.isEquivalence z)

include he in
/-- The end of a chosen end and `e` is an equivalence. -/
theorem isEquivalence_chosenLeft (z : M') :
    Bicategory.IsEquivalence (H.tensorEnd (E.app z) e) :=
  isEquivalence_tensorEnd (E.isEquivalence z) he

/-- The 1-cell under the braiding at a chosen object. -/
def pushApp : BraidFamily MB'.toTensorAssociator P := fun z =>
  (H.toPseudofunctor.exists_under (isEquivalence_chosenLeft E he z) (H.tensorEnd e (E.app z))
    (k.app (E.obj z))).choose

/-- The square of the 1-cell under the braiding at a chosen object. -/
def pushBase (z : M') :
    pushApp E he k z ≫ H.tensorEnd (E.app z) e ≅
      H.tensorEnd e (E.app z) ≫ H.map (k.app (E.obj z)) :=
  (H.toPseudofunctor.exists_under (isEquivalence_chosenLeft E he z) (H.tensorEnd e (E.app z))
    (k.app (E.obj z))).choose_spec.some

variable [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]

/-- The naturality cell under that of the half-braiding. -/
def pushNat : FamilySquares MB'.toTensorAssociator (pushApp E he k) := fun {z z'} u =>
  Pseudofunctor.under₂Iso (isEquivalence_chosenLeft E he z')
    (H.toPseudofunctor.compOver
      (H.tensorSquare (H.toPseudofunctor.idOver e) (E.square u)) (pushBase E he k z'))
    (H.toPseudofunctor.compOver (pushBase E he k z)
      (H.tensorSquare (E.square u) (H.toPseudofunctor.idOver e)))
    (k.squares (E.liftMap u))

/-- The naturality cell lies under that of the half-braiding. -/
theorem overCell_pushNat {z z' : M'} (u : z ⟶ z') :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver
        (H.tensorSquare (H.toPseudofunctor.idOver e) (E.square u)) (pushBase E he k z'))
      (H.toPseudofunctor.compOver (pushBase E he k z)
        (H.tensorSquare (E.square u) (H.toPseudofunctor.idOver e)))
      (pushNat E he k u).hom (k.squares (E.liftMap u)).hom :=
  Pseudofunctor.overCell_under₂ (isEquivalence_chosenLeft E he z') _ _ _

/-- The braidings under a half-braiding, pseudonatural in the object. -/
def pushBraid : tensorLeftBy MB'.toTensorAssociator P ⟶ tensorRightBy MB'.toTensorAssociator P where
  app := pushApp E he k
  naturality u := pushNat E he k u
  naturality_naturality {z z' f g} η :=
    Pseudofunctor.OverCell.unique_under (isEquivalence_chosenLeft E he z')
      (((overCell_leftMap₂ (E.overCell_map₂ η) e).whiskerRight _).comp
        (overCell_pushNat E he k g))
      ((overCell_pushNat E he k f).comp
        ((overCell_rightMap₂ (E.overCell_map₂ η) e).whiskerLeft _))
      (k.braid.naturality_naturality (E.lift.map₂ η))
  naturality_id z := by
    have hs : (pushNat E he k (𝟙 z)).hom ≫ pushApp E he k z ◁
          (MB'.tensor.map₂ (𝟙 (𝟙 z) ×ₘ 𝟙 (𝟙 P)) ≫ MB'.tensor.map₂ (𝟙 (𝟙 z) ×ₘ 𝟙 (𝟙 P)) ≫
            (MB'.tensorIdIso z P).hom) =
        (MB'.tensor.map₂ (𝟙 (𝟙 P) ×ₘ 𝟙 (𝟙 z)) ≫ MB'.tensor.map₂ (𝟙 (𝟙 P) ×ₘ 𝟙 (𝟙 z)) ≫
            (MB'.tensorIdIso P z).hom) ▷ pushApp E he k z ≫
          (λ_ (pushApp E he k z)).hom ≫ (ρ_ (pushApp E he k z)).inv :=
      Pseudofunctor.OverCell.unique_under (isEquivalence_chosenLeft E he z)
      ((overCell_pushNat E he k (𝟙 z)).comp
        (((overCell_tensor (E.overCell_mapId z)
          (Pseudofunctor.OverCell.refl _)).comp ((overCell_tensor (Pseudofunctor.OverCell.refl _)
            (Pseudofunctor.OverCell.refl _)).comp overCell_tensorIdIso)).whiskerLeft _))
      ((((overCell_tensor (Pseudofunctor.OverCell.refl _)
          (E.overCell_mapId z)).comp ((overCell_tensor
            (Pseudofunctor.OverCell.refl _) (Pseudofunctor.OverCell.refl _)).comp
              overCell_tensorIdIso)).whiskerRight _).comp <|
        (Pseudofunctor.OverCell.leftUnitor_hom _).comp (Pseudofunctor.OverCell.rightUnitor_inv _))
      (core_natId k.braid (E.lift.mapId z).hom)
    have e₁ : MB'.tensor.map₂ (𝟙 (𝟙 z) ×ₘ 𝟙 (𝟙 P)) = 𝟙 (MB'.tensorHom (𝟙 z) (𝟙 P)) :=
      MB'.tensor.map₂_id _
    have e₂ : MB'.tensor.map₂ (𝟙 (𝟙 P) ×ₘ 𝟙 (𝟙 z)) = 𝟙 (MB'.tensorHom (𝟙 P) (𝟙 z)) :=
      MB'.tensor.map₂_id _
    have e₃ : ((tensorRightBy MB'.toTensorAssociator P).mapId z).hom =
        (MB'.tensorIdIso z P).hom :=
      (congrArg (· ≫ (MB'.tensorIdIso z P).hom) e₁).trans (Category.id_comp _)
    have e₄ : ((tensorLeftBy MB'.toTensorAssociator P).mapId z).hom =
        (MB'.tensorIdIso P z).hom :=
      (congrArg (· ≫ (MB'.tensorIdIso P z).hom) e₂).trans (Category.id_comp _)
    simp only [e₁, e₂, Category.id_comp] at hs
    rw [e₃, e₄]
    exact hs
  naturality_comp {z z' z''} f g := by
    have hs : (pushNat E he k (f ≫ g)).hom ≫ pushApp E he k z ◁
          (rightMap₂ (S := MB'.toTensorAssociator) (𝟙 (f ≫ g)) P ≫ (rightComp f g P).hom) =
        (leftMap₂ (S := MB'.toTensorAssociator) P (𝟙 (f ≫ g)) ≫ (leftComp P f g).hom) ▷
            pushApp E he k z'' ≫ (α_ _ _ _).hom ≫
          MB'.tensorHom (𝟙 P) f ◁ (pushNat E he k g).hom ≫ (α_ _ _ _).inv ≫
          (pushNat E he k f).hom ▷ MB'.tensorHom g (𝟙 P) ≫ (α_ _ _ _).hom :=
      Pseudofunctor.OverCell.unique_under (isEquivalence_chosenLeft E he z'')
      ((overCell_pushNat E he k (f ≫ g)).comp
        (((overCell_rightMap₂ (E.overCell_mapComp f g) e).comp
          (overCell_rightComp _ _ e)).whiskerLeft _))
      ((((overCell_leftMap₂ (E.overCell_mapComp f g) e).comp
          (overCell_leftComp _ _ e)).whiskerRight _).comp <|
        (Pseudofunctor.OverCell.associator_hom _ _ _).comp <|
        ((overCell_pushNat E he k g).whiskerLeft _).comp <|
        (Pseudofunctor.OverCell.associator_inv _ _ _).comp <|
        ((overCell_pushNat E he k f).whiskerRight _).comp
          (Pseudofunctor.OverCell.associator_hom _ _ _))
      (core_natComp k.braid (E.lift.mapComp f g).hom)
    have e₁ : rightMap₂ (S := MB'.toTensorAssociator) (𝟙 (f ≫ g)) P = 𝟙 _ :=
      (tensorRightBy MB'.toTensorAssociator P).map₂_id _
    have e₂ : leftMap₂ (S := MB'.toTensorAssociator) P (𝟙 (f ≫ g)) = 𝟙 _ :=
      (tensorLeftBy MB'.toTensorAssociator P).map₂_id _
    rw [e₁, e₂, Category.id_comp, Category.id_comp] at hs
    exact hs

omit [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence] in
/-- The braidings under a half-braiding are equivalences. -/
theorem isEquivalence_pushApp (z : M') : Bicategory.IsEquivalence (pushApp E he k z) :=
  Pseudofunctor.OverCell.isEquivalence_of_under (pushBase E he k z)
    (isEquivalence_chosenRight E he z) (isEquivalence_chosenLeft E he z) (isEquivalence_braid k _)

end HigherFusion

end
