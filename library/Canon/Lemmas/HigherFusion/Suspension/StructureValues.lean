/-
The structure cells of the chosen products have identities as values.
-/
import Canon.Lemmas.HigherFusion.Suspension.Value
import Canon.Lemmas.TensorCat.Suspension.TwoUnitors

/-!
# Values of the structure cells

The associativity, unit and interchange cells of the chosen products, and the constraints of
composition, are carried at pure objects. Stated with values, they enter the calculus of values.

## Main results

* `HigherFusion.Suspension.hasValue_pentagonCell`, `HigherFusion.Suspension.hasValue_tensorator`.
-/

universe w v u v₁ u₁

open CategoryTheory Bicategory TensorCat TensorCat.Suspension

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace HigherFusion.Suspension

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  {W X Y Z : SemisimpleModuleCat.{v, u} k A}

theorem hasValue_refl (x : X.carrier) {y : Y.carrier} (F : X ⟶ Y) [Maps F x y] :
    HasValue x (Iso.refl F).hom (𝟙 y) :=
  .of_carried (carried_refl x F)

theorem hasValue_associator (x : X.carrier) {y : Y.carrier} {z : Z.carrier} {t : W.carrier}
    (F : X ⟶ Y) (G : Y ⟶ Z) (H : Z ⟶ W) [Maps F x y] [Maps G y z] [Maps H z t] :
    HasValue x (α_ F G H).hom (𝟙 t) :=
  .of_carried (carried_associator x F G H)

theorem hasValue_associatorInv (x : X.carrier) {y : Y.carrier} {z : Z.carrier} {t : W.carrier}
    (F : X ⟶ Y) (G : Y ⟶ Z) (H : Z ⟶ W) [Maps F x y] [Maps G y z] [Maps H z t] :
    HasValue x (α_ F G H).inv (𝟙 t) :=
  .of_carried (carried_associator_inv x F G H)

theorem hasValue_leftUnitor (x : X.carrier) {y : Y.carrier} (F : X ⟶ Y) [Maps F x y] :
    HasValue x (λ_ F).hom (𝟙 y) :=
  .of_carried (carried_leftUnitor x F)

theorem hasValue_leftUnitorInv (x : X.carrier) {y : Y.carrier} (F : X ⟶ Y) [Maps F x y] :
    HasValue x (λ_ F).inv (𝟙 y) :=
  .of_carried (carried_leftUnitor_inv x F)

theorem hasValue_rightUnitor (x : X.carrier) {y : Y.carrier} (F : X ⟶ Y) [Maps F x y] :
    HasValue x (ρ_ F).hom (𝟙 y) :=
  .of_carried (carried_rightUnitor x F)

theorem hasValue_rightUnitorInv (x : X.carrier) {y : Y.carrier} (F : X ⟶ Y) [Maps F x y] :
    HasValue x (ρ_ F).inv (𝟙 y) :=
  .of_carried (carried_rightUnitor_inv x F)

variable [BraidedCategory A] (P : Products.{w, v, u} k A)

theorem hasValue_tensorIdIso (x : X.carrier) (y : Y.carrier) :
    HasValue (F := P.tensorHom (𝟙 X) (𝟙 Y)) (G := 𝟙 (P.obj X Y)) (P.pure x y)
      (P.assocData.tensorIdIso X Y).hom (𝟙 (P.pure x y)) :=
  .of_carried (P.carried_tensorIdIso x y)

theorem hasValue_tensorIdIsoInv (x : X.carrier) (y : Y.carrier) :
    HasValue (F := 𝟙 (P.obj X Y)) (G := P.tensorHom (𝟙 X) (𝟙 Y)) (P.pure x y)
      (P.assocData.tensorIdIso X Y).inv (𝟙 (P.pure x y)) :=
  .of_carried (P.carried_tensorIdIso x y).inv

theorem hasValue_assocNatIso {X' Y' Z' : SemisimpleModuleCat.{v, u} k A} (F : X ⟶ X') (G : Y ⟶ Y')
    (K : Z ⟶ Z') (x : X.carrier) (y : Y.carrier) (z : Z.carrier) {x' : X'.carrier}
    {y' : Y'.carrier} {z' : Z'.carrier} [Maps F x x'] [Maps G y y'] [Maps K z z'] :
    HasValue (P.pure (P.pure x y) z) (P.assocNatIso F G K).hom
      (𝟙 (P.pure x' (P.pure y' z'))) :=
  .of_carried (P.carried_assocNatIso F G K x y z)

theorem hasValue_pentagonCell (a : W.carrier) (x : X.carrier) (y : Y.carrier) (z : Z.carrier) :
    HasValue (P.pure (P.pure (P.pure a x) y) z) (P.pentagonCell W X Y Z).hom
      (𝟙 (P.pure a (P.pure x (P.pure y z)))) :=
  .of_carried (P.carried_pentagonCell a x y z)

variable {a a' a'' b b' b'' : SemisimpleModuleCat.{v, u} k A}

theorem hasValue_tensorator (h : a ⟶ a') (h' : a' ⟶ a'') (l : b ⟶ b') (l' : b' ⟶ b'')
    (x : a.carrier) (y : b.carrier) {x' : a'.carrier} {x'' : a''.carrier} {y' : b'.carrier}
    {y'' : b''.carrier} [Maps h x x'] [Maps h' x' x''] [Maps l y y'] [Maps l' y' y''] :
    HasValue (F := P.tensorHom h l ≫ P.tensorHom h' l') (G := P.tensorHom (h ≫ h') (l ≫ l'))
      (P.pure x y) (tensorator P.tensor h h' l l').hom (𝟙 (P.pure x'' y'')) :=
  Eq.trans (P.carried_tensorComp h h' l l' x y).inv (Category.comp_id _).symm

theorem hasValue_tensoratorInv (h : a ⟶ a') (h' : a' ⟶ a'') (l : b ⟶ b') (l' : b' ⟶ b'')
    (x : a.carrier) (y : b.carrier) {x' : a'.carrier} {x'' : a''.carrier} {y' : b'.carrier}
    {y'' : b''.carrier} [Maps h x x'] [Maps h' x' x''] [Maps l y y'] [Maps l' y' y''] :
    HasValue (F := P.tensorHom (h ≫ h') (l ≫ l')) (G := P.tensorHom h l ≫ P.tensorHom h' l')
      (P.pure x y) (tensorator P.tensor h h' l l').inv (𝟙 (P.pure x'' y'')) :=
  Eq.trans (P.carried_tensorComp h h' l l' x y) (Category.comp_id _).symm

end HigherFusion.Suspension

end
