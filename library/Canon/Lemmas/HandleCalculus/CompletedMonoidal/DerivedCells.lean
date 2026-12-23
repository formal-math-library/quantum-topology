/-
The derived cells of the symmetric structure of the completed product on pure tensors.
-/
import Canon.Lemmas.HandleCalculus.CompletedMonoidal.Symmetric

/-!
# Derived cells on pure tensors

The units and counits of the adjunctions built from reassociations and exchanges, and the
conjugates of the pentagonator and of the hexagonators along them, are identities on pure
tensors.
-/

universe u

open CategoryTheory Bicategory Limits TensorCat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
-- the structure cells of a coherence axiom are found to be identities by instance search
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 400000

namespace HandleCalculus.CompletedTensor.Completed

variable {k : Type u} [Field k] {I : Type (u + 1)} [Category.{u} I]
  {a b c : TwoVect.{u, u, u + 1} k}

instance eqAlong_compUnit {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}
    {adj₁ : f₁ ⊣ g₁} {adj₂ : f₂ ⊣ g₂} {P : I ⥤ (Ob a)} {P₁ : I ⥤ (Ob b)}
    [MapsTo f₁ P P₁] [h₁ : EqAlong P adj₁.unit] [h₂ : EqAlong P₁ adj₂.unit] :
    EqAlong P (adj₁.comp adj₂).unit := by
  dsimp only [Bicategory.Adjunction.comp, Bicategory.Adjunction.compUnit, bicategoricalComp,
      BicategoricalCoherence.iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  infer_instance


instance eqAlong_compCounit {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}
    {adj₁ : f₁ ⊣ g₁} {adj₂ : f₂ ⊣ g₂} {P : I ⥤ (Ob c)} {P₁ : I ⥤ (Ob b)}
    [MapsTo g₂ P P₁] [h₁ : EqAlong P₁ adj₁.counit] [h₂ : EqAlong P adj₂.counit] :
    EqAlong P (adj₁.comp adj₂).counit := by
  dsimp only [Bicategory.Adjunction.comp, Bicategory.Adjunction.compCounit, bicategoricalComp,
    BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  infer_instance


instance eqAlong_idAdjUnit (P : I ⥤ (Ob a)) : EqAlong P (Bicategory.Adjunction.id a).unit :=
  eqAlong_rightUnitor_inv P _


instance eqAlong_idAdjCounit (P : I ⥤ (Ob a)) : EqAlong P (Bicategory.Adjunction.id a).counit :=
  eqAlong_rightUnitor P _


theorem eqAlong_conjugateIso {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a} {adj₁ : l₁ ⊣ r₁}
    {adj₂ : l₂ ⊣ r₂} {α : l₂ ≅ l₁} {Q : I ⥤ (Ob b)} {P : I ⥤ (Ob a)} [MapsTo r₁ Q P]
    (hu : EqAlong P adj₂.unit) (hα : EqAlong P α.hom) (hc : EqAlong Q adj₁.counit) :
    EqAlong Q (Bicategory.conjugateIsoEquiv adj₁ adj₂ α).hom := by
  change EqAlong Q (Bicategory.conjugateEquiv adj₁ adj₂ α.hom)
  rw [Bicategory.conjugateEquiv_apply']
  exact (eqAlong_rightUnitor_inv _ _).comp ((EqAlong.whiskerLeft hu).comp
    ((EqAlong.whiskerLeft (hα.whiskerRight _)).comp ((eqAlong_associator_inv _ _ _ _).comp
      ((hc.whiskerRight _).comp (eqAlong_leftUnitor _ _)))))

variable {a' b' A B C D : TwoVect.{u, u, u + 1} k}

instance eqAlong_tensorAdjUnit {f : a ⟶ b} {g : b ⟶ a} {f' : a' ⟶ b'} {g' : b' ⟶ a'}
    {adj : f ⊣ g} {adj' : f' ⊣ g'} {P : I ⥤ (Ob a)} {Q : I ⥤ (Ob a')}
    [h : EqAlong P adj.unit] [h' : EqAlong Q adj'.unit] :
    EqAlong (tens P Q) ((assocData k).tensorAdjunction adj adj').unit :=
  (eqAlong_tensorId P Q).inv.comp ((h.tensorHom₂ h').comp (eqAlong_tensorComp f g f' g' P Q))


instance eqAlong_tensorAdjCounit {f : a ⟶ b} {g : b ⟶ a} {f' : a' ⟶ b'} {g' : b' ⟶ a'}
    {adj : f ⊣ g} {adj' : f' ⊣ g'} {P : I ⥤ (Ob b)} {Q : I ⥤ (Ob b')}
    [h : EqAlong P adj.counit] [h' : EqAlong Q adj'.counit] :
    EqAlong (tens P Q) ((assocData k).tensorAdjunction adj adj').counit :=
  (eqAlong_tensorComp g f g' f' P Q).inv.comp ((h.tensorHom₂ h').comp (eqAlong_tensorId P Q))


instance eqAlong_assocUnitIso (P : I ⥤ (Ob A)) (Q : I ⥤ (Ob B)) (R : I ⥤ (Ob C)) :
    EqAlong (tens (tens P Q) R) ((assocData k).assocUnitIso A B C).hom :=
  eqAlong_assocUnit P Q R


instance eqAlong_assocCounitIso (P : I ⥤ (Ob A)) (Q : I ⥤ (Ob B)) (R : I ⥤ (Ob C)) :
    EqAlong (tens P (tens Q R)) ((assocData k).assocCounitIso A B C).hom :=
  eqAlong_assocCounit P Q R


instance eqAlong_assocAdjUnit (P : I ⥤ (Ob A)) (Q : I ⥤ (Ob B)) (R : I ⥤ (Ob C)) :
    EqAlong (tens (tens P Q) R) ((assocData k).assocAdjunction A B C).unit :=
  eqAlong_assocUnit P Q R


instance eqAlong_assocAdjCounit (P : I ⥤ (Ob A)) (Q : I ⥤ (Ob B)) (R : I ⥤ (Ob C)) :
    EqAlong (tens P (tens Q R)) ((assocData k).assocAdjunction A B C).counit :=
  eqAlong_assocCounit P Q R


instance eqAlong_assocInvAdjUnit (P : I ⥤ (Ob A)) (Q : I ⥤ (Ob B)) (R : I ⥤ (Ob C)) :
    EqAlong (tens P (tens Q R)) ((assocData k).assocInvAdjunction A B C).unit :=
  (eqAlong_assocCounitIso P Q R).inv


instance eqAlong_assocInvAdjCounit (P : I ⥤ (Ob A)) (Q : I ⥤ (Ob B)) (R : I ⥤ (Ob C)) :
    EqAlong (tens (tens P Q) R) ((assocData k).assocInvAdjunction A B C).counit :=
  (eqAlong_assocUnitIso P Q R).inv


instance eqAlong_bCounitIso (P : I ⥤ (Ob B)) (Q : I ⥤ (Ob A)) :
    EqAlong (tens P Q) ((braiding k).bCounitIso A B).hom :=
  eqAlong_braidCounit P Q


instance eqAlong_bAdjUnit (P : I ⥤ (Ob A)) (Q : I ⥤ (Ob B)) :
    EqAlong (tens P Q) ((braiding k).bAdjunction A B).unit :=
  eqAlong_braidUnit P Q


instance eqAlong_bAdjCounit (P : I ⥤ (Ob B)) (Q : I ⥤ (Ob A)) :
    EqAlong (tens P Q) ((braiding k).bAdjunction A B).counit :=
  eqAlong_braidCounit P Q


instance eqAlong_whiskerTensorLeft (X : TwoVect.{u, u, u + 1} k) {f : a ⟶ b} {g : b ⟶ a}
    {e : 𝟙 a ≅ f ≫ g} {P : I ⥤ (Ob X)} {Q : I ⥤ (Ob a)} [h : EqAlong Q e.hom] :
    EqAlong (tens P Q) ((assocData k).whiskerTensorLeft X e).hom :=
  (eqAlong_tensorId P Q).inv.comp (((eqAlong_leftUnitor_inv P _).tensorHom₂ h).comp
    (eqAlong_tensorComp (𝟙 X) (𝟙 X) f g P Q))


instance eqAlong_whiskerTensorRight (Z : TwoVect.{u, u, u + 1} k) {f : a ⟶ b} {g : b ⟶ a}
    {e : 𝟙 a ≅ f ≫ g} {P : I ⥤ (Ob a)} {Q : I ⥤ (Ob Z)} [h : EqAlong P e.hom] :
    EqAlong (tens P Q) ((assocData k).whiskerTensorRight e Z).hom :=
  (eqAlong_tensorId P Q).inv.comp ((h.tensorHom₂ (eqAlong_leftUnitor_inv Q _)).comp
    (eqAlong_tensorComp f g (𝟙 Z) (𝟙 Z) P Q))


instance eqAlong_tensorRightIso3 {d c' d' : TwoVect.{u, u, u + 1} k} {x₁ : a ⟶ b}
    {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ c'} {y₂ : c' ⟶ d'} {y₃ : d' ⟶ d}
    {e : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃} {Z : TwoVect.{u, u, u + 1} k}
    {P : I ⥤ (Ob a)} {Q : I ⥤ (Ob Z)} {P₁ : I ⥤ (Ob b)} {P₂ : I ⥤ (Ob c')}
    [MapsTo x₁ P P₁] [MapsTo y₁ P P₂] [h : EqAlong P e.hom] :
    EqAlong (tens P Q) ((assocData k).tensorRightIso3 e Z).hom :=
  (EqAlong.whiskerLeft (K := tensorHom x₁ (𝟙 Z))
      (eqAlong_tensorComp x₂ x₃ (𝟙 Z) (𝟙 Z) P₁ Q).inv).comp
    ((eqAlong_tensorComp x₁ (x₂ ≫ x₃) (𝟙 Z) (𝟙 Z ≫ 𝟙 Z) P Q).inv.comp
      ((h.tensorHom₂ (eqAlong_refl Q _)).comp
        ((eqAlong_tensorComp y₁ (y₂ ≫ y₃) (𝟙 Z) (𝟙 Z ≫ 𝟙 Z) P Q).comp
          (EqAlong.whiskerLeft (K := tensorHom y₁ (𝟙 Z))
            (eqAlong_tensorComp y₂ y₃ (𝟙 Z) (𝟙 Z) P₂ Q)))))


instance eqAlong_tensorLeftIso3 {d c' d' : TwoVect.{u, u, u + 1} k} {x₁ : a ⟶ b}
    {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ c'} {y₂ : c' ⟶ d'} {y₃ : d' ⟶ d}
    {e : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃} {X : TwoVect.{u, u, u + 1} k}
    {P : I ⥤ (Ob X)} {Q : I ⥤ (Ob a)} {Q₁ : I ⥤ (Ob b)} {Q₂ : I ⥤ (Ob c')}
    [MapsTo x₁ Q Q₁] [MapsTo y₁ Q Q₂] [h : EqAlong Q e.hom] :
    EqAlong (tens P Q) ((assocData k).tensorLeftIso3 X e).hom :=
  (EqAlong.whiskerLeft (K := tensorHom (𝟙 X) x₁)
      (eqAlong_tensorComp (𝟙 X) (𝟙 X) x₂ x₃ P Q₁).inv).comp
    ((eqAlong_tensorComp (𝟙 X) (𝟙 X ≫ 𝟙 X) x₁ (x₂ ≫ x₃) P Q).inv.comp
      (((eqAlong_refl P _).tensorHom₂ h).comp
        ((eqAlong_tensorComp (𝟙 X) (𝟙 X ≫ 𝟙 X) y₁ (y₂ ≫ y₃) P Q).comp
          (EqAlong.whiskerLeft (K := tensorHom (𝟙 X) y₁)
            (eqAlong_tensorComp (𝟙 X) (𝟙 X) y₂ y₃ P Q₂)))))


instance eqAlong_tensorInterchange (f : a ⟶ a') (g : b ⟶ b') (P : I ⥤ (Ob a))
    (Q : I ⥤ (Ob b)) :
    EqAlong (tens P Q) ((assocData k).tensorInterchange f g).hom :=
  (eqAlong_tensorComp f (𝟙 a') (𝟙 b) g P Q).inv.comp
    ((((eqAlong_rightUnitor P f).comp (eqAlong_leftUnitor_inv P f)).tensorHom₂
        ((eqAlong_leftUnitor Q g).comp (eqAlong_rightUnitor_inv Q g))).comp
      (eqAlong_tensorComp (𝟙 a) f g (𝟙 b') P Q))


instance eqAlong_leftMate (P : I ⥤ (Ob A)) (Q : I ⥤ (Ob B)) (R : I ⥤ (Ob C))
    (T : I ⥤ (Ob D)) :
    EqAlong (tens (tens P (tens Q R)) T) (pentagonator.leftMate A B C D) := by
  dsimp only [Bicategory.Pentagonator.leftMate, pentagonator, assocData_tensorHom,
    assocData_tensorObj, assocData_assocApp, assocData_assocInvApp, bicategoricalComp,
    BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  infer_instance


instance eqAlong_rightMate (P : I ⥤ (Ob C)) (Q : I ⥤ (Ob D)) (R : I ⥤ (Ob A))
    (T : I ⥤ (Ob B)) :
    EqAlong (tens (tens P Q) (tens R T)) (pentagonator.rightMate C D A B) := by
  dsimp only [Bicategory.Pentagonator.rightMate, pentagonator, assocData_tensorHom,
    assocData_tensorObj, assocData_assocApp, assocData_assocInvApp, bicategoricalComp,
    BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  infer_instance


instance eqAlong_conjApp (P : I ⥤ (Ob A)) (Q : I ⥤ (Ob B)) (R : I ⥤ (Ob C))
    (T : I ⥤ (Ob D)) :
    EqAlong (tens P (tens Q (tens R T))) (pentagonator.conjApp A B C D).hom := by
  dsimp only [Bicategory.Pentagonator.conjApp, pentagonator, assocData_tensorHom,
    assocData_tensorObj, assocData_assocApp, assocData_assocInvApp]
  apply EqAlong.inv
  with_reducible apply eqAlong_conjugateIso
  all_goals
    infer_instance


instance eqAlong_hexRConj (P : I ⥤ (Ob B)) (Q : I ⥤ (Ob C)) (R : I ⥤ (Ob A)) :
    EqAlong (tens P (tens Q R)) ((hexagonators k).hexRConj A B C).hom := by
  dsimp only [Hexagonators.hexRConj, hexagonators, assocData_tensorHom,
    assocData_tensorObj, assocData_assocApp, assocData_assocInvApp, braiding_bApp,
    braiding_bInvApp]
  with_reducible apply eqAlong_conjugateIso
  all_goals
    infer_instance


instance eqAlong_hexSConj (P : I ⥤ (Ob C)) (Q : I ⥤ (Ob A)) (R : I ⥤ (Ob B)) :
    EqAlong (tens (tens P Q) R) ((hexagonators k).hexSConj A B C).hom := by
  dsimp only [Hexagonators.hexSConj, hexagonators, assocData_tensorHom,
    assocData_tensorObj, assocData_assocApp, assocData_assocInvApp, braiding_bApp,
    braiding_bInvApp]
  with_reducible apply eqAlong_conjugateIso
  all_goals
    infer_instance


end HandleCalculus.CompletedTensor.Completed
