/-
The action of an object passes composites of endofunctors.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ActionPass
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ActionTensor
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ExchangeAssociativity

/-!
# The cells of the action of an object

The action of an object of `C` on a module 2-category passes the endofunctors over `C`. That it
passes composites in succession is an inverse square: it inverts the exchange with a composite.

* `FurtherProofs.EmergentFermions.inverseSquare`: the square that inverts the ends of a square.
* `FurtherProofs.EmergentFermions.actPassCell`: the cells for composites.
* `FurtherProofs.EmergentFermions.actPassCell_naturality`: they are natural.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- A square split in two, between unit squares. -/
theorem core_unitsAround {o o' p p' q q' : Q} {u u₂ : o ⟶ o'} {v v₂ : q ⟶ q'} {r : p ⟶ p'}
    {t : o ⟶ o} {t' : o' ⟶ o'} {nF : u ≫ t' ≅ t ≫ u₂} {κ : u ≅ u₂} {i : t ≅ 𝟙 o} {i' : t' ≅ 𝟙 o'}
    (hF : IsUnitSquare nF.hom κ.hom i i') {nA : v ≫ 𝟙 q' ≅ 𝟙 q ≫ v₂} {κ₂ : v ≅ v₂}
    (hA : IsUnitSquare nA.hom κ₂.hom (Iso.refl _) (Iso.refl _)) {x : o ⟶ p} {x' : o' ⟶ p'}
    {S : u₂ ≫ x' ≅ x ≫ r} {y z : p ⟶ q} {y' z' : p' ⟶ q'} {W : r ≫ y' ≅ y ≫ v₂}
    {T : r ≫ z' ≅ z ≫ v₂} {e : y ≅ z} {e' : y' ≅ z'} (hW : SquareComm W T e.hom e'.hom)
    {N : u ≫ x' ≫ z' ≅ (x ≫ z) ≫ v} (h : LegsComm N (pasteNat S T) κ.hom κ₂.hom) :
    SquareComm (pasteNat nF (pasteNat S W)) (pasteNat N nA)
      (whiskerRightIso i _ ≪≫ λ_ _ ≪≫ whiskerLeftIso x e ≪≫ (ρ_ _).symm).hom
      (whiskerRightIso i' _ ≪≫ λ_ _ ≪≫ whiskerLeftIso x' e' ≪≫ (ρ_ _).symm).hom := by
  have h₁ := core_pasteUnit_left hF (pasteNat S W)
  have h₂ := core_squareCommLeg κ (hW.whiskerLeft S)
  have h₃ := SquareComm.inv _ _ (core_pasteUnit_right N hA)
  have h₄ : whiskerRightIso κ _ ≪≫ pasteNat S T = N ≪≫ whiskerLeftIso _ κ₂ := Iso.ext h
  rw [h₄] at h₂
  simpa using h₁.comp (h₂.comp h₃)

variable {a b p q : Q} {u : a ⟶ p} {x' : p ⟶ q} {x : a ⟶ b} {v : b ⟶ q} {y : b ⟶ a} {y' : q ⟶ p}

/-- The square that inverts the ends of a square. -/
def inverseSquare (hx : Bicategory.IsEquivalence x) (η : 𝟙 a ≅ x ≫ y) (η' : 𝟙 p ≅ x' ≫ y')
    (n : u ≫ x' ≅ x ≫ v) : v ≫ y' ≅ y ≫ u :=
  (IsInverseSquare.exists_of_isEquivalence hx η η' n).choose

/-- Its defining property. -/
theorem isInverseSquare_inverseSquare (hx : Bicategory.IsEquivalence x) (η : 𝟙 a ≅ x ≫ y)
    (η' : 𝟙 p ≅ x' ≫ y') (n : u ≫ x' ≅ x ≫ v) :
    IsInverseSquare η η' n (inverseSquare hx η η' n) :=
  (IsInverseSquare.exists_of_isEquivalence hx η η' n).choose_spec

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  {F F' G G' : LinearModuleEnd k A} {m m' : M}

/-- The exchange with a composite of endofunctors. -/
def passActSplit (F G : LinearModuleEnd k A) (c : C) (m : M) :
    (A.actBy c).map ((evalModule k A).assocApp F G m) ≫ F.1.χApp c (G.1.obj m) ≫
        (evalModule k A).actHom (𝟙 F) (G.1.χApp c m) ≅
      ((OppEnd.monoidal k A).tensorObj F G).1.χApp c m ≫
        (evalModule k A).assocApp F G (A.actObj c m) :=
  whiskerRightIso ((A.actBy c).mapId _) _ ≪≫ λ_ _ ≪≫ whiskerLeftIso _ (ρ_ _) ≪≫ (ρ_ _).symm

/-- The unit of the exchange with two endofunctors. -/
def backUnit₂ (F G : LinearModuleEnd k A) (c : C) (m : M) :
    𝟙 (A.actObj c (F.1.obj (G.1.obj m))) ≅
      (F.1.χApp c (G.1.obj m) ≫ (evalModule k A).actHom (𝟙 F) (G.1.χApp c m)) ≫
        (evalModule k A).actHom (𝟙 F) (backApp G c m) ≫ backApp F c (G.1.obj m) :=
  pasteUnit (backUnit F c (G.1.obj m)) (((evalModule k A).actBy F).mapUnitIso (backUnit G c m))

/-- The associativity cells of the action of an object. -/
def actPassCell (c : C) (F G : LinearModuleEnd k A) (m : M) : (actPassData k A c).AssocCell F G m :=
  (inverseSquare (((OppEnd.monoidal k A).tensorObj F G).1.isEquivalence_χApp c m)
    (backUnit ((OppEnd.monoidal k A).tensorObj F G) c m) (backUnit₂ F G c m)
    (passActSplit F G c m)).symm

/-- The squares that split the exchange commute with the exchanges. -/
theorem passActSplit_naturality (f : F ⟶ F') (g : G ⟶ G') (c : C) (x : m ⟶ m') :
    SquareComm (pasteNat ((A.actBy c).mapSquare ((evalModule k A).assocNat f g x))
        (pasteNat (passActNat f (𝟙 c) ((evalModule k A).actHom g x))
          ((evalModule k A).actNat (idNat f) (passActNat g (𝟙 c) x))))
      (pasteNat (passActNat ((OppEnd.monoidal k A).tensorHom f g) (𝟙 c) x)
        ((evalModule k A).assocNat f g (A.actHom (𝟙 c) x)))
      (passActSplit F G c m).hom (passActSplit F' G' c m').hom := by
  have e (n : M) : ((A.actBy c).map₂Iso (Iso.refl (𝟙 n)) ≪≫ (A.actBy c).mapId n).hom =
      ((A.actBy c).mapId n).hom :=
    (congrArg (· ≫ _) ((A.actBy c).map₂_id _)).trans (Category.id_comp _)
  exact core_unitsAround (Q := M) (κ := (A.actBy c).map₂Iso (evalAssocIso k A f g x))
    (κ₂ := evalAssocIso k A f g (A.actHom (𝟙 c) x))
    (((isUnitSquare_assocNat k A f g x).map (A.actBy c)).congr rfl (e _) (e _))
    (isUnitSquare_assocNat k A f g (A.actHom (𝟙 c) x))
    (squareComm_actNat k A f (passActNat g (𝟙 c) x)) (legsComm_passActNat_tensor f g c x)

/-- The associativity cells are natural. -/
theorem actPassCell_naturality (c : C) (f : F ⟶ F') (g : G ⟶ G') (x : m ⟶ m') :
    (evalModule k A).actHom ((OppEnd.monoidal k A).tensorHom f g) ((actPassData k A c).map x) ◁
          (actPassCell c F' G' m').hom ≫
        (pasteNat ((evalModule k A).assocNat f g ((actPassData k A c).map x))
          (pasteNat ((evalModule k A).actNat (idNat f) ((actPassData k A c).χNat g x))
            ((actPassData k A c).χNat f ((evalModule k A).actHom g x)))).hom =
      (pasteNat ((actPassData k A c).χNat ((OppEnd.monoidal k A).tensorHom f g) x)
          ((actPassData k A c).toPseudofunctor.mapSquare ((evalModule k A).assocNat f g x))).hom ≫
        (actPassCell c F G m).hom ▷
          (actPassData k A c).map ((evalModule k A).actHom f ((evalModule k A).actHom g x)) := by
  have h₂ := IsInverseSquare.pasteUnit_squareComm
    (isInverseSquare_backNat f (𝟙 c) ((evalModule k A).actHom g x))
    ((evalModule k A).actNat_unit_squareComm f _ _ (isInverseSquare_backNat g (𝟙 c) x))
  have hx := ((OppEnd.monoidal k A).tensorObj F G).1.isEquivalence_χApp c m
  have h := IsInverseSquare.cube hx
    (isInverseSquare_inverseSquare hx _ (backUnit₂ F G c m) (passActSplit F G c m))
    (isInverseSquare_inverseSquare
      (((OppEnd.monoidal k A).tensorObj F' G').1.isEquivalence_χApp c m') _ (backUnit₂ F' G' c m')
      (passActSplit F' G' c m'))
    (isInverseSquare_backNat ((OppEnd.monoidal k A).tensorHom f g) (𝟙 c) x) h₂
    (passActSplit_naturality f g c x)
  exact SquareComm.inv _ _ h

end FurtherProofs.EmergentFermions

end
