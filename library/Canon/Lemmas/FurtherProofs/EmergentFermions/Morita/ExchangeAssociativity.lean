/-
Half-braided endofunctors exchange with composites of endofunctors naturally.
-/
import Canon.HigherFusion.FusionTwo.ModuleFunctor
import Canon.Lemmas.Bicategory.OverImage
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.EvaluationModule
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.EvaluationSquares
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ExchangeSplit

/-!
# Half-braided endofunctors over the endofunctors

A half-braided endofunctor of a module 2-category exchanges with the endofunctors, which act by
evaluation. The exchange with a composite splits, and this gives the associativity cells of a
module 2-functor.

* `FurtherProofs.EmergentFermions.sharpData`: the endofunctor with its exchange.
* `FurtherProofs.EmergentFermions.sharpAssoc`: the associativity cells.
* `FurtherProofs.EmergentFermions.sharpAssoc_naturality`: they are natural.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Pseudofunctor (OverCell compOver_pasteNat overCell_image_comp)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {o p o' p' q q' : Q}

/-- Changing the legs of the second of two squares. -/
theorem core_squareCommLegs {u u₂ : o ⟶ o'} {v v₂ : p ⟶ p'} {x y : o ⟶ p} {x' y' : o' ⟶ p'}
    {S : u ≫ x' ≅ x ≫ v} {T : u ≫ y' ≅ y ≫ v} {T₂ : u₂ ≫ y' ≅ y ≫ v₂} {e : x ⟶ y} {e' : x' ⟶ y'}
    (h : SquareComm S T e e') {κ : u ≅ u₂} {κ' : v ≅ v₂} (hT : LegsComm T T₂ κ.hom κ'.hom) :
    SquareComm (S ≪≫ whiskerLeftIso x κ') (whiskerRightIso κ y' ≪≫ T₂) e e' := by
  unfold SquareComm LegsComm at *
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [hT, reassoc_of% h, whisker_exchange]

/-- Composites of commuting squares over composites commute. -/
theorem squareComm_compOver {P : Type u₁} [Bicategory.{w₁, v₁} P] (F : P ⥤ᵖ Q) {X Y Z : P}
    {u : o ⟶ p} {v : p ⟶ q} {e f : o ⟶ F.obj X} {e₁ f₁ : p ⟶ F.obj Y} {e₂ f₂ : q ⟶ F.obj Z}
    {r : X ⟶ Y} {s : Y ⟶ Z} {n : u ≫ e₁ ≅ e ≫ F.map r} {n' : u ≫ f₁ ≅ f ≫ F.map r}
    {m : v ≫ e₂ ≅ e₁ ≫ F.map s} {m' : v ≫ f₂ ≅ f₁ ≫ F.map s} {i : e ⟶ f} {i₁ : e₁ ⟶ f₁}
    {i₂ : e₂ ⟶ f₂} (h : SquareComm n n' i i₁) (h' : SquareComm m m' i₁ i₂) :
    SquareComm (F.compOver n m) (F.compOver n' m') i i₂ :=
  (h.sqVPaste h').of_legsComm_iso (Iso.refl _) (F.mapComp r s).symm
    (OverCell.compOver_legsComm n m) (OverCell.compOver_legsComm n' m')

/-- Commuting squares commute after their first leg is replaced. -/
theorem core_squareCommLeg {u u₂ : o ⟶ o'} {v : p ⟶ p'} {x y : o ⟶ p} {x' y' : o' ⟶ p'}
    {S : u₂ ≫ x' ≅ x ≫ v} {T : u₂ ≫ y' ≅ y ≫ v} {e : x ⟶ y} {e' : x' ⟶ y'} (κ : u ≅ u₂)
    (h : SquareComm S T e e') :
    SquareComm (whiskerRightIso κ x' ≪≫ S) (whiskerRightIso κ y' ≪≫ T) e e' := by
  unfold SquareComm at *
  simp only [Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
  rw [whisker_exchange_assoc, h]

/-- Two squares that commute up to unit squares, with the unit squares pasted on. -/
theorem core_commUnits {u u₂ : o ⟶ o'} {v v₂ : p ⟶ p'} {r : q ⟶ q'} {x : o ⟶ p} {x' : o' ⟶ p'}
    {t : p ⟶ p} {t' : p' ⟶ p'} {S : u ≫ x' ≅ x ≫ v} {κ₂ : v ≅ v₂} {nF : v ≫ t' ≅ t ≫ v₂}
    {i : t ≅ 𝟙 p} {i' : t' ≅ 𝟙 p'} (hF : IsUnitSquare nF.hom κ₂.hom i i') {κ : u ≅ u₂}
    {nA : u ≫ 𝟙 o' ≅ 𝟙 o ≫ u₂} (hA : IsUnitSquare nA.hom κ.hom (Iso.refl _) (Iso.refl _))
    {y₁ y₀ : o ⟶ q} {y₁' y₀' : o' ⟶ q'} {W : u₂ ≫ y₁' ≅ y₁ ≫ r} {T : u₂ ≫ y₀' ≅ y₀ ≫ r}
    {e : y₁ ≅ y₀} {e' : y₁' ≅ y₀'} (hW : SquareComm W T e.hom e'.hom) {y₂ : q ⟶ p} {y₂' : q' ⟶ p'}
    {R : r ≫ y₂' ≅ y₂ ≫ v₂} {s : x ≅ y₀ ≫ y₂} {s' : x' ≅ y₀' ≫ y₂'}
    (h : SquareComm (S ≪≫ whiskerLeftIso x κ₂) (whiskerRightIso κ _ ≪≫ pasteNat T R) s.hom s'.hom) :
    SquareComm (pasteNat S nF) (pasteNat nA (pasteNat W R))
      (whiskerLeftIso x i ≪≫ ρ_ x ≪≫ s ≪≫ (λ_ _ ≪≫ whiskerRightIso e y₂).symm).hom
      (whiskerLeftIso x' i' ≪≫ ρ_ x' ≪≫ s' ≪≫ (λ_ _ ≪≫ whiskerRightIso e' y₂').symm).hom := by
  have h₁ := core_pasteUnit_right S hF
  have h₂ := core_pasteUnit_left hA (pasteNat W R)
  have h₃ := core_squareCommLeg κ (hW.whiskerRight R)
  have h₄ := SquareComm.inv (λ_ _ ≪≫ whiskerRightIso e y₂) (λ_ _ ≪≫ whiskerRightIso e' y₂')
    (n₁ := pasteNat nA (pasteNat W R)) (n₂ := whiskerRightIso κ _ ≪≫ pasteNat T R)
    (by simpa using h₂.comp h₃)
  simpa using h₁.comp (h.comp h₄)

end Plain

open HigherFusion.LinearModuleEnd (cellApp cellIso)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (X : HalfBraided (LinearModuleEnd.monoidal k A))

/-- The pseudofunctor of a half-braided endofunctor with its exchange with the endofunctors. -/
def sharpData : ModuleTwoFunctorData (evalModule k A) (evalModule k A) where
  toPseudofunctor := X.obj.1.toPseudofunctor
  χ := sharpTrans X
  χ_isEquivalence := isPseudonaturalEquivalence_sharpTrans X

/-- The associativity cells: the half-braiding at a composite. -/
def sharpAssoc (G H : LinearModuleEnd k A) (m : M) : (sharpData X).AssocCell G H m :=
  whiskerLeftIso _ (X.obj.1.mapId _) ≪≫ ρ_ _ ≪≫ sharpSplit X H G m ≪≫
    (λ_ _ ≪≫ whiskerRightIso (ρ_ _) _).symm

variable {G G' H H' : LinearModuleEnd k A}

/-- The exchange with a tensor product of transformations, split. -/
theorem sharpNat_tensor (f : G ⟶ G') (g : H ⟶ H') {m m' : M} (x : m ⟶ m') :
    SquareComm (sharpNat X ((OppEnd.monoidal k A).tensorHom f g) x ≪≫
        whiskerLeftIso _ (X.obj.1.map₂Iso (evalAssocIso k A f g x)))
      (whiskerRightIso (evalAssocIso k A f g (X.obj.1.map x)) _ ≪≫
        pasteNat (sqVPaste (G.1.toPseudofunctor.mapSquare (sharpNat X g x))
          (f.hom.trans.naturality (sharpApp X H' m')).symm)
          (sharpNat X f (H.1.map x ≫ g.hom.trans.app m')))
      (sharpSplit X H G m).hom (sharpSplit X H' G' m').hom := by
  let F := X.obj.1.toPseudofunctor
  let η := (X.braiding.app G).hom.trans
  let χ (n : M) := G.1.map (sharpApp X H n) ≫ sharpApp X G (H.1.obj n)
  let A₁ : G.1.map (H.1.map (F.map x)) ≫ χ m' ≅ χ m ≫ F.map (G.1.map (H.1.map x)) :=
    pasteNat (G.1.toPseudofunctor.mapSquare ((X.braiding.app H).hom.trans.naturality x))
      (η.naturality (H.1.map x))
  let A₂ : G.1.map (g.hom.trans.app (F.obj m')) ≫
        (G.1.map (sharpApp X H' m') ≫ sharpApp X G (H'.1.obj m')) ≅
      χ m' ≫ F.map (G.1.map (g.hom.trans.app m')) :=
    pasteNat (G.1.toPseudofunctor.mapSquare (sharpSquare X g m'))
      (η.naturality (g.hom.trans.app m'))
  let A₃ := pasteNat (f.hom.trans.naturality (sharpApp X H' m')).symm
    (sharpSquare X f (H'.1.obj m'))
  have h : F.OverCell (F.compOver A₁ (F.compOver A₂ A₃)) _ _ _ :=
    (OverCell.associator_inv (F := F) A₁ A₂ A₃).comp ((OverCell.inv (t := G.1.mapComp _ _)
      (s := G.1.mapComp _ _) (overCell_image_comp (F := F) (F' := F) (G := G.1.toPseudofunctor)
        (H := G.1.toPseudofunctor) η ((X.braiding.app H).hom.trans.naturality x)
          (sharpSquare X g m'))).whiskerRight A₃)
  exact core_squareCommLegs (squareComm_compOver F (sharpSplit_naturality X H G x)
    (sharpSplit_square X g f m')) ((congrArg (fun N => _ ≫ Iso.hom N)
      (compOver_pasteNat (F' := F) _ _ _ _).symm).trans h)

/-- The associativity cells are natural. -/
theorem sharpAssoc_naturality {m m' : M} (f : G ⟶ G') (g : H ⟶ H') (x : m ⟶ m') :
    (evalModule k A).actHom ((OppEnd.monoidal k A).tensorHom f g) (X.obj.1.map x) ◁
          (sharpAssoc X G' H' m').hom ≫
        (pasteNat ((evalModule k A).assocNat f g (X.obj.1.map x))
          (pasteNat ((evalModule k A).actNat (idNat f) ((sharpData X).χNat g x))
            ((sharpData X).χNat f ((evalModule k A).actHom g x)))).hom =
      (pasteNat ((sharpData X).χNat ((OppEnd.monoidal k A).tensorHom f g) x)
          ((sharpData X).toPseudofunctor.mapSquare ((evalModule k A).assocNat f g x))).hom ≫
        (sharpAssoc X G H m).hom ▷
          X.obj.1.map ((evalModule k A).actHom f ((evalModule k A).actHom g x)) := by
  have e (n : M) : (X.obj.1.map₂Iso (Iso.refl (𝟙 n)) ≪≫ X.obj.1.mapId n).hom =
      (X.obj.1.mapId n).hom :=
    (congrArg (· ≫ _) (X.obj.1.map₂_id (𝟙 n))).trans (Category.id_comp _)
  exact core_commUnits (Q := M)
    (((isUnitSquare_assocNat k A f g x).map X.obj.1.toPseudofunctor).congr rfl (e _) (e _))
    (isUnitSquare_assocNat k A f g (X.obj.1.map x)) (squareComm_actNat k A f (sharpNat X g x))
    (sharpNat_tensor X f g x)

end FurtherProofs.EmergentFermions

end
