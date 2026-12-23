/-
The cells over the identity at the actions of tensor products.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.BackCross
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.RestBackCell

/-!
# Cells over the identity and tensor products

The cells over the identity at the actions of two objects, pasted, are the cell at the action of
their tensor product.

* `FurtherProofs.EmergentFermions.restBackCell_tensor`: this compatibility.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory (pasteNat)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₁} [Bicategory.{w₁, v₁} Q] {R : Type u₂} [Bicategory.{w₂, v₂} R]

/-- The image of an isomorphism next to identities. -/
theorem core_mapBox (T : R ⥤ᵖ Q) {r s : R} {x y : r ⟶ s} {t : s ⟶ s} (β : x ≅ y) (i : t ≅ 𝟙 s) :
    (T.mapSquare (λ_ x ≪≫ β ≪≫ (ρ_ y).symm ≪≫ whiskerLeftIso y i.symm)).hom =
      (T.mapId r).hom ▷ T.map x ≫ (λ_ _).hom ≫ T.map₂ β.hom ≫ (ρ_ _).inv ≫
        T.map y ◁ (T.map₂Iso i ≪≫ T.mapId s).inv := by
  have hr : T.map₂ (ρ_ y).inv = (ρ_ (T.map y)).inv ≫ T.map y ◁ (T.mapId s).inv ≫
      (T.mapComp y (𝟙 s)).inv := by
    rw [← cancel_epi (T.map₂ (ρ_ y).hom), ← T.map₂_comp, Iso.hom_inv_id, T.map₂_id,
      T.map₂_right_unitor]
    simp
  simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    T.map₂_comp, T.map₂_left_unitor, hr, whiskerLeftIso_hom, T.map₂_whisker_left]
  simp

/-- Pasting two isomorphisms next to identities. -/
theorem core_pasteBoxes (T : R ⥤ᵖ Q) {o : Q} {r s : R} {x y : o ⟶ T.obj r} {x₂ y₂ : r ⟶ s}
    {t : s ⟶ s} (β : x ≅ y) (β₂ : x₂ ≅ y₂) (i : t ≅ 𝟙 s) :
    (pasteNat (λ_ x ≪≫ β ≪≫ (ρ_ y).symm ≪≫ whiskerLeftIso y (T.mapId r).symm)
      (T.mapSquare (λ_ x₂ ≪≫ β₂ ≪≫ (ρ_ y₂).symm ≪≫ whiskerLeftIso y₂ i.symm))).hom =
      (λ_ (x ≫ T.map x₂)).hom ≫ (β.hom ▷ T.map x₂ ≫ y ◁ T.map₂ β₂.hom) ≫
        (ρ_ (y ≫ T.map y₂)).inv ≫ (y ≫ T.map y₂) ◁ (T.map₂Iso i ≪≫ T.mapId s).inv := by
  simp only [pasteNat, Iso.trans_hom, whiskerLeftIso_hom, core_mapBox, whiskerRightIso_hom,
    Iso.symm_hom]
  simp

/-- An isomorphism of squares, next to identities. -/
theorem core_boxSquare {o₁ o₂ p₁ p₂ : Q} {P₁ : o₁ ⟶ o₂} {P : p₁ ⟶ p₂} {x z y : o₁ ⟶ p₁}
    {x' y' : o₂ ⟶ p₂} {n : P₁ ≫ x' ≅ z ≫ P} {n₂ : P₁ ≫ y' ≅ y ≫ P} {s : z ≅ x} {e : y ≅ x}
    {e' : y' ≅ x'} (h : SquareComm n₂ (n ≪≫ whiskerRightIso s P) e.hom e'.hom) {d : x ⟶ y}
    (hd : d = e.inv) {t : p₁ ⟶ p₁} {t' : p₂ ⟶ p₂} {N : t ≫ P ≅ P ≫ t'} {i : t ≅ 𝟙 p₁}
    {i' : t' ≅ 𝟙 p₂}
    (hN : N.hom ≫ P ◁ i'.hom = i.hom ▷ P ≫ (λ_ P).hom ≫ (ρ_ P).inv) :
    SquareComm (pasteNat (idNat P₁) n) (pasteNat n₂ N.symm)
      ((λ_ z).hom ≫ s.hom ≫ d ≫ (ρ_ y).inv ≫ y ◁ i.inv)
      ((λ_ x').hom ≫ e'.inv ≫ (ρ_ y').inv ≫ y' ◁ i'.inv) := by
  subst hd
  have h₂ : SquareComm n (n ≪≫ whiskerRightIso s P) s.hom (𝟙 x') := by simp [SquareComm]
  have h₃ : SquareComm (idNat P) N.symm i.inv i'.inv := by
    have h : N.hom = i.hom ▷ P ≫ (λ_ P).hom ≫ (ρ_ P).inv ≫ P ◁ i'.inv := by
      rw [← cancel_mono (P ◁ i'.hom), hN]
      simp
    have h' : N = whiskerRightIso i P ≪≫ λ_ P ≪≫ (ρ_ P).symm ≪≫ whiskerLeftIso P i'.symm :=
      Iso.ext h
    subst h'
    simp [SquareComm, idNat]
  have h₄ := (SquareComm.leftUnitor_hom n).comp (h₂.comp ((SquareComm.inv e e' h).comp
    ((SquareComm.rightUnitor_inv n₂).comp (h₃.whiskerLeft n₂))))
  rwa [Category.id_comp] at h₄

/-- A 2-morphism from an identity and a composite that splits. -/
theorem core_splitBox {o p : Q} {x z w : o ⟶ p} {u : p ⟶ p} {s : z ≅ x} {t : w ≅ w}
    {q : 𝟙 o ≫ x ⟶ w ≫ u} {v : x ⟶ w ≫ u} {n : 𝟙 o ≫ z ⟶ w ≫ u}
    (h : 𝟙 o ◁ s.hom ≫ q = n ≫ t.hom ▷ u) (ht : t = Iso.refl w) (hq : q = (λ_ x).hom ≫ v) :
    n = (λ_ z).hom ≫ s.hom ≫ v := by
  subst ht hq
  simpa using h.symm

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]
  (X : HalfBraided (OppEnd.monoidal k (evalModule k A)))

/-- **The cells are compatible with tensor products.** -/
theorem restBackCell_tensor (a b : C)
    (r : CellAt (S := (OppEnd.monoidal k (evalModule k A)).toTensorAssociator)
      (sharpBraiding (restHalfBraided X)).app X.braiding.app (restBack X)
      ((OppEnd.monoidal k (evalModule k A)).tensorObj ((comm k A).obj a) ((comm k A).obj b)))
    (hr : CellsPaste (sharpBraiding (restHalfBraided X)).monoidality X.braiding.monoidality
      (restBackCell X a) (restBackCell X b) r) :
    CellsCommute (sharpBraiding (restHalfBraided X)).squares X.braiding.squares
      (pairPass k A a b) r (restBackCell X (MC.tensorObj a b)) := by
  refine (cellsCommute_iff k (evalModule k A) _ _ (pairPass k A a b) r _).2 fun m => ?_
  have h := (cellsPaste_iff k (evalModule k A) _ _ (restBackCell X a) (restBackCell X b) r).1 hr m
  rw [squareAt_restBackCell, squareAt_restBackCell] at h
  have h₁ := core_splitBox (Q := M) h (splitIso_passSplit _ _ _ m)
    ((core_pasteBoxes (R := M) (Q := M) (A.actBy a) (backCross X a (A.actObj b m)).symm
      (backCross X b m).symm ((A.actBy b).mapId (X.obj.1.obj m))))
  rw [natSquare_sharpBraiding, squareAt_restBackCell, h₁]
  exact core_boxSquare (Q := M) (backCross_tensor X a b m) (whisker_exchange
      (backCross X a (A.actObj b m)).inv ((A.actBy a).map₂ (backCross X b m).inv)).symm
    ((pairTrans A a b).naturality_id (X.obj.1.obj m))

end FurtherProofs.EmergentFermions

end
