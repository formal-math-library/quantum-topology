/-
Cells between the passings of half-braided endofunctors.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.PassTransformation

/-!
# Cells between the passings of half-braided endofunctors

Half-braided endofunctors `X` and `X'` of a module 2-category are module 2-functors over the
endofunctors, and both pass every other module 2-functor `Y` over the endofunctors. Let `t` be a
module transformation between them. Squares which compare `t` before and after passing `Y` are a
module modification if and only if they lie over the squares of `t` with the endofunctors.

* `FurtherProofs.EmergentFermions.overCell_exchange_iff`: the exchange of `Y` lies over a cell
  between half-braidings if and only if it lies over the square of the cell.
* `FurtherProofs.EmergentFermions.passCellApp`: a square as the component of a cell.
* `FurtherProofs.EmergentFermions.passCellApp_module_iff`: when these are a module modification.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] {E : Type u₁} [Bicategory.{w₁, v₁} E]

/-- Cells lie over a commuting square of 1-morphisms if and only if they commute with the squares of
its sides. -/
theorem core_cellModule_iff {F : D ⥤ᵖ E} {o₁ o₂ o₃ o₄ q₁ q₂ q₃ q₄ : E} {p₁ p₂ p₃ p₄ : D}
    {f : o₁ ⟶ o₂} {t : o₁ ⟶ o₃} {t' : o₂ ⟶ o₄} {f' : o₃ ⟶ o₄} {x₁ : o₁ ⟶ q₁} {x₂ : o₂ ⟶ q₂}
    {x₃ : o₃ ⟶ q₃} {x₄ : o₄ ⟶ q₄} {h₁ : q₁ ⟶ F.obj p₁} {h₂ : q₂ ⟶ F.obj p₂} {h₃ : q₃ ⟶ F.obj p₃}
    {h₄ : q₄ ⟶ F.obj p₄} {g : q₁ ⟶ q₂} {g' : q₃ ⟶ q₄} {φ : p₁ ⟶ p₂} {s : p₁ ⟶ p₃} {s' : p₂ ⟶ p₄}
    {φ' : p₃ ⟶ p₄} {c : f ≫ t' ≅ t ≫ f'} {c₀ : φ ≫ s' ≅ s ≫ φ'} {N₁ : f ≫ x₂ ≅ x₁ ≫ g}
    {N₂ : g ≫ h₂ ≅ h₁ ≫ F.map φ} {N₃ : f' ≫ x₄ ≅ x₃ ≫ g'} {N₄ : g' ≫ h₄ ≅ h₃ ≫ F.map φ'}
    {S : t ≫ x₃ ≫ h₃ ≅ (x₁ ≫ h₁) ≫ F.map s} {S' : t' ≫ x₄ ≫ h₄ ≅ (x₂ ≫ h₂) ≫ F.map s'} :
    LegsComm (sqVPaste (pasteNat c N₃) (invertSquare S'))
        (sqVPaste (invertSquare S) (pasteNat N₂ (F.mapSquare c₀))) N₁.hom N₄.hom ↔
      F.OverCell (F.compOver (pasteNat N₁ N₂) S') (F.compOver S (pasteNat N₃ N₄)) c.hom c₀.hom := by
  let L := c.hom ▷ (x₄ ≫ h₄) ⊗≫ t ◁ (pasteNat N₃ N₄).hom ⊗≫ S.hom ▷ F.map φ' ⊗≫
    𝟙 ((x₁ ≫ h₁) ≫ F.map s ≫ F.map φ')
  let R := 𝟙 ((f ≫ t') ≫ x₄ ≫ h₄) ⊗≫ f ◁ S'.hom ⊗≫ (pasteNat N₁ N₂).hom ▷ F.map s' ⊗≫
    (x₁ ≫ h₁) ◁ (F.mapSquare c₀).hom ⊗≫ 𝟙 ((x₁ ≫ h₁) ≫ F.map s ≫ F.map φ')
  have e₁ : F.OverCell (F.compOver (pasteNat N₁ N₂) S') (F.compOver S (pasteNat N₃ N₄)) c.hom
      c₀.hom ↔ L = R := by
    rw [← cancel_mono ((x₁ ≫ h₁) ◁ (F.mapComp s φ').inv)]
    simp only [Pseudofunctor.OverCell, LegsComm, Pseudofunctor.compOver, sqVPaste, Iso.trans_hom,
      Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
    refine Eq.congr ?_ ?_
    · simp only [L]; bicategory
    · simp only [R, Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom,
        PrelaxFunctor.map₂Iso_hom]
      calc
        _ = 𝟙 ((f ≫ t') ≫ x₄ ≫ h₄) ⊗≫ f ◁ S'.hom ⊗≫ (pasteNat N₁ N₂).hom ▷ F.map s' ⊗≫
              (x₁ ≫ h₁) ◁ ((F.mapComp φ s').inv ≫ F.map₂ c₀.hom) := by bicategory
        _ = 𝟙 ((f ≫ t') ≫ x₄ ≫ h₄) ⊗≫ f ◁ S'.hom ⊗≫ (pasteNat N₁ N₂).hom ▷ F.map s' ⊗≫
              (x₁ ≫ h₁) ◁ ((F.mapComp φ s').inv ≫ F.map₂ c₀.hom ≫
                (F.mapComp s φ').hom ≫ (F.mapComp s φ').inv) := by rw [Iso.hom_inv_id]; bicategory
        _ = _ := by bicategory
  let a : (f ≫ x₂) ≫ h₂ ≫ F.map s' ≅ (f ≫ t') ≫ x₄ ≫ h₄ := α_ _ _ _ ≪≫
    whiskerLeftIso f (invertSquare S' ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm
  let b : (x₁ ≫ h₁) ≫ F.map s ≫ F.map φ' ≅ (t ≫ x₃) ≫ h₃ ≫ F.map φ' := (α_ _ _ _).symm ≪≫
    whiskerRightIso (S.symm ≪≫ (α_ _ _ _).symm) _ ≪≫ α_ _ _ _
  rw [e₁, eq_comm, ← cancel_epi a.hom, ← cancel_mono b.hom]
  simp only [LegsComm, invertSquare, sqVPaste, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom]
  refine Eq.congr ?_ ?_
  · simp only [a, b, R]
    calc
      _ = 𝟙 _ ⊗≫ f ◁ (S'.inv ≫ S'.hom) ⊗≫ (pasteNat N₁ N₂).hom ▷ F.map s' ⊗≫
            (x₁ ≫ h₁) ◁ (F.mapSquare c₀).hom ⊗≫ S.inv ▷ F.map φ' ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]
        simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
        bicategory
      _ = _ := by
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
  · simp only [a, b, L]
    calc
      _ = 𝟙 _ ⊗≫ f ◁ S'.inv ⊗≫ c.hom ▷ (x₄ ≫ h₄) ⊗≫ t ◁ (pasteNat N₃ N₄).hom ⊗≫
            (S.hom ≫ S.inv) ▷ F.map φ' ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]
        simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
        bicategory
      _ = _ := by
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

/-- A cell between composites commutes with their squares if and only if it does after its sides
are read. -/
theorem core_legsRead_iff (G : D ⥤ᵖ E) {a b b' c : D} {o p p' q : E} {u u' : a ⟶ b} {v : b ⟶ c}
    {w : a ⟶ b'} {z z' : b' ⟶ c} {m m' : o ⟶ p} {f : p ⟶ q} {g : o ⟶ p'} {l l' : p' ⟶ q}
    {e : G.obj a ⟶ o} {e₁ : G.obj b ⟶ p} {e₁' : G.obj b' ⟶ p'} {e₂ : G.obj c ⟶ q}
    {S : G.map u ≫ e₁ ≅ e ≫ m} {S' : G.map u' ≫ e₁ ≅ e ≫ m'} {T : G.map v ≫ e₂ ≅ e₁ ≫ f}
    {P : G.map w ≫ e₁' ≅ e ≫ g} {Q : G.map z ≫ e₂ ≅ e₁' ≫ l} {Q' : G.map z' ≫ e₂ ≅ e₁' ≫ l'}
    {K : G.map (u ≫ v) ≫ e₂ ≅ e ≫ m ≫ f} {K' : G.map (w ≫ z) ≫ e₂ ≅ e ≫ g ≫ l} {r : u ≅ u'}
    {r' : m ≅ m'} {i : z ≅ z'} {i' : l ≅ l'} {n : u' ≫ v ≅ w ≫ z'} {n' : m' ≫ f ≅ g ≫ l'}
    (hK : LegsComm K (sqVPaste S T) (G.mapComp u v).hom (𝟙 _))
    (hS : LegsComm S S' (G.map₂ r.hom) r'.hom) (hQ : LegsComm Q Q' (G.map₂ i.hom) i'.hom)
    (hK' : LegsComm K' (sqVPaste P Q) (G.mapComp w z).hom (𝟙 _)) :
    LegsComm K K' (G.map₂ (whiskerRightIso r v ≪≫ n ≪≫ whiskerLeftIso w i.symm).hom)
        (whiskerRightIso r' f ≪≫ n' ≪≫ whiskerLeftIso g i'.symm).hom ↔
      LegsComm (sqVPaste S' T) (sqVPaste P Q') (G.mapSquare n).hom n'.hom := by
  let s := G.mapComp u v ≪≫ whiskerRightIso (G.map₂Iso r) (G.map v)
  let t := G.mapComp w z ≪≫ whiskerLeftIso (G.map w) (G.map₂Iso i)
  have h₁ : LegsComm K (sqVPaste S' T) s.hom (whiskerRightIso r' f).hom :=
    (hK.comp (hS.sqVPaste (LegsComm.refl T))).of_eq (by simp [s]) (by simp)
  have h₂ : LegsComm K' (sqVPaste P Q') t.hom (whiskerLeftIso g i').hom :=
    (hK'.comp ((LegsComm.refl P).sqVPaste hQ)).of_eq (by simp [t]) (by simp)
  have e : G.map₂ (whiskerRightIso r v ≪≫ n ≪≫ whiskerLeftIso w i.symm).hom =
      s.hom ≫ (G.mapSquare n).hom ≫ t.inv := by simp [s, t, Pseudofunctor.mapSquare]
  rw [e]
  exact ⟨fun h ↦ ((LegsComm.inv _ _ h₁).comp (h.comp h₂)).of_eq (by simp) (by simp),
    fun h ↦ (h₁.comp (h.comp (LegsComm.inv _ _ h₂))).of_eq rfl (by simp)⟩

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  {X X' : HalfBraided (LinearModuleEnd.monoidal k A)}

/-- The exchange of a module 2-functor lies over a cell between half-braidings if and only if it
lies over the square of the cell. -/
theorem overCell_exchange_iff (p : X.obj ⟶ X'.obj)
    (Y : ModuleTwoFunctor (evalModule k A) (evalModule k A)) (G : LinearModuleEnd k A) (m : M)
    {t : ((LinearModuleEnd.monoidal k A).tensorHom p (𝟙 G) ≫
        X'.braiding.app G).hom.trans.app (Y.obj m) ⟶ (X.braiding.app G ≫
          (LinearModuleEnd.monoidal k A).tensorHom (𝟙 G) p).hom.trans.app (Y.obj m)}
    {s : ((LinearModuleEnd.monoidal k A).tensorHom p (𝟙 G) ≫ X'.braiding.app G).hom.trans.app m ⟶
      (X.braiding.app G ≫ (LinearModuleEnd.monoidal k A).tensorHom (𝟙 G) p).hom.trans.app m}
    {t₀ : G.1.map (p.hom.trans.app (Y.obj m)) ≫ sharpApp X' G (Y.obj m) ⟶
      sharpApp X G (Y.obj m) ≫ p.hom.trans.app (G.1.obj (Y.obj m))}
    {s₀ : G.1.map (p.hom.trans.app m) ≫ sharpApp X' G m ⟶
      sharpApp X G m ≫ p.hom.trans.app (G.1.obj m)}
    (ht : Reads t (readComp (OppEnd.readLeft k A G p (Y.obj m)) (Iso.refl _))
      (readComp (Iso.refl _) (OppEnd.readRight k A p G (Y.obj m))) t₀)
    (hs : Reads s (readComp (OppEnd.readLeft k A G p m) (Iso.refl _))
      (readComp (Iso.refl _) (OppEnd.readRight k A p G m)) s₀) :
    Y.toPseudofunctor.OverCell
        (exchangeSquare Y ((LinearModuleEnd.monoidal k A).tensorHom p (𝟙 G) ≫
          X'.braiding.app G) m)
        (exchangeSquare Y (X.braiding.app G ≫
          (LinearModuleEnd.monoidal k A).tensorHom (𝟙 G) p) m) t s ↔
      Y.toPseudofunctor.OverCell
        (Y.toPseudofunctor.compOver (exchangeImage Y G (exchangeSquare Y p m))
          (passedSquare X' Y G m))
        (Y.toPseudofunctor.compOver (passedSquare X Y G m) (exchangeAt Y p (Y.χApp G m)))
        t₀ s₀ := by
  have hp (X : HalfBraided (LinearModuleEnd.monoidal k A)) :=
    (readsOver_iff_squareComm (F := Y.toPseudofunctor)).2 (conjSquare_squareComm
      (exchangeSquare Y (X.braiding.app G) m) (exchangeSplit Y G X.obj m)
      (exchangeSplit Y X.obj G m))
  rw [exchangeSquare_comp, exchangeSquare_comp]
  exact ((readsOver_exchangeSquare_left Y G p m).compOver (F := Y.toPseudofunctor)
    (hp X')).overCell_iff (F := Y.toPseudofunctor) ((hp X).compOver
      (F := Y.toPseudofunctor) (readsOver_exchangeSquare_right Y p G m)) ht hs

variable {t : sharpObj X ⟶ sharpObj X'} (Y : LinearModuleEnd k (evalModule k A))

/-- A square between the passings as a cell over a 1-morphism. -/
def passCellApp {m : M} (σ : t.hom.trans.app (Y.1.obj m) ≫ Y.1.χApp X'.obj m ≅
      Y.1.χApp X.obj m ≫ Y.1.map (t.hom.trans.app m)) :
    ((OppEnd.monoidal k (evalModule k A)).tensorHom t (𝟙 Y) ≫ passMap X' Y).hom.trans.app m ≅
      (passMap X Y ≫
        (OppEnd.monoidal k (evalModule k A)).tensorHom (𝟙 Y) t).hom.trans.app m :=
  whiskerRightIso (OppEnd.readRight k (evalModule k A) t Y m) _ ≪≫ σ ≪≫
    whiskerLeftIso _ (OppEnd.readLeft k (evalModule k A) Y t m).symm

/-- Squares between the passings make a module modification if and only if they lie over the squares
of the 1-morphism. -/
theorem passCellApp_module_iff {G : LinearModuleEnd k A} {m : M}
    (σ : t.hom.trans.app (Y.1.obj m) ≫ Y.1.χApp X'.obj m ≅
      Y.1.χApp X.obj m ≫ Y.1.map (t.hom.trans.app m))
    (σ' : t.hom.trans.app (Y.1.obj (G.1.obj m)) ≫ Y.1.χApp X'.obj (G.1.obj m) ≅
      Y.1.χApp X.obj (G.1.obj m) ≫ Y.1.map (t.hom.trans.app (G.1.obj m)))
    {c : G.1.map (t.hom.trans.app (Y.1.obj m)) ≫ sharpApp X' G (Y.1.obj m) ≅
      sharpApp X G (Y.1.obj m) ≫ t.hom.trans.app (G.1.obj (Y.1.obj m))}
    (hc : actionSquare t.hom G (Y.1.obj m) = c)
    {c₀ : G.1.map (t.hom.trans.app m) ≫ sharpApp X' G m ≅
      sharpApp X G m ≫ t.hom.trans.app (G.1.obj m)} (hc₀ : actionSquare t.hom G m = c₀) :
    LegsComm (actionSquare ((OppEnd.monoidal k (evalModule k A)).tensorHom t (𝟙 Y) ≫
          passMap X' Y).hom G m)
        (actionSquare (passMap X Y ≫
          (OppEnd.monoidal k (evalModule k A)).tensorHom (𝟙 Y) t).hom G m)
        (G.1.map₂ (passCellApp Y σ).hom) (passCellApp Y σ').hom ↔
      Y.1.toPseudofunctor.OverCell
        (Y.1.toPseudofunctor.compOver (exchangeImage Y.1 G σ) (passedSquare X' Y.1 G m))
        (Y.1.toPseudofunctor.compOver (passedSquare X Y.1 G m)
          (pasteNat (t.hom.trans.naturality (Y.1.χApp G m)).symm σ'))
        c.hom c₀.hom := by
  subst hc hc₀
  refine (core_legsRead_iff (D := M) (E := M) G.1.toPseudofunctor
    (actionSquare_comp _ (passMap X' Y).hom G m) (actionSquare_tensorRight t Y G m)
    (actionSquare_tensorLeft Y t G m) (actionSquare_comp (passMap X Y).hom _ G m)).trans ?_
  rw [actionSquare_passMap, actionSquare_passMap]
  exact core_cellModule_iff (F := Y.1.toPseudofunctor)

end FurtherProofs.EmergentFermions

end
