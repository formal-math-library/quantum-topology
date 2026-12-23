/-
Endofunctors acting on squares by evaluation.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.TensorSquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.EvaluationCells

/-!
# Endofunctors acting on squares

A transformation `f : G ⟶ G'` of endofunctors acts on a square by the image of the square under `G`
and the naturality of `f`. Squares between identities drop out of pastings.

* `FurtherProofs.EmergentFermions.squareComm_actNat`: the action on a square.
* `FurtherProofs.EmergentFermions.core_pasteUnit_left`,
  `FurtherProofs.EmergentFermions.core_pasteUnit_right`: squares between identities.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {o p o' p' : Q}

/-- Pasting a unit square on the right is whiskering its 2-morphism. -/
theorem core_pasteUnit_right {u : o ⟶ o'} {x : o ⟶ p} {x' : o' ⟶ p'} {v w : p ⟶ p'} {t : p ⟶ p}
    {t' : p' ⟶ p'} (S : u ≫ x' ≅ x ≫ v) {n : v ≫ t' ≅ t ≫ w} {κ : v ≅ w} {e : t ≅ 𝟙 p}
    {e' : t' ≅ 𝟙 p'} (h : IsUnitSquare n.hom κ.hom e e') :
    SquareComm (pasteNat S n) (S ≪≫ whiskerLeftIso x κ) (whiskerLeftIso x e ≪≫ ρ_ x).hom
      (whiskerLeftIso x' e' ≪≫ ρ_ x').hom := by
  unfold SquareComm
  unfold IsUnitSquare at h
  simp only [pasteNat, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  symm
  calc
    _ = 𝟙 _ ⊗≫ S.hom ▷ t' ⊗≫ x ◁ (n.hom ≫ e.hom ▷ w ≫ (λ_ w).hom) := by bicategory
    _ = 𝟙 _ ⊗≫ (S.hom ▷ t' ≫ (x ≫ v) ◁ e'.hom) ⊗≫ x ◁ κ.hom := by rw [h]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- Pasting a unit square on the left is whiskering its 2-morphism. -/
theorem core_pasteUnit_left {u v : o ⟶ o'} {t : o ⟶ o} {t' : o' ⟶ o'} {x : o ⟶ p} {x' : o' ⟶ p'}
    {w : p ⟶ p'} {n : u ≫ t' ≅ t ≫ v} {κ : u ≅ v} {e : t ≅ 𝟙 o}
    {e' : t' ≅ 𝟙 o'} (h : IsUnitSquare n.hom κ.hom e e') (S : v ≫ x' ≅ x ≫ w) :
    SquareComm (pasteNat n S) (whiskerRightIso κ x' ≪≫ S) (whiskerRightIso e x ≪≫ λ_ x).hom
      (whiskerRightIso e' x' ≪≫ λ_ x').hom := by
  unfold SquareComm
  unfold IsUnitSquare at h
  simp only [pasteNat, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  symm
  calc
    _ = 𝟙 _ ⊗≫ n.hom ▷ x' ⊗≫ (t ◁ S.hom ≫ e.hom ▷ (x ≫ w)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (n.hom ≫ e.hom ▷ v ≫ (λ_ v).hom) ▷ x' ⊗≫ S.hom := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [h]; bicategory

end Plain

open FarTopology.Fusion.OppEnd (core_readSquareLeft)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- An endofunctor acts on a square by its image and its naturality. -/
theorem squareComm_actNat {G G' : LinearModuleEnd k A} (f : G ⟶ G') {m m' n n' : M} {x : m ⟶ m'}
    {x' : n ⟶ n'} {y : m ⟶ n} {y' : m' ⟶ n'} (τ : x ≫ y' ≅ y ≫ x') :
    SquareComm ((evalData k A).actNat (idNat f) τ)
      (sqVPaste (G.1.toPseudofunctor.mapSquare τ) (f.hom.trans.naturality y').symm)
      (ρ_ (G.1.map y)).hom (ρ_ (G'.1.map y')).hom := by
  let E := evalComp k A (X := (G, m)) (Y := (G', m')) (Z := (G', n')) (f ×ₘ x) (𝟙 G' ×ₘ y')
  have h : E.hom ≫ ((evalData k A).actNat (idNat f) τ).hom ≫
      (readComp (ρ_ (G.1.map y)) (Iso.refl (G.1.map x' ≫ f.hom.trans.app n'))).hom =
    E.hom ≫ (readComp (Iso.refl (G.1.map x ≫ f.hom.trans.app m')) (ρ_ (G'.1.map y'))).hom ≫
      (sqVPaste (G.1.toPseudofunctor.mapSquare τ) (f.hom.trans.naturality y').symm).hom := by
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (evalComp_actNat k A (idNat f) τ)).trans (core_readSquareLeft (u := f.hom.trans.app m')
        (u' := f.hom.trans.app n') (G.1.mapComp x y') (G.1.mapComp y x')
        (G.1.toPseudofunctor.map₂Iso τ) (f.hom.trans.naturality y')))
  have h' := (cancel_epi _).1 h
  simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
    id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id] at h'
  exact h'.symm

end FurtherProofs.EmergentFermions

end
