/-
Cells that commute with trivialised double half-braidings.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.TrivialisedRetract
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.PassingTensor

/-!
# Cells and trivialised double half-braidings

Let `σ : Y ⟶ Y'` be a 1-morphism of the centre, and let the double half-braidings of `X` and of `X'`
with `Y` and with `Y'` be trivialised so that the trivialisations commute with `σ`. Cells over a
1-morphism `X ⟶ X'` at `Y` and at `Y'` that commute with the trivialisations commute with `σ`.

## Main result

* `FurtherProofs.EmergentFermions.cellsCommute_of_trivialised`
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

/-- Squares that commute with trivialisations at all their corners commute with each other. -/
theorem squareComm_of_trivialised {B : Type*} [Bicategory B] {p q p' q' : B} {u : p ⟶ q}
    {v : p' ⟶ q'} {l : p ⟶ p'} {l' : q ⟶ q'} {P : p ⟶ p} {P' : q ⟶ q} {Q : p' ⟶ p'}
    {Q' : q' ⟶ q'} {N : u ≫ P' ≅ P ≫ u} {N₁ : v ≫ Q' ≅ Q ≫ v} {L : l ≫ Q ≅ P ≫ l}
    {L' : l' ≫ Q' ≅ P' ≫ l'} {t : P ≅ 𝟙 p} {t' : P' ≅ 𝟙 q} {s : Q ≅ 𝟙 p'} {s' : Q' ≅ 𝟙 q'}
    (hN : SquareComm N (idNat u) t.hom t'.hom) (hN₁ : SquareComm N₁ (idNat v) s.hom s'.hom)
    (hL : SquareComm L (idNat l) t.hom s.hom) (hL' : SquareComm L' (idNat l') t'.hom s'.hom)
    (i : l ≫ v ≅ u ≫ l') : SquareComm (pasteNat i L') (pasteNat L i) N.hom N₁.hom := by
  have e : N.hom = u ◁ t'.hom ≫ (idNat u).hom ≫ t.inv ▷ u := by
    rw [← Category.assoc, hN, Category.assoc, hom_inv_whiskerRight, Category.comp_id]
  have e₁ : N₁.hom = v ◁ s'.hom ≫ (idNat v).hom ≫ s.inv ▷ v := by
    rw [← Category.assoc, hN₁, Category.assoc, hom_inv_whiskerRight, Category.comp_id]
  rw [e, e₁]
  exact (hL'.whiskerLeft i).comp
    (((SquareComm.rightUnitor_hom _).comp (SquareComm.leftUnitor_inv _)).comp
      ((hL.inv t s).whiskerRight i))

variable {M : Type u} [Bicategory.{w, v} M] {C : MonoidalBicategory M} {X X' Y Y' : HalfBraided C}

/-- **Cells that commute with trivialised double half-braidings commute with a 1-morphism of the
centre with which the trivialisations commute.** -/
theorem cellsCommute_of_trivialised {s : X.obj ⟶ X'.obj} (σ : Y ⟶ Y')
    {γ : CellAt X.braiding.app X'.braiding.app s Y.obj}
    {γ' : CellAt X.braiding.app X'.braiding.app s Y'.obj}
    {t : X.braiding.app Y.obj ≫ Y.braiding.app X.obj ≅ 𝟙 _}
    {t' : X'.braiding.app Y.obj ≫ Y.braiding.app X'.obj ≅ 𝟙 _}
    {u : X.braiding.app Y'.obj ≫ Y'.braiding.app X.obj ≅ 𝟙 _}
    {u' : X'.braiding.app Y'.obj ≫ Y'.braiding.app X'.obj ≅ 𝟙 _}
    (h : SquareComm (pasteNat γ (Y.braiding.squares s)) (idNat _) t.hom t'.hom)
    (h' : SquareComm (pasteNat γ' (Y'.braiding.squares s)) (idNat _) u.hom u'.hom)
    (ht : SquareComm (squareAfter X σ) (idNat _) t.hom u.hom)
    (ht' : SquareComm (squareAfter X' σ) (idNat _) t'.hom u'.hom) :
    CellsCommute X.braiding.squares X'.braiding.squares (TwoHalfBraiding.Hom.hom σ) γ γ' := by
  have e : Bicategory.IsEquivalence (Y'.braiding.app X'.obj) := by
    obtain ⟨e, he⟩ := Y'.braiding.isEquivalence X'.obj
    exact show Bicategory.IsEquivalence (Y'.braiding.braid.app _) from
      he ▸ ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩
  exact SquareComm.of_pasteNat_cube_right e
    (SquareComm.inv (Y.braiding.squares s).symm (Y'.braiding.squares s).symm
      (SquareComm.transpose _ _ _ _ _ _ (TwoHalfBraiding.Hom.natural σ s)))
    (squareComm_of_trivialised h h' ht ht'
      (C.tensorInterchange s (TwoHalfBraiding.Hom.hom σ)).symm)

end FurtherProofs.EmergentFermions
