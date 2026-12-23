/-
Involutive cells pass along equivalences.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.InvolutivePaste
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.UnitPasting

/-!
# Involutive cells pass along equivalences

A 1-morphism that commutes with cells over two composable 1-morphisms commutes with the composite
cells. So a cell at the source of an equivalence is involutive if the cell at its target is.

## Main results

* `FurtherProofs.EmergentFermions.squareComm_compCellAt`
* `FurtherProofs.EmergentFermions.exists_isInvolutive_of_isEquivalence`
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

section Families

variable {D : Type u} [Bicategory.{w, v} D] {S : TensorAssociator D} {a a' a'' : D}
  {h : BraidFamily S a} {h' : BraidFamily S a'} {h'' : BraidFamily S a''} {x x' : D}

/-- Composite cells along squares at a 1-morphism `g`, one for each of the three families. -/
theorem squareComm_compCellAt {g : x ⟶ x'}
    {N : S.tensorHom (𝟙 a) g ≫ h x' ≅ h x ≫ S.tensorHom g (𝟙 a)}
    {N' : S.tensorHom (𝟙 a') g ≫ h' x' ≅ h' x ≫ S.tensorHom g (𝟙 a')}
    {N'' : S.tensorHom (𝟙 a'') g ≫ h'' x' ≅ h'' x ≫ S.tensorHom g (𝟙 a'')} {f : a ⟶ a'}
    {f' : a' ⟶ a''} {γ : CellAt h h' f x} {γ' : CellAt h h' f x'} {δ : CellAt h' h'' f' x}
    {δ' : CellAt h' h'' f' x'}
    (h₁ : SquareComm (pasteNat (S.tensorInterchange f g).symm N')
      (pasteNat N (S.tensorInterchange g f)) γ.hom γ'.hom)
    (h₂ : SquareComm (pasteNat (S.tensorInterchange f' g).symm N'')
      (pasteNat N' (S.tensorInterchange g f')) δ.hom δ'.hom) :
    SquareComm (pasteNat (S.tensorInterchange (f ≫ f') g).symm N'')
      (pasteNat N (S.tensorInterchange g (f ≫ f'))) (compCellAt γ δ).hom
      (compCellAt γ' δ').hom := by
  have hr := rightComp_squareComm (S := S) (p := g) (idNat f).symm (idNat f').symm
  have hl := leftComp_inv_squareComm (S := S) (p := g) (idNat f).symm (idNat f').symm
  rw [pasteNat_idNat_symm, ← tensorInterchange_symm_eq, ← tensorInterchange_symm_eq,
    ← tensorInterchange_symm_eq] at hr
  rw [pasteNat_idNat_symm, ← tensorInterchange_eq, ← tensorInterchange_eq,
    ← tensorInterchange_eq] at hl
  simp only [compCellAt, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  exact (hr.whiskerRight N'').comp <| (SquareComm.associator_hom _ _ _).comp <|
    (h₂.whiskerLeft _).comp <| (SquareComm.associator_inv _ _ _).comp <|
    (h₁.whiskerRight _).comp <| (SquareComm.associator_hom _ _ _).comp (hl.whiskerLeft N)

/-- A cell over an involution is involutive if it commutes with an equivalence to an involutive
one. -/
theorem IsInvolutive.of_cellsCommute {n : FamilySquares S h} {s : a ⟶ a} {μ : s ≫ s ≅ 𝟙 a}
    {κ : CellAt h h s x} {l : CellAt h h s x'} {e : x ⟶ x'} (he : Bicategory.IsEquivalence e)
    (H : CellsCommute n n e κ l) (hl : IsInvolutive μ l) : IsInvolutive μ κ := by
  have h₁ := (squareComm_compCellAt H H).comp
    ((tensorInterchange_squareComm' e μ.hom).whiskerLeft (n e))
  have h₂ := ((tensorInterchange_squareComm e μ.hom).whiskerRight (n e)).comp
    (cellNatural_idCell n e)
  refine (SymBicatGeneral.isEquivalence_tensorHom S he (.id a)).whiskerRight_injective ?_
  rw [IsInvolutive] at hl
  exact (cancel_epi _).1 (h₂.symm.trans ((congrArg (fun t => _ ◁ t ≫ _) hl).trans h₁))

end Families

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {X : HalfBraided MD}
  {s : X.obj ⟶ X.obj} {μ : s ≫ s ≅ 𝟙 X.obj} {y z : D}
  {l : CellAt X.braiding.app X.braiding.app s z}

/-- **Involutive cells pass along equivalences.** -/
theorem exists_isInvolutive_of_isEquivalence {e : y ⟶ z} (he : Bicategory.IsEquivalence e)
    (hl : IsInvolutive μ l) : ∃ κ : CellAt X.braiding.app X.braiding.app s y,
      IsInvolutive μ κ ∧ CellsCommute X.braiding.squares X.braiding.squares e κ l := by
  obtain ⟨f, ⟨η⟩, ⟨θ⟩⟩ := id he
  obtain ⟨κ, hκ⟩ := exists_cellsCommute (Bicategory.Equivalence.mkOfAdjointifyCounit η θ) l
  exact ⟨κ, hl.of_cellsCommute he hκ, hκ⟩

end FurtherProofs.EmergentFermions
