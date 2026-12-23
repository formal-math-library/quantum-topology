/-
Merging after passing lies in the centre.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.PassedMerging
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.SharpLift

/-!
# Merging after passing is a 2-morphism of the centre

Half-braided endofunctors of a module 2-category are half-braided module 2-functors over the
endofunctors. Passing and then merging is compared with merging and then braiding, and both
1-morphisms have cells for every module 2-functor `T` over the endofunctors. The comparison respects
these cells: both read as the exchange of `T` with the braiding.

* `FurtherProofs.EmergentFermions.readsOver_sharpBraidingCell`: the cell of passing.
* `FurtherProofs.EmergentFermions.sharpPassIso_compatible`,
  `FurtherProofs.EmergentFermions.sharpBraidCell_comm`: the comparison respects the cells.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open HigherFusion.LinearModuleEnd (cellApp)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {D : Type u₁} [Bicategory.{w₁, v₁} D] {E : Type u₂} [Bicategory.{w₂, v₂} E] {F : D ⥤ᵖ E}

/-- A square reads as the one with its ends replaced. -/
theorem readsOver_of_conjSquare {z w : E} {X Y : D} {e e₁ : z ⟶ F.obj X} {e' e₁' : w ⟶ F.obj Y}
    {u : z ⟶ w} {p : X ⟶ Y} {n : u ≫ e' ≅ e ≫ F.map p} {L : e ≅ e₁} {R : e' ≅ e₁'}
    {N : u ≫ e₁' ≅ e₁ ≫ F.map p} (h : Bicategory.conjSquare n L R = N) :
    ReadsOver F n (Iso.refl u) (Iso.refl p) L R N := by
  have hF : F.map₂Iso (Iso.refl p) = Iso.refl _ := Iso.ext (F.map₂_id _)
  subst h
  unfold ReadsOver
  rw [hF]
  simp [Reads, readComp, Bicategory.conjSquare]

/-- A square with replaced ends, given by the inverse of a cell that reads as an inverse square. -/
theorem core_passCell {o o' p q r s : E} {c : o ⟶ o'} {l' : o' ⟶ s} {r' : s ⟶ r} {l : o ⟶ q}
    {g : q ⟶ p} {x : p ⟶ r} {l₀ : o ⟶ q} {g₀ : s ⟶ r} {S : c ≫ l' ≫ r' ≅ (l ≫ g) ≫ x}
    {N : l₀ ≫ g ≫ x ≅ (c ≫ l') ≫ g₀} {rL : l₀ ≅ l} {rR : g₀ ≅ r'} {s₁ : c ≫ l' ≅ c ≫ l'}
    (h₁ : s₁ = Iso.refl _) {s₂ : g ≫ x ≅ g ≫ x} (h₂ : s₂ = Iso.refl _)
    (h : Reads N.hom (readComp rL (Iso.refl (g ≫ x))) (readComp (Iso.refl (c ≫ l')) rR)
      (invertSquare S).hom) :
    (α_ _ _ _).symm ≪≫ whiskerRightIso s₁.symm r' ≪≫ whiskerLeftIso _ rR.symm ≪≫ N.symm ≪≫
      readComp rL s₂ ≪≫ (α_ _ _ _).symm = S := by
  subst h₁ h₂
  have h' : N.inv ≫ rL.hom ▷ (g ≫ x) =
      (c ≫ l') ◁ rR.hom ≫ (invertSquare S).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    simpa [Reads, readComp] using h.symm
  have h'' := congrArg (fun t ↦ c ◁ l' ◁ rR.inv ≫ (α_ c l' g₀).inv ≫ t ≫ (α_ l g x).inv) h'
  ext
  simpa [readComp, invertSquare] using h''

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (L : CentreLaws (LinearModuleEnd.monoidal k A))
  (X Y : HalfBraided (LinearModuleEnd.monoidal k A))

/-- The square of the cell of passing reads as the exchange with the half-braiding. -/
theorem readsOver_sharpBraidingCell (T : LinearModuleEnd k (evalModule k A)) (m : M) :
    ReadsOver T.1.toPseudofunctor (OppEnd.cellSquare k (evalModule k A)
        (braidingCell (sharpBraiding X).squares (sharpBraiding X).monoidality
          (sharpBraiding Y).app) T m) (Iso.refl _) (Iso.refl _)
      (OppEnd.readTensorFamily k (evalModule k A) (sharpBraiding X).app (sharpBraiding Y).app T m)
      (OppEnd.readTensorFamily k (evalModule k A) (sharpBraiding Y).app (sharpBraiding X).app T m)
      (passedSquare Y T.1 X.obj m) := by
  have h : Reads (cellApp k (evalModule k A) (passNat X (passMap Y T)).hom m)
      (readComp (OppEnd.readLeft k (evalModule k A) (sharpObj X) (passMap Y T) m) (Iso.refl _))
      (readComp (Iso.refl _) (OppEnd.readRight k (evalModule k A) (passMap Y T) (sharpObj X) m))
      (invertSquare (E := M) (passedSquare Y T.1 X.obj m)).hom :=
    actionSquare_passMap Y T X.obj m ▸ reads_passNat X (passMap Y T) m
  exact readsOver_of_conjSquare (D := M) (E := M) (F := T.1.toPseudofunctor)
    ((cellSquare_braidingCell k (evalModule k A) (sharpBraiding X).squares
      (sharpBraiding X).monoidality (sharpBraiding Y).app T m).trans
      (core_passCell (E := M) (splitIso_passSplit X (sharpObj Y) T m)
        (splitIso_passSplit X T (sharpObj Y) m) h))

/-- **The comparison of merging after passing with the braiding respects the cells.** -/
theorem sharpPassIso_compatible : CellCompatible
    (HigherFusion.compCell (braidingCell (sharpBraiding X).squares (sharpBraiding X).monoidality
      (sharpBraiding Y).app) (mergeLift L Y X))
    (HigherFusion.compCell (mergeLift L X Y) (sharpCell (L.braidApp Y X)))
    (sharpPassIso L X Y).hom := by
  refine OppEnd.cellCompatible_of_overCell k (evalModule k A) fun T m ↦ ?_
  have h₂ := readsOver_of_conjSquare (D := M) (E := M) (F := T.1.toPseudofunctor)
    (congrArg (Bicategory.conjSquare (B := M) · (exchangeSplit T.1 X.obj Y.obj m)
      (exchangeSplit T.1 Y.obj X.obj m)) (cellSquare_sharpCell (L.braidApp Y X) T m))
  have l := readsOver_compCell _ _ T m (readsOver_sharpBraidingCell X Y T m)
    (readsOver_mergeLift L Y X T m)
  have r := readsOver_compCell _ _ T m (readsOver_mergeLift L X Y T m) h₂
  refine overCell_of_readsOver (P := M) (D := M) (F := T.1.toPseudofunctor) l r
    (t₀ := (ρ_ _).hom ≫ (λ_ _).inv) (s₀ := (ρ_ _).hom ≫ (λ_ _).inv) ?_ ?_
    (Pseudofunctor.OverCell.comp (Pseudofunctor.OverCell.rightUnitor_hom _)
      (Pseudofunctor.OverCell.leftUnitor_inv _))
  · exact core_reads_self (D := M) _
  · exact core_reads_self (D := M) _

/-- **The comparison of the half-braiding with the braiding respects the cells.** -/
theorem sharpBraidCell_comm : CellCompatible
    (HigherFusion.compCell (braidingCell (sharpBraiding X).squares (sharpBraiding X).monoidality
      (sharpBraiding Y).app) (sharpLift L Y X))
    (HigherFusion.compCell (sharpLift L X Y) (sharpCell (L.braidApp X Y)))
    (sharpBraidIso L X Y).hom :=
  CellCompatible.comp (CellCompatible.symm (cellCompatible_associator _ _ _))
    (Descent.cellCompatible_whiskerRight (sharpPassIso_compatible L X Y)
      (sharpCell (L.braidApp X Y)))

end FurtherProofs.EmergentFermions

end
