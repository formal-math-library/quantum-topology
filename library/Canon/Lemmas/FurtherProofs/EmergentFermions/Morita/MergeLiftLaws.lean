/-
The cells over the comparison of composites of half-braided endofunctors with tensor products are
natural and monoidal.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.IdentityReadings
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.MergeLift
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.MergingNatural
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.SharpCellLaws

/-!
# Laws of the cells over the comparison with the tensor product

The cells over the comparison of a composite of two half-braided endofunctors with their tensor
product read as identity squares. So they are natural and monoidal in the module 2-functor that is
passed, and compatible with the 1-morphisms of half-braided endofunctors.

* `FurtherProofs.EmergentFermions.readsOver_mergeLift`: the reading.
* `FurtherProofs.EmergentFermions.mergeLift_natural`,
  `FurtherProofs.EmergentFermions.mergeLift_monoidal`: naturality and monoidality.
* `FurtherProofs.EmergentFermions.mergeLift_square`: 1-morphisms.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]

section Families

variable {A : ModuleTwoCategory MC M} {a a' a'' b b' : LinearModuleEnd k A}
  {h : BraidFamily (OppEnd.monoidal k A).toTensorAssociator a}
  {h' : BraidFamily (OppEnd.monoidal k A).toTensorAssociator a'}
  {h'' : BraidFamily (OppEnd.monoidal k A).toTensorAssociator a''}
  {h₂ : BraidFamily (OppEnd.monoidal k A).toTensorAssociator b}
  {h₂' : BraidFamily (OppEnd.monoidal k A).toTensorAssociator b'}

/-- The square of a composite cell reads as the composite of what those of the factors read as. -/
theorem readsOver_compCell {f : a ⟶ a'} {g : a' ⟶ a''}
    (γ : CellOver (OppEnd.monoidal k A).toTensorAssociator h h' f)
    (δ : CellOver (OppEnd.monoidal k A).toTensorAssociator h' h'' g) (T : LinearModuleEnd k A)
    (m : M) {u₀ : a.1.obj (T.1.obj m) ⟶ a'.1.obj (T.1.obj m)} {p₀ : a.1.obj m ⟶ a'.1.obj m}
    {v₀ : a'.1.obj (T.1.obj m) ⟶ a''.1.obj (T.1.obj m)} {q₀ : a'.1.obj m ⟶ a''.1.obj m}
    {e : a.1.obj (T.1.obj m) ⟶ T.1.obj (a.1.obj m)}
    {e' : a'.1.obj (T.1.obj m) ⟶ T.1.obj (a'.1.obj m)}
    {e'' : a''.1.obj (T.1.obj m) ⟶ T.1.obj (a''.1.obj m)}
    {eu : f.hom.trans.app (T.1.obj m) ≅ u₀} {ep : f.hom.trans.app m ≅ p₀}
    {ev : g.hom.trans.app (T.1.obj m) ≅ v₀} {eq : g.hom.trans.app m ≅ q₀}
    {R : (h T).hom.trans.app m ≅ e} {R' : (h' T).hom.trans.app m ≅ e'}
    {R'' : (h'' T).hom.trans.app m ≅ e''} {S : u₀ ≫ e' ≅ e ≫ T.1.map p₀}
    {S' : v₀ ≫ e'' ≅ e' ≫ T.1.map q₀}
    (H : ReadsOver T.1.toPseudofunctor (OppEnd.cellSquare k A γ T m) eu ep R R' S)
    (H' : ReadsOver T.1.toPseudofunctor (OppEnd.cellSquare k A δ T m) ev eq R' R'' S') :
    ReadsOver T.1.toPseudofunctor (OppEnd.cellSquare k A (HigherFusion.compCell γ δ) T m)
      (readComp eu ev) (readComp ep eq) R R'' (T.1.toPseudofunctor.compOver S S') := by
  rw [OppEnd.cellSquare_compCell]
  exact ReadsOver.compOver (F := T.1.toPseudofunctor) H H'

/-- The square of a tensor product of two cells reads as the pasting of the factors. -/
theorem readsOver_tensorCell {f : a ⟶ a'} {g : b ⟶ b'}
    (γ : CellOver (OppEnd.monoidal k A).toTensorAssociator h h' f)
    (δ : CellOver (OppEnd.monoidal k A).toTensorAssociator h₂ h₂' g) (T : LinearModuleEnd k A)
    (m : M) : ReadsOver T.1.toPseudofunctor
      (OppEnd.cellSquare k A (HigherFusion.tensorCell γ δ) T m) (Iso.refl _) (Iso.refl _)
      (OppEnd.readTensorFamily k A h h₂ T m) (OppEnd.readTensorFamily k A h' h₂' T m)
      (OppEnd.tensorSquare k A γ δ T m) := by
  rw [OppEnd.cellSquare_tensorCell]
  exact readsOver_of_overCell (P := M) (D := M) (F := T.1.toPseudofunctor) _ _
    (Pseudofunctor.OverCell.refl _)

/-- The naturality squares of a composite family read as pasted from those of the factors. -/
theorem reads_compositeSquares (n : FamilySquares (OppEnd.monoidal k A).toTensorAssociator h)
    (n₂ : FamilySquares (OppEnd.monoidal k A).toTensorAssociator h₂) {T T' : LinearModuleEnd k A}
    (θ : T ⟶ T') (m : M)
    {Sy : b.1.map (θ.hom.trans.app m) ≫ (h₂ T').hom.trans.app m ≅
      (h₂ T).hom.trans.app m ≫ θ.hom.trans.app (b.1.obj m)}
    (hy : Reads (cellApp k A (n₂ θ).hom m) (readComp (OppEnd.readLeft k A b θ m) (Iso.refl _))
      (readComp (Iso.refl _) (OppEnd.readRight k A θ b m)) Sy.hom)
    {Sx : a.1.map (θ.hom.trans.app (b.1.obj m)) ≫ (h T').hom.trans.app (b.1.obj m) ≅
      (h T).hom.trans.app (b.1.obj m) ≫ θ.hom.trans.app (a.1.obj (b.1.obj m))}
    (hx : Reads (cellApp k A (n θ).hom (b.1.obj m))
      (readComp (OppEnd.readLeft k A a θ (b.1.obj m)) (Iso.refl _))
      (readComp (Iso.refl _) (OppEnd.readRight k A θ a (b.1.obj m))) Sx.hom) :
    Reads (cellApp k A (tensorFamilySquares n n₂ θ).hom m)
      (readComp (OppEnd.readLeft k A ((OppEnd.monoidal k A).tensorObj a b) θ m)
        (OppEnd.readTensorFamily k A h h₂ T' m))
      (readComp (OppEnd.readTensorFamily k A h h₂ T m)
        (OppEnd.readRight k A θ ((OppEnd.monoidal k A).tensorObj a b) m))
      (CategoryTheory.Bicategory.pasteNat (a.1.toPseudofunctor.mapSquare Sy) Sx).hom :=
  core_reads_plainEnds (D := M) (P := M) (G := a.1.toPseudofunctor)
    (OppEnd.reads_tensorFamilySquares k A n n₂ θ m (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (Iso.refl _) hy hx)

end Families

variable {A : ModuleTwoCategory MC M} (L : CentreLaws (LinearModuleEnd.monoidal k A))

section Cells

variable (X Y : HalfBraided (LinearModuleEnd.monoidal k A))

/-- The squares of the cells over the comparison read as identity squares. -/
theorem readsOver_mergeLift (T : LinearModuleEnd k (evalModule k A)) (m : M) :
    ReadsOver T.1.toPseudofunctor (OppEnd.cellSquare k (evalModule k A) (mergeLift L X Y) T m)
      (Iso.refl (𝟙 _)) (Iso.refl (𝟙 _))
      (OppEnd.readTensorFamily k (evalModule k A) (sharpBraiding X).app (sharpBraiding Y).app T m)
      (exchangeSplit T.1 X.obj Y.obj m) (T.1.toPseudofunctor.idOver _) :=
  core_readsOver_end (D := M) (P := M) (F := T.1.toPseudofunctor) _ _ _ _ rfl

/-- The cells over the comparison read as identity squares. -/
theorem reads_mergeLift (T : LinearModuleEnd k (evalModule k A)) (m : M) :
    Reads (cellApp k (evalModule k A) (mergeLift L X Y T).hom m)
      (readComp (OppEnd.readRight k (evalModule k A) (sharpMerge L Y X) T m)
        (exchangeSplit T.1 X.obj Y.obj m))
      (readComp (OppEnd.readTensorFamily k (evalModule k A) (sharpBraiding X).app
        (sharpBraiding Y).app T m) (OppEnd.readLeft k (evalModule k A) T (sharpMerge L Y X) m))
      (T.1.toPseudofunctor.idOver (X.obj.1.map (T.1.χApp Y.obj m) ≫
        T.1.χApp X.obj (Y.obj.1.obj m))).hom := by
  have h := readsOver_mergeLift L X Y T m
  have e : T.1.map₂Iso (Iso.refl (𝟙 (X.obj.1.obj (Y.obj.1.obj m)))) = Iso.refl _ :=
    Iso.ext (T.1.map₂_id _)
  exact core_reads_cell (D := M) (OppEnd.readRight k (evalModule k A) (sharpMerge L Y X) T m)
    (OppEnd.readLeft k (evalModule k A) T (sharpMerge L Y X) m)
    (cellIso k (evalModule k A) (mergeLift L X Y T) m) (e ▸ h)

/-- **The cells over the comparison are natural** in the module 2-functor. -/
theorem mergeLift_natural : CellNatural
    (tensorFamilySquares (sharpBraiding X).squares (sharpBraiding Y).squares)
    (sharpBraiding (L.tensor.obj (Y, X))).squares (mergeLift L X Y) := by
  intro T T' θ
  refine InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
    fun m ↦ ?_))
  let B := evalModule k A
  let χ := sharpMerge L Y X
  let t := θ.hom.trans.app m
  have hf := reads_compositeSquares (sharpBraiding X).squares (sharpBraiding Y).squares θ m
    (reads_passNat Y θ m) (reads_passNat X θ (Y.obj.1.obj m))
  have i₁ := OppEnd.reads_tensorInterchange k B θ χ m
  have i₂ := Reads.inv (η := cellIso k B ((OppEnd.tensorAssociator k B).tensorInterchange χ θ) m)
    (η' := (χ.hom.trans.naturality t).symm) (OppEnd.reads_tensorInterchange k B χ θ m)
  have l := (Reads.whiskerLeft (ep := OppEnd.readLeft k B
      ((OppEnd.monoidal k B).tensorObj (sharpObj X) (sharpObj Y)) θ m)
      (reads_mergeLift L X Y T' m)).comp
    (Reads.pasteNat (n := cellIso k B (tensorFamilySquares (sharpBraiding X).squares
        (sharpBraiding Y).squares θ) m)
      (N := CategoryTheory.Bicategory.pasteNat
        (X.obj.1.toPseudofunctor.mapSquare (actionSquare θ.hom Y.obj m))
        (actionSquare θ.hom X.obj (Y.obj.1.obj m)))
      (m := cellIso k B ((OppEnd.tensorAssociator k B).tensorInterchange θ χ) m)
      (N' := (θ.hom.trans.naturality (χ.hom.trans.app m)).symm) hf i₁)
  have hg := core_reads_sides (D := M) (reads_passNat (L.tensor.obj (Y, X)) θ m)
    (actionSquare_split θ.hom X.obj Y.obj m)
  have r := (Reads.pasteNat
      (n := (cellIso k B ((OppEnd.tensorAssociator k B).tensorInterchange χ θ) m).symm)
      (N := χ.hom.trans.naturality t)
      (m := cellIso k B ((sharpBraiding (L.tensor.obj (Y, X))).squares θ) m) i₂ hg).comp
    (Reads.whiskerRight (ep := OppEnd.readRight k B θ (sharpObj (L.tensor.obj (Y, X))) m)
      (reads_mergeLift L X Y T m))
  exact Reads.eq l r (core_idOver_natural (D := M) (P := M) θ.hom.trans _)

/-- **The cells over the comparison are monoidal** in the module 2-functor. -/
theorem mergeLift_monoidal : CellMonoidal
    (tensorMonoidality (OppEnd.monoidal k (evalModule k A)).pentagonator
      (sharpBraiding X).monoidality (sharpBraiding Y).monoidality)
    (sharpBraiding (L.tensor.obj (Y, X))).monoidality (mergeLift L X Y) := by
  refine (cellMonoidal_iff k (evalModule k A) _ _ _).2 fun T T' m ↦ ?_
  have hx : splitIso k (evalModule k A) ((sharpBraiding X).monoidality T T') (Y.obj.1.obj m) =
      Iso.refl _ := splitIso_passSplit X T T' (Y.obj.1.obj m)
  have hy : splitIso k (evalModule k A) ((sharpBraiding Y).monoidality T T') m = Iso.refl _ :=
    splitIso_passSplit Y T T' m
  have hσ := (splitIso_tensorMonoidality k (evalModule k A) (sharpBraiding X).monoidality
    (sharpBraiding Y).monoidality T T' m).trans (congrArg₂ (fun rh rg ↦ OppEnd.readTensorMonoidal k
      (evalModule k A) (sharpBraiding X).app (sharpBraiding Y).app T T' m rh rg) hx hy)
  let κ := X.obj.1.mapComp (T.1.χApp Y.obj (T'.1.obj m)) (T.1.map (T'.1.χApp Y.obj m))
  have hκ : κ = X.obj.1.toPseudofunctor.map₂Iso (Iso.refl _) ≪≫ κ :=
    Iso.ext ((congrArg (· ≫ κ.hom) (X.obj.1.map₂_id _)).trans (Category.id_comp _)).symm
  refine core_endMonoidal (P := M) (D := M) (R := M) T.1.toPseudofunctor T'.1.toPseudofunctor
    (readsOver_mergeLift L X Y T (T'.1.obj m)) (readsOver_mergeLift L X Y T' m)
    (readsOver_mergeLift L X Y ((OppEnd.monoidal k (evalModule k A)).tensorObj T T') m)
    (readComp (X.obj.1.toPseudofunctor.map₂Iso (Iso.refl _) ≪≫ κ) (Iso.refl _) ≪≫
      mergeIso (exchangeNat T.1 X.obj (T'.1.χApp Y.obj m)) (T.1.mapComp _ _)) (hσ.trans rfl) ?_
  refine (congrArg (· ≪≫ _) (splitIso_passSplit (L.tensor.obj (Y, X)) T T' m)).trans
    ((Iso.refl_trans _).trans (Eq.trans ?_
      (congrArg (· ≪≫ _) (exchangeSplit_composite T'.1 T.1 X.obj Y.obj m).symm)))
  exact (core_splitMerge (D := M) (P := M) T.1.toPseudofunctor (exchangeSplit T'.1 X.obj Y.obj m)
    (exchangeSplit T.1 X.obj Y.obj (T'.1.obj m)) (exchangeNat T.1 X.obj (T'.1.χApp Y.obj m))
      hκ).symm

end Cells

section Morphisms

variable {X Y X' Y' : HalfBraided (LinearModuleEnd.monoidal k A)}

/-- The exchange with a tensor product of transformations reads as the image of that with the
second, followed by that with the first. -/
theorem readsOver_exchangeSquare_both (T : ModuleTwoFunctor (evalModule k A) (evalModule k A))
    {G G' H H' : LinearModuleEnd k A} (f : G ⟶ G') (g : H ⟶ H') (m : M) :
    ReadsOver T.toPseudofunctor (exchangeSquare T ((OppEnd.monoidal k A).tensorHom f g) m)
      (Iso.refl _) (Iso.refl _) (exchangeSplit T G H m) (exchangeSplit T G' H' m)
      (T.toPseudofunctor.compOver (exchangeImage T G (exchangeSquare T g m))
        (exchangeAt T f (T.χApp H' m))) :=
  ((readsOver_exchangeSquare_tensor T f g m).trans (F := T.toPseudofunctor)
    (readsOver_actSquare T f (exchangeSquare T g m))).congr (F := T.toPseudofunctor)
      (Category.id_comp _) (Category.id_comp _) rfl rfl

/-- The square over a tensor product of 1-morphisms is the exchange with both. -/
theorem tensorSquare_sharpCell (f : X ⟶ X') (g : Y ⟶ Y') (T : LinearModuleEnd k (evalModule k A))
    (m : M) : OppEnd.tensorSquare k (evalModule k A) (sharpCell f) (sharpCell g) T m =
      T.1.toPseudofunctor.compOver
        (exchangeImage T.1 X.obj (exchangeSquare T.1 (TwoHalfBraiding.Hom.hom g) m))
        (exchangeAt T.1 (TwoHalfBraiding.Hom.hom f) (T.1.χApp Y'.obj m)) := by
  unfold OppEnd.tensorSquare
  rw [cellSquare_sharpCell, cellSquare_sharpCell]
  exact congrArg (· ≪≫ whiskerLeftIso _ (T.1.mapComp _ _).symm)
    (CategoryTheory.Bicategory.pasteNat_sqVPaste (B := M) _ _ _ _)

/-- **The cells over the comparison are compatible with 1-morphisms** of half-braided
endofunctors. -/
theorem mergeLift_square (f : X ⟶ X') (g : Y ⟶ Y') : CellCompatible
    (HigherFusion.compCell (HigherFusion.tensorCell (sharpCell f) (sharpCell g))
      (mergeLift L X' Y'))
    (HigherFusion.compCell (mergeLift L X Y) (sharpCell (L.tensor.map (g ×ₘ f))))
    (mergeNat L g f).hom := by
  refine OppEnd.cellCompatible_of_overCell k (evalModule k A) fun T m ↦ ?_
  have h₁ : ReadsOver T.1.toPseudofunctor (OppEnd.cellSquare k (evalModule k A)
      (HigherFusion.tensorCell (sharpCell f) (sharpCell g)) T m) (Iso.refl _) (Iso.refl _)
      (OppEnd.readTensorFamily k (evalModule k A) (sharpBraiding X).app (sharpBraiding Y).app T m)
      (OppEnd.readTensorFamily k (evalModule k A) (sharpBraiding X').app (sharpBraiding Y').app T m)
      (T.1.toPseudofunctor.compOver
        (exchangeImage T.1 X.obj (exchangeSquare T.1 (TwoHalfBraiding.Hom.hom g) m))
        (exchangeAt T.1 (TwoHalfBraiding.Hom.hom f) (T.1.χApp Y'.obj m))) :=
    tensorSquare_sharpCell f g T m ▸ readsOver_tensorCell (sharpCell f) (sharpCell g) T m
  have h₂ : ReadsOver T.1.toPseudofunctor (OppEnd.cellSquare k (evalModule k A)
      (sharpCell (L.tensor.map (g ×ₘ f))) T m) (Iso.refl _) (Iso.refl _)
      (exchangeSplit T.1 X.obj Y.obj m) (exchangeSplit T.1 X'.obj Y'.obj m)
      (T.1.toPseudofunctor.compOver
        (exchangeImage T.1 X.obj (exchangeSquare T.1 (TwoHalfBraiding.Hom.hom g) m))
        (exchangeAt T.1 (TwoHalfBraiding.Hom.hom f) (T.1.χApp Y'.obj m))) := by
    rw [cellSquare_sharpCell]
    exact readsOver_exchangeSquare_both T.1 (TwoHalfBraiding.Hom.hom f)
      (TwoHalfBraiding.Hom.hom g) m
  have l := readsOver_compCell _ _ T m h₁ (readsOver_mergeLift L X' Y' T m)
  have r := readsOver_compCell _ _ T m (readsOver_mergeLift L X Y T m) h₂
  refine overCell_of_readsOver (P := M) (D := M) (F := T.1.toPseudofunctor) l r
    (t₀ := (ρ_ _).hom ≫ (λ_ _).inv) (s₀ := (ρ_ _).hom ≫ (λ_ _).inv) ?_ ?_
    (Pseudofunctor.OverCell.comp (Pseudofunctor.OverCell.rightUnitor_hom _)
      (Pseudofunctor.OverCell.leftUnitor_inv _))
  · exact core_reads_self (D := M) _
  · exact core_reads_self (D := M) _

end Morphisms

end FurtherProofs.EmergentFermions

end
