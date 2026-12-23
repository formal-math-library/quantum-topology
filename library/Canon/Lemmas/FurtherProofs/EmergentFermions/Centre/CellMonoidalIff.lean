/-
Monoidality of cells over 1-morphisms between half-braidings of module endofunctors.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.TensorCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.SplitIso
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.SingleCells

/-!
# Monoidality of cells of module endofunctors at an object

A cell over a 1-morphism between two half-braidings of module endofunctors at a tensor product is
pasted from two cells at the factors if and only if its square is pasted from theirs at every
object. So a family of cells is monoidal if and only if its squares are.

* `FurtherProofs.EmergentFermions.squareAt`: the square of a single cell at an object.
* `FurtherProofs.EmergentFermions.cellsPaste_iff`: single cells.
* `FurtherProofs.EmergentFermions.cellMonoidal_iff`: families.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FarTopology.Fusion.OppEnd
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- 2-morphisms are equal when their readings are. -/
theorem reads_eq_iff {a b : Q} {f g f' g' : a ⟶ b} {η θ : f ⟶ g} {ef : f ≅ f'} {eg : g ≅ g'}
    {η' θ' : f' ⟶ g'} (hη : Reads η ef eg η') (hθ : Reads θ ef eg θ') : η = θ ↔ η' = θ' :=
  ⟨fun h ↦ (cancel_epi ef.hom).1 (hη.symm.trans ((congrArg (· ≫ eg.hom) h).trans hθ)), hη.eq hθ⟩

/-- A square is recovered from its padding with identity squares. -/
theorem core_padSquare {o o' r r' : Q} {af : o ⟶ o'} {af' : r ⟶ r'} {χ : o ⟶ r} {χ' : o' ⟶ r'}
    (P : af ≫ χ' ≅ χ ≫ af') :
    P.hom = 𝟙 _ ⊗≫ (pasteNat (idNat af) (pasteNat P (idNat af'))).hom ⊗≫ 𝟙 _ := by
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, idNat]
  bicategory

/-- The equation of two pasted squares padded with identity squares. -/
theorem core_cellMonoidal_iff {o o' p p' r r' : Q} {af : o ⟶ o'} {af' : p ⟶ p'} {af'' : r ⟶ r'}
    {χ₁ : o ⟶ p} {χ₁' : o' ⟶ p'} {χ₂ : p ⟶ r} {χ₂' : p' ⟶ r'}
    (P₁ : af ≫ χ₁' ≅ χ₁ ≫ af') (P₂ : af' ≫ χ₂' ≅ χ₂ ≫ af'')
    (P : af ≫ χ₁' ≫ χ₂' ≅ (χ₁ ≫ χ₂) ≫ af'') :
    af ◁ passTensorCell χ₁' χ₂' ≫ (pasteNat P₁ (pasteNat (idNat af') P₂)).hom =
        (pasteNat (idNat af) (pasteNat P (idNat af''))).hom ≫ passTensorCell χ₁ χ₂ ▷ af'' ↔
      P.hom = (pasteNat P₁ P₂).hom := by
  refine ⟨fun h ↦ ?_, core_cellMonoidal P₁ P₂ P⟩
  have h' := (cancel_mono _).1 ((core_cellMonoidal P₁ P₂ (pasteNat P₁ P₂) rfl).symm.trans h)
  rw [core_padSquare P, core_padSquare (pasteNat P₁ P₂), h']

/-- A square conjugated by isomorphisms of its sides. -/
theorem core_conj_eq_iff {o o' r r' : Q} {af : o ⟶ o'} {af' : r ⟶ r'} {χ ψ : o ⟶ r}
    {χ' ψ' : o' ⟶ r'} (s : χ ≅ ψ) (s' : χ' ≅ ψ') (S : af ≫ χ' ≅ χ ≫ af')
    (P : af ≫ ψ' ≅ ψ ≫ af') :
    (whiskerLeftIso af s'.symm ≪≫ S ≪≫ whiskerRightIso s af').hom = P.hom ↔
      af ◁ s'.hom ≫ P.hom = S.hom ≫ s.hom ▷ af' := by
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  constructor
  · rintro h
    rw [← h, whiskerLeft_hom_inv_assoc]
  · intro h
    rw [← h, whiskerLeft_inv_hom_assoc]

/-- A square read from a cell reads further along isomorphisms of its sides. -/
theorem core_readsCell {p q p' q' : Q} {F f : p ⟶ q} {G g : p' ⟶ q'} {l l' : q ⟶ q'}
    {l₀ l₀' : p ⟶ p'} (rf : F ≅ f) (rg : G ≅ g) (γ : F ≫ l ≅ l₀ ≫ G) (s : l₀ ≅ l₀') (s' : l ≅ l') :
    Reads γ.hom (readComp rf s') (readComp s rg)
      (whiskerLeftIso f s'.symm ≪≫
        (whiskerRightIso rf.symm l ≪≫ γ ≪≫ whiskerLeftIso l₀ rg) ≪≫ whiskerRightIso s g).hom := by
  simp [Reads, readComp, whisker_exchange]

/-- A cell reads as its square. -/
theorem core_readsSquare {p q p' q' : Q} {F f : p ⟶ q} {G g : p' ⟶ q'} {l : q ⟶ q'}
    {l₀ : p ⟶ p'} (rf : F ≅ f) (rg : G ≅ g) (γ : F ≫ l ≅ l₀ ≫ G) :
    Reads γ.hom (readComp rf (Iso.refl l)) (readComp (Iso.refl l₀) rg)
      (whiskerRightIso rf.symm l ≪≫ γ ≪≫ whiskerLeftIso l₀ rg).hom := by
  simp [Reads, readComp]

/-- A reading of a square followed by one along two opposite sides. -/
theorem core_readsFurther {o p q r : Q} {f₁ f₁' f₁'' : o ⟶ p} {f₂ f₂' : p ⟶ r}
    {g₁ g₁' : o ⟶ q} {g₂ g₂' g₂'' : q ⟶ r} {η : f₁ ≫ f₂ ⟶ g₁ ≫ g₂} {η' : f₁' ≫ f₂' ⟶ g₁' ≫ g₂'}
    {η'' : f₁'' ≫ f₂' ⟶ g₁' ≫ g₂''} {e₁ : f₁ ≅ f₁'} {e₂ : f₂ ≅ f₂'} {d₁ : g₁ ≅ g₁'}
    {d₂ : g₂ ≅ g₂'} {e₁' : f₁' ≅ f₁''} {d₂' : g₂' ≅ g₂''}
    (h : Reads η (readComp e₁ e₂) (readComp d₁ d₂) η')
    (h' : Reads η' (readComp e₁' (Iso.refl _)) (readComp (Iso.refl _) d₂') η'') :
    Reads η (readComp (e₁ ≪≫ e₁') e₂) (readComp d₁ (d₂ ≪≫ d₂')) η'' := by
  simpa only [Iso.trans_refl] using h.transComp h'

/-- The image of a reading of a square along two opposite sides. -/
theorem core_mapSquareFurther {R : Type u₁} [Bicategory.{w₁, v₁} R] (F : Q ⥤ᵖ R) {o p q r : Q}
    {f₁ f₁' : o ⟶ p} {f₂ : p ⟶ r} {g₁ : o ⟶ q} {g₂ g₂' : q ⟶ r} {n : f₁ ≫ f₂ ≅ g₁ ≫ g₂}
    {n' : f₁' ≫ f₂ ≅ g₁ ≫ g₂'} {e : f₁ ≅ f₁'} {d : g₂ ≅ g₂'}
    (h : Reads n.hom (readComp e (Iso.refl _)) (readComp (Iso.refl _) d) n'.hom) :
    Reads (F.mapSquare n).hom (readComp (F.map₂Iso e) (Iso.refl _))
      (readComp (Iso.refl _) (F.map₂Iso d)) (F.mapSquare n').hom := by
  have hi : ∀ {x y : Q} (f : x ⟶ y), F.map₂Iso (Iso.refl f) = Iso.refl (F.map f) :=
    fun f ↦ Iso.ext (F.map₂_id f)
  simpa only [hi] using h.mapSquare F

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {P P' : LinearModuleEnd k A} {h : BraidFamily (OppEnd.monoidal k A).toTensorAssociator P}
  {h' : BraidFamily (OppEnd.monoidal k A).toTensorAssociator P'}

/-- The square of a cell over `f` at one endofunctor, at an object. -/
def squareAt {f : P ⟶ P'} {X : LinearModuleEnd k A} (γ : CellAt h h' f X) (m : M) :
    f.hom.trans.app (X.1.obj m) ≫ (h' X).hom.trans.app m ≅
      (h X).hom.trans.app m ≫ X.1.map (f.hom.trans.app m) :=
  whiskerRightIso (OppEnd.readRight k A f X m).symm _ ≪≫ cellIso k A γ m ≪≫
    whiskerLeftIso _ (OppEnd.readLeft k A X f m)

/-- Pasting of cells at an object. -/
theorem cellsPaste_app_iff
    (R : ∀ X Y, MonoidalityCell (OppEnd.monoidal k A).toTensorAssociator h X Y)
    (R' : ∀ X Y, MonoidalityCell (OppEnd.monoidal k A).toTensorAssociator h' X Y) {f : P ⟶ P'}
    {X Y : LinearModuleEnd k A} (γ : CellAt h h' f X) (δ : CellAt h h' f Y)
    (ε : CellAt h h' f ((OppEnd.monoidal k A).tensorObj X Y)) (m : M) :
    let S := tensorAssociator k A
    cellApp k A (S.tensorHom (S.tensorHom f (𝟙 X)) (𝟙 Y) ◁ (R' X Y).hom ≫
        (CategoryTheory.Bicategory.pasteNat (S.tensorNat γ (idNat (𝟙 Y)))
          (CategoryTheory.Bicategory.pasteNat (S.assocNat (𝟙 X) f (𝟙 Y))
            (S.tensorNat (idNat (𝟙 X)) δ))).hom) m =
      cellApp k A ((CategoryTheory.Bicategory.pasteNat (S.assocNat f (𝟙 X) (𝟙 Y))
          (CategoryTheory.Bicategory.pasteNat
            (whiskerRightIso (S.tensorHomIso (Iso.refl f) (S.tensorIdIso X Y)) _ ≪≫ ε ≪≫
              whiskerLeftIso _ (S.tensorHomIso (S.tensorIdIso X Y).symm (Iso.refl f)))
            (S.assocNat (𝟙 X) (𝟙 Y) f))).hom ≫
        (R X Y).hom ▷ S.tensorHom (𝟙 X) (S.tensorHom (𝟙 Y) f)) m ↔
    f.hom.trans.app (X.1.obj (Y.1.obj m)) ◁ (splitIso k A (R' X Y) m).hom ≫
          (CategoryTheory.Bicategory.pasteNat (squareAt k A γ (Y.1.obj m))
            (X.1.toPseudofunctor.mapSquare (squareAt k A δ m))).hom =
        (squareAt k A ε m).hom ≫
          (splitIso k A (R X Y) m).hom ▷ X.1.map (Y.1.map (f.hom.trans.app m)) := by
  intro S
  have hq {X : LinearModuleEnd k A} (γ : CellAt h h' f X) (m : M) : Reads (cellApp k A γ.hom m)
      (readComp (readRight k A f X m) (Iso.refl _)) (readComp (Iso.refl _) (readLeft k A X f m))
      (squareAt k A γ m).hom := core_readsSquare (Q := M) _ _ (cellIso k A γ m)
  have lA : Reads _ _ _ _ :=
    core_readsFurther (reads_tensorNat_right k A γ Y m) (hq γ (Y.1.obj m))
  rw [← idNat_id_eq_refl] at lA
  have lC : Reads _ _ _ _ := core_readsFurther (reads_tensorNat_left k A X δ m)
    (core_mapSquareFurther X.1.toPseudofunctor (n := cellIso k A δ m) (hq δ m))
  rw [← idNat_id_eq_refl] at lC
  have l : Reads _ _ _ _ := (Reads.whiskerLeft (ep := readRight k A (S.tensorHom f (𝟙 X)) Y m ≪≫
      readRight k A f X (Y.1.obj m)) (reads_splitIso k A (R' X Y) m)).comp
    (Reads.pasteNat (n := cellIso k A (S.tensorNat γ (idNat (𝟙 Y))) m) lA
      (Reads.pasteNat (n := cellIso k A (S.assocNat (𝟙 X) f (𝟙 Y)) m)
        (m := cellIso k A (S.tensorNat (idNat (𝟙 X)) δ) m) (N := idNat _)
        (reads_assocNat_middle k A X f Y m) lC))
  have t₁ := core_readsSelf (cellIso k A (S.tensorHomIso (Iso.refl f) (S.tensorIdIso X Y)) m)
    (readRight k A f (S.tensorObj X Y) m)
  have t₂ := core_readsSelf_inv (cellIso k A (S.tensorHomIso (S.tensorIdIso X Y) (Iso.refl f)) m)
    (readLeft k A (S.tensorObj X Y) f m)
  have rB : Reads _ _ _ _ := Reads.sandwich t₁ (core_readsCell (Q := M)
    (readRight k A f (S.tensorObj X Y) m) (readLeft k A (S.tensorObj X Y) f m)
    (cellIso k A ε m) (splitIso k A (R X Y) m) (splitIso k A (R' X Y) m)) t₂
  have r : Reads _ _ _ _ := (Reads.pasteNat
      (n := cellIso k A (S.assocNat f (𝟙 X) (𝟙 Y)) m) (N := idNat _)
      (reads_assocNat_right k A f X Y m)
      (Reads.pasteNat (n := cellIso k A (whiskerRightIso (S.tensorHomIso (Iso.refl f)
          (S.tensorIdIso X Y)) _ ≪≫ ε ≪≫ whiskerLeftIso _
            (S.tensorHomIso (S.tensorIdIso X Y).symm (Iso.refl f))) m)
        (m := cellIso k A (S.assocNat (𝟙 X) (𝟙 Y) f) m) (N' := idNat _) rB
        (reads_assocNat_left k A X Y f m))).comp
    (Reads.whiskerRight (reads_splitIso k A (R X Y) m))
  exact (reads_eq_iff l r).trans ((core_cellMonoidal_iff (squareAt k A γ (Y.1.obj m))
    (X.1.toPseudofunctor.mapSquare (squareAt k A δ m)) _).trans (core_conj_eq_iff _ _ _ _))

/-- **Cells are pasted if and only if they are at the objects.** -/
theorem cellsPaste_iff (R : ∀ X Y, MonoidalityCell (OppEnd.monoidal k A).toTensorAssociator h X Y)
    (R' : ∀ X Y, MonoidalityCell (OppEnd.monoidal k A).toTensorAssociator h' X Y) {f : P ⟶ P'}
    {X Y : LinearModuleEnd k A} (γ : CellAt h h' f X) (δ : CellAt h h' f Y)
    (ε : CellAt h h' f ((OppEnd.monoidal k A).tensorObj X Y)) :
    CellsPaste R R' γ δ ε ↔ ∀ m : M,
      f.hom.trans.app (X.1.obj (Y.1.obj m)) ◁ (splitIso k A (R' X Y) m).hom ≫
          (CategoryTheory.Bicategory.pasteNat (squareAt k A γ (Y.1.obj m))
            (X.1.toPseudofunctor.mapSquare (squareAt k A δ m))).hom =
        (squareAt k A ε m).hom ≫
          (splitIso k A (R X Y) m).hom ▷ X.1.map (Y.1.map (f.hom.trans.app m)) :=
  ⟨fun H m ↦ (cellsPaste_app_iff k A R R' γ δ ε m).1 (congrArg (fun θ ↦ cellApp k A θ m) H),
    fun H ↦ InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
      fun m ↦ (cellsPaste_app_iff k A R R' γ δ ε m).2 (H m)))⟩

/-- **Monoidality of cells at an object.** -/
theorem cellMonoidal_iff
    (R : ∀ X Y, MonoidalityCell (OppEnd.monoidal k A).toTensorAssociator h X Y)
    (R' : ∀ X Y, MonoidalityCell (OppEnd.monoidal k A).toTensorAssociator h' X Y) {f : P ⟶ P'}
    (γ : CellOver (OppEnd.monoidal k A).toTensorAssociator h h' f) :
    CellMonoidal R R' γ ↔ ∀ (X Y : LinearModuleEnd k A) (m : M),
      f.hom.trans.app (X.1.obj (Y.1.obj m)) ◁ (splitIso k A (R' X Y) m).hom ≫
          (CategoryTheory.Bicategory.pasteNat (cellSquare k A γ X (Y.1.obj m))
            (X.1.toPseudofunctor.mapSquare (cellSquare k A γ Y m))).hom =
        (cellSquare k A γ ((OppEnd.monoidal k A).tensorObj X Y) m).hom ≫
          (splitIso k A (R X Y) m).hom ▷ X.1.map (Y.1.map (f.hom.trans.app m)) :=
  forall₂_congr fun X Y ↦ cellsPaste_iff k A R R' (γ X) (γ Y) (γ _)

end FurtherProofs.EmergentFermions

end
