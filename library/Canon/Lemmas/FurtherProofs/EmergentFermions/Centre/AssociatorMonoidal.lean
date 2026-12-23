/-
The associator cell between threefold composite half-braidings is monoidal.
-/
import Canon.Lemmas.Bicategory.CompositeEnds
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.CellMonoidalIff
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.FamilyNaturality
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.ThreefoldSplit

/-!
# The associator cell of half-braidings of module endofunctors is monoidal

At an endofunctor and an object the two bracketings of a threefold composite half-braiding read as
one 1-morphism, and the cell over the associator reads as an identity square. So the cell is
monoidal because the two monoidality cells read as one isomorphism.

* `FurtherProofs.EmergentFermions.associatorCell_cellMonoidal_oppEnd`
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FarTopology.Fusion.OppEnd
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] (X Y : Q ⥤ᵖ Q) {o c d : Q}

/-- The identity square over a composite is pasted from those over its factors. -/
theorem core_pasteNat_idOver (E₁ : o ⟶ X.obj c) (E₂ : c ⟶ Y.obj d) :
    pasteNat (X.idOver E₁) (X.mapSquare (Y.idOver E₂)) = (Y.comp X).idOver (E₁ ≫ X.map E₂) := by
  ext
  have h : ((Y.comp X).mapId d).inv = (X.mapId _).inv ≫ X.map₂ (Y.mapId d).inv := rfl
  simp only [pasteNat, Pseudofunctor.idOver, Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp,
    Pseudofunctor.map₂_left_unitor, Pseudofunctor.map₂_whisker_left, h, Category.assoc,
    Iso.inv_hom_id_assoc, comp_whiskerRight, Bicategory.whiskerLeft_comp]
  have h' : X.map₂ (ρ_ E₂).inv ≫ (X.mapComp E₂ (𝟙 _)).hom =
      (ρ_ (X.map E₂)).inv ≫ X.map E₂ ◁ (X.mapId _).inv := by
    rw [Pseudofunctor.mapComp_id_right_hom, ← X.map₂_comp_assoc, Iso.inv_hom_id, X.map₂_id,
      Category.id_comp]
  rw [← Bicategory.whiskerLeft_comp_assoc E₁ (X.map₂ (ρ_ E₂).inv), h',
    ← Bicategory.whiskerLeft_comp_assoc E₁ (X.mapComp E₂ (Y.map (𝟙 d))).inv, Iso.inv_hom_id]
  calc
    _ = 𝟙 _ ⊗≫ E₁ ◁ ((X.mapId c).inv ≫ (X.mapId c).hom) ▷ X.map E₂ ⊗≫
          E₁ ◁ X.map E₂ ◁ ((X.mapId _).inv ≫ X.map₂ (Y.mapId d).inv) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]
      bicategory

/-- An isomorphism commutes with identity squares. -/
theorem core_squareComm_idOver {E E' : o ⟶ X.obj c} (σ : E ≅ E') :
    SquareComm (X.idOver E) (X.idOver E') σ.hom σ.hom := by
  simp [SquareComm, Pseudofunctor.idOver, whisker_exchange]

/-- Identity squares between two readings of a split 1-morphism. -/
theorem core_identitySplit {FL FR E : o ⟶ X.obj (Y.obj d)} {FL₁ FR₁ E₁ : o ⟶ X.obj c}
    {FL₂ FR₂ E₂ : c ⟶ Y.obj d} {L : FL ≅ E} {R : FR ≅ E} {L₁ : FL₁ ≅ E₁} {R₁ : FR₁ ≅ E₁}
    {L₂ : FL₂ ≅ E₂} {R₂ : FR₂ ≅ E₂} {sL : FL ≅ FL₁ ≫ X.map FL₂} {sR : FR ≅ FR₁ ≫ X.map FR₂}
    {σ : E ≅ E₁ ≫ X.map E₂} (hL : sL ≪≫ readComp L₁ (X.map₂Iso L₂) = L ≪≫ σ)
    (hR : sR ≪≫ readComp R₁ (X.map₂Iso R₂) = R ≪≫ σ) :
    SquareComm (conjSquare ((Y.comp X).idOver E) L.symm R.symm)
      (pasteNat (conjSquare (X.idOver E₁) L₁.symm R₁.symm)
        (X.mapSquare (conjSquare (Y.idOver E₂) L₂.symm R₂.symm))) sL.hom sR.hom := by
  have h₁ : SquareComm _ _ L.hom R.hom := SquareComm.inv L.symm R.symm
    (conjSquare_squareComm ((Y.comp X).idOver E) L.symm R.symm)
  have h₂ : SquareComm ((Y.comp X).idOver E)
      (pasteNat (X.idOver E₁) (X.mapSquare (Y.idOver E₂))) σ.hom σ.hom :=
    (congrArg (fun n ↦ SquareComm ((Y.comp X).idOver E) n σ.hom σ.hom)
      (core_pasteNat_idOver X Y E₁ E₂)).mpr (core_squareComm_idOver (Y.comp X) σ)
  have h₃ := SquareComm.pasteNat_conjSquare X (X.idOver E₁) (Y.idOver E₂) L₁.symm R₁.symm L₂.symm
    R₂.symm
  have hs : ∀ {F : o ⟶ X.obj (Y.obj d)} {F₁ : o ⟶ X.obj c} {F₂ : c ⟶ Y.obj d} {K : F ≅ E}
      {K₁ : F₁ ≅ E₁} {K₂ : F₂ ≅ E₂} {s : F ≅ F₁ ≫ X.map F₂},
      s ≪≫ readComp K₁ (X.map₂Iso K₂) = K ≪≫ σ →
        s.hom = K.hom ≫ σ.hom ≫ (readComp K₁.symm (X.map₂Iso K₂.symm)).hom := by
    intro F F₁ F₂ K K₁ K₂ s h
    have h' : readComp K₁ (X.map₂Iso K₂) ≪≫ readComp K₁.symm (X.map₂Iso K₂.symm) = Iso.refl _ := by
      have hX : X.map₂Iso K₂ ≪≫ X.map₂Iso K₂.symm = Iso.refl _ := Iso.self_symm_id _
      rw [← readComp_trans, hX, Iso.self_symm_id]
      ext
      simp [readComp]
    calc
      s.hom = ((s ≪≫ readComp K₁ (X.map₂Iso K₂)) ≪≫
          readComp K₁.symm (X.map₂Iso K₂.symm)).hom :=
        congrArg Iso.hom ((Iso.trans_refl s).symm.trans ((congrArg (s ≪≫ ·) h'.symm).trans
          (Iso.trans_assoc _ _ _).symm))
      _ = _ := (congrArg (fun e ↦ (e ≪≫ readComp K₁.symm (X.map₂Iso K₂.symm)).hom) h).trans
        (Category.assoc _ _ _)
  rw [hs hL, hs hR]
  exact h₁.comp (h₂.comp h₃)

/-- The constraint of a composite of homomorphisms at a split 1-morphism. -/
theorem core_comp_mapComp {F G : Q ⥤ᵖ Q} {x y z : Q} {f : x ⟶ z} {f₁ : x ⟶ y} {f₂ : y ⟶ z}
    (s : f ≅ f₁ ≫ f₂) : (F.comp G).map₂Iso s ≪≫ (F.comp G).mapComp f₁ f₂ =
      G.map₂Iso (F.map₂Iso s ≪≫ F.mapComp f₁ f₂) ≪≫ G.mapComp _ _ :=
  Iso.ext ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (G.mapComp _ _).hom) (G.map₂_comp _ _).symm))

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {a b c : LinearModuleEnd k A}

section Family

variable {h : BraidFamily (OppEnd.monoidal k A).toTensorAssociator a}
  {g : BraidFamily (OppEnd.monoidal k A).toTensorAssociator b}
  {l : BraidFamily (OppEnd.monoidal k A).toTensorAssociator c}
  (Rh : ∀ X Y, MonoidalityCell (OppEnd.monoidal k A).toTensorAssociator h X Y)
  (Rg : ∀ X Y, MonoidalityCell (OppEnd.monoidal k A).toTensorAssociator g X Y)
  (Rl : ∀ X Y, MonoidalityCell (OppEnd.monoidal k A).toTensorAssociator l X Y)
  (X Y : LinearModuleEnd k A) (m : M)

/-- The threefold composite half-braiding at `X ⊗ Y` is the composite of those at `X` and `Y`. -/
def familySplit :
    a.1.map (b.1.map ((l ((OppEnd.monoidal k A).tensorObj X Y)).hom.trans.app m) ≫
          (g ((OppEnd.monoidal k A).tensorObj X Y)).hom.trans.app (c.1.obj m)) ≫
        (h ((OppEnd.monoidal k A).tensorObj X Y)).hom.trans.app (b.1.obj (c.1.obj m)) ≅
      (a.1.map (b.1.map ((l X).hom.trans.app (Y.1.obj m)) ≫
            (g X).hom.trans.app (c.1.obj (Y.1.obj m))) ≫
          (h X).hom.trans.app (b.1.obj (c.1.obj (Y.1.obj m)))) ≫
        X.1.map (a.1.map (b.1.map ((l Y).hom.trans.app m) ≫ (g Y).hom.trans.app (c.1.obj m)) ≫
          (h Y).hom.trans.app (b.1.obj (c.1.obj m))) :=
  tripleSplit (Q := M) a.1.toPseudofunctor X.1.toPseudofunctor
    (b.1.map₂Iso (splitIso k A (Rl X Y) m) ≪≫ b.1.mapComp _ _)
    (splitIso k A (Rg X Y) (c.1.obj m)) (splitIso k A (Rh X Y) (b.1.obj (c.1.obj m)))
    (readMiddle k A g l X Y m)
    ((h X).hom.trans.naturality (b.1.map ((l Y).hom.trans.app m) ≫ (g Y).hom.trans.app (c.1.obj m)))

/-- The monoidality cell of the composite bracketed to the right. -/
theorem splitIso_familyRight :
    splitIso k A (tensorMonoidality (OppEnd.monoidal k A).pentagonator Rh
          (tensorMonoidality (OppEnd.monoidal k A).pentagonator Rg Rl) X Y) m ≪≫
        readComp (readFamilyRight k A h g l X (Y.1.obj m))
          (X.1.toPseudofunctor.map₂Iso (readFamilyRight k A h g l Y m)) =
      readFamilyRight k A h g l ((OppEnd.monoidal k A).tensorObj X Y) m ≪≫
        familySplit k A Rh Rg Rl X Y m :=
  core_splitRight (Q := M) (a := a.1.toPseudofunctor) (X := X.1.toPseudofunctor)
    (splitIso_tensorMonoidality k A Rg Rl X Y m)
    (NI := readMiddle k A h (tensorFamily g l) X Y m)
    ((h X).hom.trans.naturality_naturality (readTensorFamily k A g l Y m).hom)
    (splitIso_tensorMonoidality k A Rh
      (tensorMonoidality (OppEnd.monoidal k A).pentagonator Rg Rl) X Y m)

/-- The monoidality cell of the composite bracketed to the left. -/
theorem splitIso_familyLeft :
    splitIso k A (tensorMonoidality (OppEnd.monoidal k A).pentagonator
          (tensorMonoidality (OppEnd.monoidal k A).pentagonator Rh Rg) Rl X Y) m ≪≫
        readComp (readFamilyLeft k A h g l X (Y.1.obj m))
          (X.1.toPseudofunctor.map₂Iso (readFamilyLeft k A h g l Y m)) =
      readFamilyLeft k A h g l ((OppEnd.monoidal k A).tensorObj X Y) m ≪≫
        familySplit k A Rh Rg Rl X Y m :=
  core_splitLeft (Q := M) (a := a.1.toPseudofunctor) (X := X.1.toPseudofunctor)
    (NG := readMiddle k A h g X Y (c.1.obj m))
    (NK := (h X).hom.trans.naturality (b.1.map ((l Y).hom.trans.app m)))
    (NΓ := readMiddle k A (tensorFamily h g) l X Y m)
    (splitIso_tensorMonoidality k A Rh Rg X Y (c.1.obj m))
    (squareComm_readTensorFamily k A h g X ((l Y).hom.trans.app m))
    ((h X).hom.trans.naturality_comp _ _)
    ((splitIso_tensorMonoidality k A
      (tensorMonoidality (OppEnd.monoidal k A).pentagonator Rh Rg) Rl X Y m).trans
      (congrArg (fun e ↦ readTensorFamily k A (tensorFamily h g) l
          ((OppEnd.monoidal k A).tensorObj X Y) m ≪≫ readComp e (splitIso k A
            (tensorMonoidality (OppEnd.monoidal k A).pentagonator Rh Rg X Y) (c.1.obj m)) ≪≫
          mergeIso (readMiddle k A (tensorFamily h g) l X Y m) (X.1.mapComp _ _))
        (core_comp_mapComp (Q := M) (F := b.1.toPseudofunctor) (G := a.1.toPseudofunctor)
          (splitIso k A (Rl X Y) m))))

end Family

variable (h : TwoHalfBraiding (OppEnd.monoidal k A) a) (g : TwoHalfBraiding (OppEnd.monoidal k A) b)
  (l : TwoHalfBraiding (OppEnd.monoidal k A) c)

/-- **The cell over an associator is monoidal.** -/
theorem associatorCell_cellMonoidal_oppEnd :
    CellMonoidal
      (tensorMonoidality (OppEnd.monoidal k A).pentagonator
        (tensorMonoidality (OppEnd.monoidal k A).pentagonator h.monoidality g.monoidality)
        l.monoidality)
      (tensorMonoidality (OppEnd.monoidal k A).pentagonator h.monoidality
        (tensorMonoidality (OppEnd.monoidal k A).pentagonator g.monoidality l.monoidality))
      (associatorCell (OppEnd.monoidal k A).pentagonator h.app g.app l.app) := by
  refine (cellMonoidal_iff k A _ _ _).2 fun X Y m ↦ ?_
  rw [cellSquare_associatorCell, cellSquare_associatorCell, cellSquare_associatorCell]
  exact core_identitySplit (Q := M) X.1.toPseudofunctor Y.1.toPseudofunctor
    (splitIso_familyLeft k A h.monoidality g.monoidality l.monoidality X Y m)
    (splitIso_familyRight k A h.monoidality g.monoidality l.monoidality X Y m)

end FurtherProofs.EmergentFermions

end
