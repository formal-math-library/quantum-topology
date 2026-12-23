/-
Trivialisations at the unit commute with the 1-morphisms of the centre.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Transfer.PullBraiding
import Canon.Lemmas.FurtherTheory.FusionTwo.UnitInterchange
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension.Descent
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.UnitorCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.ComparedEndomorphisms
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.SplitTrivialisation
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.TrivialisedRetract

/-!
# Trivialisations at the unit

Let `V` be a half-braiding of the unit object `I` with a natural cell over the unitor `I ⊗ I ⟶ I`.
Trivialisations of the double half-braidings with `(I, V)` that multiply to themselves along this
cell are determined by the half-braidings. So every 1-morphism of the centre commutes with them.

## Main result

* `FurtherProofs.EmergentFermions.squareComm_unitTrivialisation`
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {C : MonoidalBicategory M}

section Passage

/-- The right unitor of `x ⊗ I` is the unitor of `I` tensored with `x`, after the associator. -/
def unitorsPaste (θ : C.tensorUnit.lApp C.tensorUnit.unit ≅ C.tensorUnit.rApp C.tensorUnit.unit)
    (x : M) : C.tensorUnit.rApp (C.tensorObj x C.tensorUnit.unit) ≅
      C.assocApp x C.tensorUnit.unit C.tensorUnit.unit ≫
        C.tensorHom (𝟙 x) (C.tensorUnit.lApp C.tensorUnit.unit) :=
  C.twoUnitors.rho x C.tensorUnit.unit ≪≫
    whiskerLeftIso _ (C.tensorHomIso (Iso.refl (𝟙 x)) θ.symm)

variable (C) in
/-- The comparison of the two unitors of the unit is natural at its identity. -/
theorem squareComm_unitorsIso
    (θ : C.tensorUnit.lApp C.tensorUnit.unit ≅ C.tensorUnit.rApp C.tensorUnit.unit) :
    SquareComm (C.tensorUnit.rNat (𝟙 C.tensorUnit.unit)) (C.tensorUnit.lNat (𝟙 C.tensorUnit.unit))
      θ.inv θ.inv :=
  let i := C.tensorIdIso C.tensorUnit.unit C.tensorUnit.unit
  SquareComm.of_legsComm_iso i.symm (Iso.refl _).symm
    (LegsComm.inv i (Iso.refl _) (legsComm_rNat_id C C.tensorUnit.unit))
    (LegsComm.inv i (Iso.refl _) (legsComm_lNat_id C C.tensorUnit.unit))
    (by simp [SquareComm, idNat])

/-- The comparison of the unitors is natural. -/
theorem squareComm_unitorsPaste
    (θ : C.tensorUnit.lApp C.tensorUnit.unit ≅ C.tensorUnit.rApp C.tensorUnit.unit) {x x' : M}
    (f : x ⟶ x') : SquareComm (C.tensorUnit.rNat (C.tensorHom f (𝟙 C.tensorUnit.unit)))
      (pasteNat (C.assocNat f (𝟙 C.tensorUnit.unit) (𝟙 C.tensorUnit.unit))
        (C.tensorNat (idNat f) (C.tensorUnit.lNat (𝟙 C.tensorUnit.unit))))
      (unitorsPaste θ x).hom (unitorsPaste θ x').hom := by
  have h : SquareComm _ _ _ _ := C.twoUnitors.rho_naturality f (𝟙 C.tensorUnit.unit)
  exact h.comp ((C.tensorNat_squareComm (SquareComm.refl _)
    (squareComm_unitorsIso C θ)).whiskerLeft _)

/-- A double passage of `x` past the unit, tensored with the unit, is the same one. -/
def unitPassage {x : M} (b : C.tensorObj x C.tensorUnit.unit ⟶ C.tensorObj C.tensorUnit.unit x)
    (v : C.tensorObj C.tensorUnit.unit x ⟶ C.tensorObj x C.tensorUnit.unit) :
    (C.tensorHom b (𝟙 C.tensorUnit.unit) ≫ C.tensorHom v (𝟙 C.tensorUnit.unit)) ≫
        C.tensorUnit.rApp (C.tensorObj x C.tensorUnit.unit) ≅
      C.tensorUnit.rApp (C.tensorObj x C.tensorUnit.unit) ≫ b ≫ v :=
  whiskerRightIso (rightComp b v C.tensorUnit.unit).symm _ ≪≫ C.tensorUnit.rNat (b ≫ v)

/-- The comparison with a double passage tensored with the unit takes trivialisations to each other.
-/
theorem unitPassage_hom {x : M}
    {b : C.tensorObj x C.tensorUnit.unit ⟶ C.tensorObj C.tensorUnit.unit x}
    {v : C.tensorObj C.tensorUnit.unit x ⟶ C.tensorObj x C.tensorUnit.unit} (t : b ≫ v ≅ 𝟙 _) :
    (unitPassage b v).hom ≫ C.tensorUnit.rApp (C.tensorObj x C.tensorUnit.unit) ◁ t.hom ≫
        (ρ_ _).hom = ((rightComp b v C.tensorUnit.unit).inv ≫ rightMap₂ t.hom C.tensorUnit.unit ≫
          (C.tensorIdIso (C.tensorObj x C.tensorUnit.unit) C.tensorUnit.unit).hom) ▷
            C.tensorUnit.rApp (C.tensorObj x C.tensorUnit.unit) ≫ (λ_ _).hom := by
  have h := C.tensorUnit.rightUnitor.hom.naturality_naturality t.hom
  have h' := legsComm_rNat_id C (C.tensorObj x C.tensorUnit.unit)
  dsimp only [LegsComm] at h'
  have h₁ : (C.tensorUnit.rNat (𝟙 (C.tensorObj x C.tensorUnit.unit))).hom ≫ (ρ_ _).hom =
      (C.tensorIdIso (C.tensorObj x C.tensorUnit.unit) C.tensorUnit.unit).hom ▷ _ ≫ (λ_ _).hom := by
    rw [Bicategory.whiskerLeft_id, Category.comp_id] at h'
    rw [← h']
    simp [idNat]
  have h₂ : (C.tensorUnit.rNat (b ≫ v)).hom ≫ C.tensorUnit.rApp _ ◁ t.hom =
    rightMap₂ t.hom C.tensorUnit.unit ▷ _ ≫ (C.tensorUnit.rNat (𝟙 _)).hom := h.symm
  simp only [unitPassage, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, comp_whiskerRight,
    Category.assoc]
  rw [reassoc_of% h₂, h₁]

/-- The comparison with a double passage tensored with the unit is natural. -/
theorem squareComm_unitPassage {x x' : M} {f : x ⟶ x'}
    {b : C.tensorObj x C.tensorUnit.unit ⟶ C.tensorObj C.tensorUnit.unit x}
    {v : C.tensorObj C.tensorUnit.unit x ⟶ C.tensorObj x C.tensorUnit.unit}
    {b' : C.tensorObj x' C.tensorUnit.unit ⟶ C.tensorObj C.tensorUnit.unit x'}
    {v' : C.tensorObj C.tensorUnit.unit x' ⟶ C.tensorObj x' C.tensorUnit.unit}
    (γ : C.tensorHom f (𝟙 C.tensorUnit.unit) ≫ b' ≅ b ≫ C.tensorHom (𝟙 C.tensorUnit.unit) f)
    (n : C.tensorHom (𝟙 C.tensorUnit.unit) f ≫ v' ≅ v ≫ C.tensorHom f (𝟙 C.tensorUnit.unit)) :
    SquareComm (pasteNat (pasteNat (C.tensorNat γ (idNat (𝟙 C.tensorUnit.unit)))
        (C.tensorNat n (idNat (𝟙 C.tensorUnit.unit))))
          (C.tensorUnit.rNat (C.tensorHom f (𝟙 C.tensorUnit.unit))))
      (pasteNat (C.tensorUnit.rNat (C.tensorHom f (𝟙 C.tensorUnit.unit))) (pasteNat γ n))
      (unitPassage b v).hom (unitPassage b' v').hom :=
  ((rightComp_inv_squareComm γ n).whiskerRight _).comp (rNat_squareComm C (pasteNat γ n))

end Passage

variable {V : TwoHalfBraiding C C.tensorUnit.unit}
  {c : CellOver C.toTensorAssociator (tensorFamily V.app V.app) V.app
    (C.tensorUnit.lApp C.tensorUnit.unit)}

/-- A trivialisation at the unit that multiplies to itself is determined by the half-braidings. -/
theorem unitTrivialisation_eq {X : HalfBraided C}
    (θ : C.tensorUnit.lApp C.tensorUnit.unit ≅ C.tensorUnit.rApp C.tensorUnit.unit)
    {t : X.braiding.app C.tensorUnit.unit ≫ V.app X.obj ≅ 𝟙 _}
    (h : Multiply (X := X) (Y := ⟨_, V⟩) (Y' := ⟨_, V⟩) (W := ⟨_, V⟩) (c X.obj) t t t) :
    ((splitCell (X.braiding.monoidality C.tensorUnit.unit C.tensorUnit.unit)
        (hexagonCell V.app V.app X.obj)).hom ≫
      (C.tensorHom (X.braiding.app C.tensorUnit.unit) (𝟙 C.tensorUnit.unit) ≫
          C.assocApp C.tensorUnit.unit X.obj C.tensorUnit.unit) ◁
        (((leftComp C.tensorUnit.unit (X.braiding.app C.tensorUnit.unit) (V.app X.obj)).inv ≫
          leftMap₂ C.tensorUnit.unit t.hom ≫
          (C.tensorIdIso C.tensorUnit.unit (C.tensorObj X.obj C.tensorUnit.unit)).hom) ▷
            (C.assocInvApp C.tensorUnit.unit X.obj C.tensorUnit.unit ≫
              C.tensorHom (V.app X.obj) (𝟙 C.tensorUnit.unit))) ≫ joinCell.hom) ▷
      C.tensorUnit.rApp (C.tensorObj X.obj C.tensorUnit.unit) =
    (comparePaste (unitorsPaste θ X.obj)
      (C.assocCounitIso X.obj C.tensorUnit.unit C.tensorUnit.unit)
      (pasteNat (X.braiding.squares (C.tensorUnit.lApp C.tensorUnit.unit)) (c X.obj))
      (unitPassage (X.braiding.app C.tensorUnit.unit) (V.app X.obj))).hom := by
  obtain ⟨T, h₁, h₂⟩ := h
  refine whiskerRight_eq_comparePaste (T := T.hom) (t := t.hom)
    (υ := C.assocUnitIso X.obj C.tensorUnit.unit C.tensorUnit.unit)
    (D := (rightComp _ _ _).symm ≪≫ (tensorRightBy C.toTensorAssociator _).map₂Iso t ≪≫
      C.tensorIdIso _ _) _ ?_ h₁ (unitPassage_hom t) ?_
  · have h := (C.assocAdjunction X.obj C.tensorUnit.unit C.tensorUnit.unit).left_triangle
    change leftZigzag (C.assocUnitIso X.obj _ _).hom (C.assocCounitIso X.obj _ _).hom = _ at h
    rw [← cancel_epi ((C.assocUnitIso X.obj C.tensorUnit.unit C.tensorUnit.unit).hom ▷ _),
      hom_inv_whiskerRight_assoc]
    have h' := congrArg (· ≫ (ρ_ _).hom) h
    simpa [leftZigzag, bicategoricalComp] using h'.symm
  · have e := factorsCell_eq (R := X.braiding.monoidality C.tensorUnit.unit C.tensorUnit.unit)
      (Q := hexagonCell V.app V.app X.obj) t t
    simp only [Category.assoc] at e ⊢
    refine e.symm.trans (h₂.symm.trans ?_)
    simp [Descent.tensorCell, bicategoricalComp]

/-- The squares of the double half-braidings with the unit at the unitor are natural. -/
theorem squareComm_afterUnitor
    (hc : CellNatural (tensorFamilySquares V.squares V.squares) V.squares c)
    {X X' : HalfBraided C} (f : X ⟶ X') :
    SquareComm
      (pasteNat (C.tensorNat (idNat (TwoHalfBraiding.Hom.hom f))
          (C.tensorUnit.lNat (𝟙 C.tensorUnit.unit))) (doubleSquare f ⟨_, V⟩))
      (pasteNat (pasteNat (cellAtTensor (TwoHalfBraiding.Hom.cell f) C.tensorUnit.unit
          C.tensorUnit.unit) (tensorSquare (V.squares (TwoHalfBraiding.Hom.hom f))
            (V.squares (TwoHalfBraiding.Hom.hom f))))
        (C.tensorNat (idNat (TwoHalfBraiding.Hom.hom f))
          (C.tensorUnit.lNat (𝟙 C.tensorUnit.unit))))
      (pasteNat (X.braiding.squares (C.tensorUnit.lApp C.tensorUnit.unit)) (c X.obj)).hom
      (pasteNat (X'.braiding.squares (C.tensorUnit.lApp C.tensorUnit.unit)) (c X'.obj)).hom := by
  have H := SquareComm.transpose _ _ _ _ _ _ (squareComm_double hc
    (TwoHalfBraiding.Hom.natural f (C.tensorUnit.lApp C.tensorUnit.unit)))
  let φ := TwoHalfBraiding.Hom.hom f
  let I := C.tensorUnit.unit
  let r : C.tensorHom φ (C.tensorHom (𝟙 I) (𝟙 I)) ≅ C.tensorHom φ (𝟙 (C.tensorObj I I)) :=
    C.tensorHomIso (Iso.refl φ) (C.tensorIdIso I I)
  have e₁ : LegsComm (C.tensorNat (idNat φ) (C.tensorUnit.lNat (𝟙 I)))
      (C.tensorInterchange φ (C.tensorUnit.lApp I)) r.hom (𝟙 _) := by
    have h := legsComm_interchange' (S := C.toTensorAssociator) (C.tensorUnit.lApp I) φ
      (C.tensorIdIso I I) (Iso.refl (𝟙 I)) (legsComm_lNat_id C I)
    exact (C.tensor.map₂_id (φ ×ₘ 𝟙 I)) ▸ h
  have e₂ : LegsComm (pasteNat (cellAtTensor (TwoHalfBraiding.Hom.cell f) I I)
      (tensorSquare (V.squares φ) (V.squares φ)))
      (pasteNat (TwoHalfBraiding.Hom.cell f (C.tensorObj I I))
        (tensorFamilySquares V.squares V.squares φ)) r.hom r.hom := by
    refine LegsComm.pasteNat (s := C.tensor.map₂ (Prod.mkHom (C.tensorIdIso I I).hom (𝟙 φ))) ?_
      (legsComm_tensorFamilySquares V.squares V.squares φ)
    exact LegsComm.inv r.symm (C.tensorHomIso (C.tensorIdIso I I) (Iso.refl φ)).symm
      (legsComm_cellAtTensor (TwoHalfBraiding.Hom.cell f) I I)
  refine SquareComm.of_legsComm_iso r.symm (Iso.refl _) ?_ ?_ (SquareComm.inv
    (pasteNat _ _).symm (pasteNat _ _).symm H)
  · exact LegsComm.inv r (Iso.refl _) (LegsComm.pasteNat e₁ (LegsComm.refl _))
  · exact LegsComm.inv r (Iso.refl _) (LegsComm.pasteNat e₂ e₁)

/-- **The 1-morphisms of the centre commute with trivialisations at the unit** that multiply to
themselves. -/
theorem squareComm_unitTrivialisation
    (hc : CellNatural (tensorFamilySquares V.squares V.squares) V.squares c) {X X' : HalfBraided C}
    {t : X.braiding.app C.tensorUnit.unit ≫ V.app X.obj ≅ 𝟙 _}
    {t' : X'.braiding.app C.tensorUnit.unit ≫ V.app X'.obj ≅ 𝟙 _}
    (h : Multiply (X := X) (Y := ⟨_, V⟩) (Y' := ⟨_, V⟩) (W := ⟨_, V⟩) (c X.obj) t t t)
    (h' : Multiply (X := X') (Y := ⟨_, V⟩) (Y' := ⟨_, V⟩) (W := ⟨_, V⟩) (c X'.obj) t' t' t')
    (f : X ⟶ X') : SquareComm (doubleSquare f ⟨_, V⟩) (idNat _) t.hom t'.hom := by
  obtain ⟨θ⟩ := nonempty_unitorsIso C
  have H := squareComm_comparePaste (squareComm_unitorsPaste θ (TwoHalfBraiding.Hom.hom f))
    (C.assocCounitIso_squareComm _ (𝟙 C.tensorUnit.unit) (𝟙 C.tensorUnit.unit))
    (squareComm_afterUnitor hc f) (squareComm_unitPassage (TwoHalfBraiding.Hom.cell f _)
      (V.squares (TwoHalfBraiding.Hom.hom f)))
  have H₁ := SquareComm.of_isEquivalence_whiskerRight
    (Bicategory.isEquivalence_app C.tensorUnit.rightUnitor _) _
    ((congrArg₂ (SquareComm _ _) (unitTrivialisation_eq θ h) (unitTrivialisation_eq θ h')).mpr H)
  have H₂ := SquareComm.of_comp_left (squareComm_splitCell (TwoHalfBraiding.Hom.monoidal f _ _)
    (hexagonCell_squareComm (V.squares _) (V.squares _))) H₁
  have H₃ := SquareComm.of_comp_right squareComm_joinCell H₂
  have H₄ := SquareComm.of_isEquivalence_whiskerLeft
    ((SymBicatGeneral.isEquivalence_tensorHom _ (Transfer.isEquivalence_braiding X.braiding _)
      (.id _)).comp (Bicategory.isEquivalence_app C.associator ((_, _), _))) _ H₃
  have H₅ := SquareComm.of_isEquivalence_whiskerRight
    ((TensorComparison.isEquivalence_app C.associator ((_, _), _)).2.comp
      (SymBicatGeneral.isEquivalence_tensorHom _ (Transfer.isEquivalence_braiding V _) (.id _)))
    _ H₄
  have H₆ := SquareComm.of_comp_left (σ := (leftComp _ _ _).symm) (σ' := (leftComp _ _ _).symm)
    (leftComp_inv_squareComm _ _) H₅
  have H₇ := SquareComm.of_comp_right C.tensorIdIso_squareComm H₆
  have : ((tensorLeftBy C.toTensorAssociator C.tensorUnit.unit).mapFunctor
    (C.tensorObj X.obj C.tensorUnit.unit) (C.tensorObj X'.obj C.tensorUnit.unit)).IsEquivalence :=
    have : ((Pseudofunctor.id M).mapFunctor (C.tensorObj X.obj C.tensorUnit.unit)
        (C.tensorObj X'.obj C.tensorUnit.unit)).IsEquivalence :=
      inferInstanceAs (𝟭 (C.tensorObj X.obj C.tensorUnit.unit ⟶ _)).IsEquivalence
    FurtherTheory.isEquivalence_mapFunctor_of_equivalence (Q := Pseudofunctor.id M)
      C.tensorUnit.leftUnitor _ _
  refine SquareComm.of_map (tensorLeftBy C.toTensorAssociator C.tensorUnit.unit) ?_
  rw [tensorLeftBy_mapSquare, tensorLeftBy_mapSquare]
  exact H₇

end FurtherProofs.EmergentFermions

end
