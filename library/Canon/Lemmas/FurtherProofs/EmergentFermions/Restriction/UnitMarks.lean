/-
The half-braidings of a marked object at the two marks of the unit.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.ComparedPassages
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.CentreUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.PastedComponents

/-!
# The half-braidings at the two marks of the unit

The unit has its own mark and an opposite one `u`. Let `X` be a half-braided object among the marked
objects, with trivialised double half-braidings with both. The trivialisations compare the
components of `X` at the two marks.

* `FurtherProofs.EmergentFermions.Restriction.unitWith`: the unit with a mark.
* `FurtherProofs.EmergentFermions.MarkedBraiding.exists_isCarried_of_isCentral`: the comparison is
  carried to the components at opposite marks of any object.
* `FurtherProofs.EmergentFermions.MarkedBraiding.isCarriedLeft_inv_of_multiply`: at the unit it is
  carried to its inverse.
-/

universe x w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M} {R : Restriction.{x} MC}
  {U : CentreUnit MC} {u : R.Mark MC.tensorUnit.unit}

/-- The unit object with a mark, with its half-braiding. -/
def Restriction.unitWith (hu : R.Admits ⟨MC.tensorUnit.unit, u⟩ U.braiding) :
    HalfBraided R.monoidal :=
  ⟨⟨MC.tensorUnit.unit, u⟩, Restriction.halfBraiding U.braiding hu⟩

variable [∀ a b : M, Preadditive (a ⟶ b)] {P : R.Parity} {X : HalfBraided R.monoidal}

namespace MarkedBraiding

/-- **The comparison at the two marks of the unit is carried to every object**, in the same way from
both sides, when the trivialisations are central. -/
theorem exists_isCarried_of_isCentral (h₀ : R.Admits R.unitObj U.braiding)
    (h₁ : R.Admits ⟨MC.tensorUnit.unit, u⟩ U.braiding) (hu : P.Opposite R.unitMark u)
    {t₀ : X.braiding.app (Restriction.unitWith h₀).obj ≫
      (Restriction.unitWith h₀).braiding.app X.obj ≅ 𝟙 _}
    {t₁ : X.braiding.app (Restriction.unitWith h₁).obj ≫
      (Restriction.unitWith h₁).braiding.app X.obj ≅ 𝟙 _}
    (ht₀ : IsCentralTrivialisation t₀) (ht₁ : IsCentralTrivialisation t₁)
    {ν : (ofHalfBraiding X.braiding).app R.unitMark ≅ (ofHalfBraiding X.braiding).app u}
    (hν : ν.hom ▷ U.braiding.app X.obj.obj ≫ Restriction.Cell.val t₁.hom =
      Restriction.Cell.val t₀.hom)
    {y : M} {s s' : R.Mark y} (h : P.Opposite s s') :
    ∃ e : (ofHalfBraiding X.braiding).app s ≅ (ofHalfBraiding X.braiding).app s',
      (ofHalfBraiding X.braiding).IsCarriedLeft hu ν.hom h e.hom ∧
        (ofHalfBraiding X.braiding).IsCarriedRight hu ν.hom h e.hom := by
  let B := ofHalfBraiding X.braiding
  let S := MC.toTensorAssociator
  let I := MC.tensorUnit.unit
  let a := X.obj.obj
  let q := U.braiding.app a
  let θ₀ : B.app R.unitMark ≫ q ≅ 𝟙 (MC.tensorObj a I) := Restriction.isoBelow t₀
  let θ₁ : B.app u ≫ q ≅ 𝟙 (MC.tensorObj a I) := Restriction.isoBelow t₁
  replace hν : ν.hom ▷ q ≫ θ₁.hom = θ₀.hom := hν
  obtain ⟨l, hl, -⟩ := B.existsUnique_isPasted ν.hom (𝟙 (B.app s))
  obtain ⟨r, hr⟩ := B.exists_iso_isPasted (Iso.refl (B.app s)) ν
  replace hr : B.IsPasted (𝟙 (B.app s)) ν.hom r.hom := hr
  let γ := Restriction.isoBelow (braidingCell (Restriction.unitWith h₀).braiding.squares
    (Restriction.unitWith h₀).braiding.monoidality X.braiding.app ⟨y, s⟩)
  let b₀ := braidingCellOfParts (MC.assocUnitIso I y a) (MC.assocCounitIso a y I)
    (B.monoidality R.unitMark s) (B.square (h₀.mem ⟨y, s⟩)) (B.monoidality s R.unitMark)
  let b₁ := braidingCellOfParts (MC.assocUnitIso I y a) (MC.assocCounitIso a y I)
    (B.monoidality u s) (B.square (h₁.mem ⟨y, s⟩)) (B.monoidality s u)
  have H₀ := congrArg Restriction.Cell.val (ht₀ ⟨y, s⟩)
  have H₁ := congrArg Restriction.Cell.val (ht₁ ⟨y, s⟩)
  have hq : Bicategory.IsEquivalence q := by
    obtain ⟨E, hE⟩ := U.braiding.isEquivalence a
    exact (show Bicategory.IsEquivalence (U.braiding.braid.app a) from
      hE ▸ ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩)
  have hb := comparison_comp_cell (T := tensorRightBy S y) (T' := tensorLeftBy S y) hν γ
    (Restriction.isoBelow (idCell (tensorFamily X.braiding.app
      (Restriction.unitWith h₀).braiding.app) ⟨y, s⟩)) b₀ b₁ H₀ H₁ hq
  have hlr : SquareComm (B.square (h₀.mem ⟨y, s⟩)) (B.square (h₁.mem ⟨y, s⟩)) l r.hom := by
    refine squareComm_of_braidingCellOfParts (MC.assocUnitIso I y a) (MC.assocCounitIso a y I)
      ?_ ?_ hb (MC.assocCounitIso a I y) (MC.assocUnitIso y I a).symm
    · refine hl.trans (congrArg ((B.monoidality R.unitMark s).hom ≫ ·) ?_)
      have h : leftMap₂ (S := S) I (𝟙 (B.app s)) = 𝟙 _ := (tensorLeftBy S I).map₂_id _
      rw [h, whiskerLeft_id, whiskerLeft_id, Category.comp_id]
      rfl
    · refine hr.trans (congrArg ((B.monoidality s R.unitMark).hom ≫ ·) ?_)
      have h : rightMap₂ (S := S) (𝟙 (B.app s)) I = 𝟙 _ := (tensorRightBy S I).map₂_id _
      rw [h, id_whiskerRight, Category.id_comp]
      rfl
  have hm := P.mem (P.tensor_right s hu) h (R.right_mem s)
  obtain ⟨e, he⟩ := exists_squareComm_of_isEquivalence
    (SymBicatGeneral.isEquivalence_tensorHom S (.id a)
      (HigherFusion.isEquivalence_app MC.tensorUnit.rightUnitor y).1) (B.square (R.right_mem s))
    (B.square hm) r
  refine ⟨e, ⟨l, hl, ?_⟩, r.hom, hr, he⟩
  obtain ⟨i⟩ := U.nonempty_app_rApp_iso y
  exact (hlr.sqVPaste he).of_legsComm_iso
    ((leftComp a _ _).symm ≪≫ (tensorLeftBy S a).map₂Iso i)
    ((rightComp _ _ a).symm ≪≫ (tensorRightBy S a).map₂Iso i)
    ((B.comp (h₀.mem ⟨y, s⟩) (R.right_mem s)).comp (B.naturality _ _ i.hom))
    ((B.comp (h₁.mem ⟨y, s⟩) hm).comp (B.naturality _ _ i.hom))

/-- **At the unit the comparison at its two marks is carried to the inverse one** when the
trivialisations multiply. -/
theorem isCarriedLeft_inv_of_multiply (h₀ : R.Admits R.unitObj U.braiding)
    (h₁ : R.Admits ⟨MC.tensorUnit.unit, u⟩ U.braiding) (hu : P.Opposite R.unitMark u)
    {t₀ : X.braiding.app (Restriction.unitWith h₀).obj ≫
      (Restriction.unitWith h₀).braiding.app X.obj ≅ 𝟙 _}
    {t₁ : X.braiding.app (Restriction.unitWith h₁).obj ≫
      (Restriction.unitWith h₁).braiding.app X.obj ≅ 𝟙 _}
    (hs₀ : Multiply (Y := Restriction.unitWith h₀) (Y' := Restriction.unitWith h₁)
      (W := Restriction.unitWith h₁) (e := ⟨MC.tensorUnit.lApp _, R.left_mem u⟩)
      (Restriction.iso (U.left U.braiding X.obj.obj)) t₀ t₁ t₁)
    (hs₁ : Multiply (Y := Restriction.unitWith h₁) (Y' := Restriction.unitWith h₁)
      (W := Restriction.unitWith h₀)
      (e := ⟨MC.tensorUnit.lApp _, P.mem (P.tensor_left hu u) (P.symm hu) (R.left_mem u)⟩)
      (Restriction.iso (U.left U.braiding X.obj.obj)) t₁ t₁ t₀)
    {ν : (ofHalfBraiding X.braiding).app R.unitMark ≅ (ofHalfBraiding X.braiding).app u}
    (hν : ν.hom ▷ U.braiding.app X.obj.obj ≫ Restriction.Cell.val t₁.hom =
      Restriction.Cell.val t₀.hom) :
    (ofHalfBraiding X.braiding).IsCarriedLeft hu ν.hom (P.symm hu) ν.inv := by
  let B := ofHalfBraiding X.braiding
  let I := MC.tensorUnit.unit
  let a := X.obj.obj
  obtain ⟨T, hT, hT'⟩ := hs₀
  obtain ⟨T', hS, hS'⟩ := hs₁
  let q := U.braiding.app a
  let Q := tensorFamily U.braiding.app U.braiding.app a
  let τ : B.app (R.tensorMark R.unitMark u) ≫ Q ≅ 𝟙 (MC.tensorObj a (MC.tensorObj I I)) :=
    Restriction.isoBelow T
  let τ' : B.app (R.tensorMark u u) ≫ Q ≅ 𝟙 (MC.tensorObj a (MC.tensorObj I I)) :=
    Restriction.isoBelow T'
  let θ₀ : B.app R.unitMark ≫ q ≅ 𝟙 (MC.tensorObj a I) := Restriction.isoBelow t₀
  let θ₁ : B.app u ≫ q ≅ 𝟙 (MC.tensorObj a I) := Restriction.isoBelow t₁
  replace hν : ν.hom ▷ q ≫ θ₁.hom = θ₀.hom := hν
  have h₂ : Descent.tensorCell MC.toTensorAssociator a I I τ =
      Descent.factorsCell (B.monoidality R.unitMark u)
        (hexagonCell U.braiding.app U.braiding.app a) θ₀ θ₁ :=
    congrArg Restriction.Cell.val hT'
  have h₃ : Descent.tensorCell MC.toTensorAssociator a I I τ' =
      Descent.factorsCell (B.monoidality u u)
        (hexagonCell U.braiding.app U.braiding.app a) θ₁ θ₁ :=
    congrArg Restriction.Cell.val hS'
  obtain ⟨l, hl, -⟩ := B.existsUnique_isPasted ν.hom (𝟙 (B.app u))
  refine ⟨l, hl, ?_⟩
  have hl' : MC.assocApp a I I ◁ l ▷ MC.assocApp I I a ≫ (B.monoidality u u).hom =
      (B.monoidality R.unitMark u).hom ≫ rightMap₂ ν.hom I ▷ _ := by
    refine hl.trans (congrArg ((B.monoidality R.unitMark u).hom ≫ ·) ?_)
    have h : leftMap₂ (S := MC.toTensorAssociator) I (𝟙 (B.app u)) = 𝟙 _ :=
      (tensorLeftBy MC.toTensorAssociator I).map₂_id _
    rw [h, whiskerLeft_id, whiskerLeft_id, Category.comp_id]
  have hτ : l ▷ tensorFamily U.braiding.app U.braiding.app a ≫ τ'.hom = τ.hom :=
    eq_of_tensorCell (h₂.trans ((factorsCell_of_comm _ θ₁ hl' hν).trans (congrArg _ h₃.symm)))
  have h₄ : SquareComm (pasteNat (B.square (R.left_mem u)) (U.left U.braiding a)) (idNat _) τ.hom
      θ₁.hom := congrArg Restriction.Cell.val hT
  have h₅ : SquareComm (pasteNat (B.square (P.mem (P.tensor_left hu u) (P.symm hu) (R.left_mem u)))
      (U.left U.braiding a)) (idNat _) τ'.hom θ₀.hom := congrArg Restriction.Cell.val hS
  have h₆ := h₄.comp (h₅.inv τ' θ₀)
  have h₇ : θ₁.hom ≫ θ₀.inv = ν.inv ▷ q := by
    rw [Iso.comp_inv_eq, ← hν, inv_hom_whiskerRight_assoc]
  have h₈ : τ.hom ≫ τ'.inv = l ▷ Q := by
    rw [Iso.comp_inv_eq, hτ]
  rw [h₇, h₈] at h₆
  obtain ⟨E, hE⟩ := U.braiding.isEquivalence a
  exact h₆.of_whiskerRight _ (eqToIso (congrArg (· ≫ E.inv) hE.symm) ≪≫ E.unit.symm)

end MarkedBraiding

end FurtherProofs.EmergentFermions
