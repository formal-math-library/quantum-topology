/-
Dots on strands between two smoothings that make circles.
-/
import Canon.Lemmas.FoamCategories.Kirby.Planar.StackedTop
import Canon.Lemmas.FoamCategories.Kirby.UnknotSatellite.SeamDots
import Canon.Lemmas.FoamCategories.Kirby.Windows.StageShift

/-!
# Dots on strands between two smoothings

Shifted straight strands between two smoothings without other ends get dots, one after another, on
strands of different circles.  The composite does not vanish.

## Main definitions

* `FoamCat.StrandsRun`: a composite of dots on some strands.

## Main results

* `FoamCat.StrandsRun.exists_comp_ne_zero`: the dots do not vanish.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] {b : ℕ}

/-- The composites of dots on the strands of a list. -/
inductive StrandsRun : List (Fin b) → ∀ {q q' : ℤ},
    (strandsArrow k b 0 q ⟶ strandsArrow k b 0 q') → Prop
  /-- No dot. -/
  | nil (q : ℤ) : StrandsRun [] (𝟙 (strandsArrow k b 0 q))
  /-- One more dot, before the others. -/
  | cons (p : Fin b) {L : List (Fin b)} {q q' : ℤ}
      {G : strandsArrow k b 0 (q + 2) ⟶ strandsArrow k b 0 q'} (h : StrandsRun L G) :
      StrandsRun (p :: L) (strandsDot p 0 q ≫ G)

/-- Shifted strands below a smoothing. -/
def belowSmoothingIso (O : Smoothing (b + 0)) (q : ℤ) :
    strandsArrow k b 0 q ≫ komArrow (TangleKom.single (k := k) O 0 0) ≅
      komArrow (summandKom 0 (ShiftedDotted.of k O q)) :=
  belowArrowIso _ 0 q ≪≫ tangleKomIso (toHtpy.mapIso (singleShiftIso O 0 q 0 (zero_add q).symm))

/-- A dot on the strands is the dot of the smoothing. -/
theorem strandsDot_belowSmoothingIso (O : Smoothing (b + 0)) (p : Fin b) (q : ℤ) :
    strandsDot p 0 q ▷ komArrow (TangleKom.single (k := k) O 0 0) ≫
        (belowSmoothingIso O (q + 2)).hom =
      (belowSmoothingIso O q).hom ≫
        toHtpy.map (oneSummandHom 0 (smoothingDot O (Fin.castAdd 0 p) q)) := by
  rw [belowSmoothingIso, Iso.trans_hom, ← Category.assoc, strandsDot_whiskerRight]
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) ?_
  exact (toHtpy.map_comp _ _).symm.trans
    ((congrArg toHtpy.map (singleShiftIso_dot O (Fin.castAdd 0 p) 0 q 0 (zero_add q).symm)).trans
      (toHtpy.map_comp _ _))

/-- Several dots on the strands are dots of the smoothing. -/
theorem StrandsRun.exists_smoothing (O : Smoothing (b + 0)) {L : List (Fin b)} {q q' : ℤ}
    {G : strandsArrow k b 0 q ⟶ strandsArrow k b 0 q'} (h : StrandsRun L G) :
    ∃ φ : ShiftedDotted.of k O q ⟶ ShiftedDotted.of k O q',
      φ.hom = Cob3Dotl.homMk k (upperDots O L) ∧
        G ▷ komArrow (TangleKom.single (k := k) O 0 0) ≫ (belowSmoothingIso O q').hom =
          (belowSmoothingIso O q).hom ≫ toHtpy.map (oneSummandHom 0 φ) := by
  induction h with
  | nil q =>
    refine ⟨𝟙 _, (Cob3Dotl.homMk_id k O).symm, ?_⟩
    rw [id_whiskerRight, Category.id_comp, oneSummandHom_id]
    exact ((congrArg (_ ≫ ·) (toHtpy.map_id _)).trans (Category.comp_id _)).symm
  | @cons p L q q' G h ih =>
    obtain ⟨φ, hφ, e⟩ := ih
    refine ⟨smoothingDot O (Fin.castAdd 0 p) q ≫ φ,
      (congrArg (Cob3Dotl.homMk k (dotAt O (.inl (Fin.castAdd 0 p))) ≫ ·) hφ).trans
        (Cob3Dotl.homMk_comp k _ _), ?_⟩
    rw [comp_whiskerRight, Category.assoc, e, ← Category.assoc, strandsDot_belowSmoothingIso,
      Category.assoc]
    exact congrArg (_ ≫ ·) (map_oneSummandHom_comp _ _ 0)

/-- **Dots on strands of different circles** between two smoothings do not vanish. -/
theorem StrandsRun.exists_comp_ne_zero {A : (⟨0⟩ : TangleBicat k) ⟶ ⟨b⟩}
    {C : (⟨b⟩ : TangleBicat k) ⟶ ⟨0⟩} {Y : ShiftedDotted k (0 + b)} {O : Smoothing (b + 0)}
    (α : A ≅ komArrow (summandKom 0 Y)) (γ : C ≅ komArrow (TangleKom.single (k := k) O 0 0))
    {L : List (Fin b)} {q q' : ℤ} {G : strandsArrow k b 0 q ⟶ strandsArrow k b 0 q'}
    (h : StrandsRun L G) (hL : (L.map (seamLoop (ShiftedDotted.of k O q) Y)).Nodup) {s : ℤ}
    (hs : s = q + Y.shift + (stackObj (ShiftedDotted.of k O q) Y).smoothing.loopCount) :
    ∃ u : komArrow (summandKom (0 + 0) (ShiftedDotted.emptyShifted k s)) ⟶
        A ≫ strandsArrow k b 0 q ≫ C, u ≫ A ◁ G ▷ C ≠ 0 := by
  obtain ⟨φ, hφ, e⟩ := h.exists_smoothing O
  obtain ⟨u, hu⟩ := exists_comp_map_stackHom_ne_zero hφ Y hL hs 0 0
  let χ := fun q : ℤ => whiskerRightIso α (strandsArrow k b 0 q ≫ C) ≪≫
    whiskerLeftIso (komArrow (summandKom 0 Y))
      (whiskerLeftIso (strandsArrow k b 0 q) γ ≪≫ belowSmoothingIso O q)
  let g : komArrow (summandKom 0 (ShiftedDotted.of k O q)) ⟶
    komArrow (summandKom 0 (ShiftedDotted.of k O q')) := toHtpy.map (oneSummandHom 0 φ)
  have e₁ : komArrow (summandKom 0 Y) ◁ g = toHtpy.map (stackHom
      (X := summandKom 0 (ShiftedDotted.of k O q)) (X' := summandKom 0 (ShiftedDotted.of k O q'))
      (Y := summandKom 0 Y) (Y' := summandKom 0 Y) (oneSummandHom 0 φ) (𝟙 _)) :=
    (congrArg (stackClass _ ·) (classId_eq _)).trans (stackClass_map _ _)
  have e₂ : A ◁ G ▷ C ≫ (χ q').hom = (χ q).hom ≫ komArrow (summandKom 0 Y) ◁ g := by
    simp only [χ, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
    rw [whisker_exchange_assoc, ← whiskerLeft_comp, ← whiskerLeft_comp]
    refine congrArg (α.hom ▷ _ ≫ komArrow (summandKom 0 Y) ◁ ·) ?_
    rw [← whisker_exchange_assoc, Category.assoc]
    exact congrArg (_ ≫ ·) e
  let u' : komArrow (summandKom (0 + 0) (ShiftedDotted.emptyShifted k s)) ⟶
    komArrow (summandKom 0 Y) ≫ komArrow (summandKom 0 (ShiftedDotted.of k O q)) := u
  refine ⟨u' ≫ (χ q).inv, fun h0 => hu ?_⟩
  refine (congrArg (u' ≫ ·) e₁).symm.trans ?_
  rw [← (Iso.inv_comp_eq (χ q)).2 e₂, ← Category.assoc, ← Category.assoc, h0, Limits.zero_comp]

end FoamCat

end
