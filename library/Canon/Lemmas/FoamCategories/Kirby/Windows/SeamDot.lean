/-
Quantum degrees shared between two consecutive stages, and the dots at their points.
-/
import Canon.Lemmas.FoamCategories.Kirby.Planar.PlaceSlide
import Canon.Lemmas.FoamCategories.Kirby.Windows.StageShift

/-!
# Dots at the seam of two stages

Two consecutive stages share the quantum shift of their composite in any way, since both are the
shifted complex of the stack of their words.  Moving shifts between them passes the dots at all
points, and moving two from the lower stage to the upper takes the dot at a point on top of the
lower stage to the dot at the same point below the upper stage.

## Main definitions

* `FoamCat.stagePairIso`: two stages as their stacked words, shifted.
* `FoamCat.stageShareIso`: quantum degrees moved between two stages.
* `FoamCat.seamStageIso`: two quantum degrees moved from a stage to the one above it.

## Main results

* `FoamCat.stageDot_share_below`, `FoamCat.stageDot_share_above`, `FoamCat.stageDot_share_seam`:
  moving passes the dots.
* `FoamCat.stageDot_seam`: the dots at the seam.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n m c : ℕ}

section Complexes

variable (Y : TangleKom k (n + m)) (X : TangleKom k (m + c)) (h q h' q' Q : ℤ)

/-- Two shifted complexes as their stack, shifted. -/
def pairArrowIso (e : q' + q = Q) :
    komArrow (Y.shift h q) ≫ komArrow (X.shift h' q') ≅
      komArrow ((X.stack Y).shift (h' + h) Q) :=
  tangleKomIso (toHtpy.mapIso (splitShiftIso X Y rfl e))

/-- A dot on the lower complex, whiskered, is a map of stacks. -/
theorem shiftDot_whiskerRight (x : Fin (n + m)) :
    shiftDot Y x h q ▷ komArrow (X.shift h' q') =
      toHtpy.map (stackHom (𝟙 (X.shift h' q').1) (movedDot Y x h q)) :=
  (congrArg (stackClass · _) (classId_eq _)).trans (stackClass_map _ _)

/-- A dot on the upper complex, whiskered, is a map of stacks. -/
theorem whiskerLeft_shiftDot (x : Fin (m + c)) :
    komArrow (Y.shift h q) ◁ shiftDot X x h' q' =
      toHtpy.map (stackHom (movedDot X x h' q') (𝟙 (Y.shift h q).1)) :=
  (congrArg (stackClass _ ·) (classId_eq _)).trans (stackClass_map _ _)

/-- A dot below the lower complex is the dot below the stack. -/
theorem shiftDot_pair_below (e : q' + q = Q) (i : Fin n) :
    shiftDot Y (boundaryEquiv n m (Sum.inl i)) h q ▷ komArrow (X.shift h' q') ≫
        (pairArrowIso Y X h (q + 2) h' q' (Q + 2) (by omega)).hom =
      (pairArrowIso Y X h q h' q' Q e).hom ≫
        shiftDot (X.stack Y) (boundaryEquiv n c (Sum.inl i)) (h' + h) Q := by
  rw [shiftDot_whiskerRight]
  exact (toHtpy.map_comp _ _).symm.trans ((congrArg toHtpy.map (stackHom_movedDot_lower
    (X := X) (Y := Y) (h := h') (h' := h) rfl e (by omega) (stackPair_bottom i))).trans
      (toHtpy.map_comp _ _))

/-- A dot on top of the upper complex is the dot on top of the stack. -/
theorem shiftDot_pair_above (e : q' + q = Q) (i : Fin c) :
    komArrow (Y.shift h q) ◁ shiftDot X (boundaryEquiv m c (Sum.inr i)) h' q' ≫
        (pairArrowIso Y X h q h' (q' + 2) (Q + 2) (by omega)).hom =
      (pairArrowIso Y X h q h' q' Q e).hom ≫
        shiftDot (X.stack Y) (boundaryEquiv n c (Sum.inr i)) (h' + h) Q := by
  rw [whiskerLeft_shiftDot]
  exact (toHtpy.map_comp _ _).symm.trans ((congrArg toHtpy.map (stackHom_movedDot_upper
    (X := X) (Y := Y) (h := h') (h' := h) rfl e (by omega) (stackPair_top i))).trans
      (toHtpy.map_comp _ _))

/-- At the seam the two dots are one map of the stack. -/
theorem shiftDot_pair_seam {r r' : ℤ} (e : q' + q = Q) (e' : r' + r = Q) (p : Fin m) :
    (pairArrowIso Y X h r h' r' Q e').inv ≫
        shiftDot Y (boundaryEquiv n m (Sum.inr p)) h r ▷ komArrow (X.shift h' r') ≫
          (pairArrowIso Y X h (r + 2) h' r' (Q + 2) (by omega)).hom =
      (pairArrowIso Y X h q h' q' Q e).inv ≫
        komArrow (Y.shift h q) ◁ shiftDot X (boundaryEquiv m c (Sum.inl p)) h' q' ≫
          (pairArrowIso Y X h q h' (q' + 2) (Q + 2) (by omega)).hom := by
  rw [shiftDot_whiskerRight, whiskerLeft_shiftDot]
  have hs := stackHom_movedDot_seam (X := X) (Y := Y) (h := h') (q := q') (h' := h) (q' := q)
    (g := h') (r := r') (g' := h) (r' := r) (H := h' + h) (Q := Q) rfl e (by omega)
    rfl e' (by omega) (stackPair_seam p)
  rw [reshareShiftIso_eq, reshareShiftIso_eq, ← Category.assoc, Iso.comp_inv_eq] at hs
  have hh := congrArg toHtpy.map hs
  simp only [Functor.map_comp, Category.assoc] at hh
  refine Eq.trans ?_ (congrArg (toHtpy.map (splitShiftIso X Y (h := h') (h' := h) rfl e).inv ≫ ·)
    hh.symm)
  exact (toHtpy.mapIso (splitShiftIso X Y (h := h') (h' := h) rfl e)).inv_hom_id_assoc _ |>.symm

end Complexes

section Stages

variable (h q h' q' Q : ℤ) {w w' : List PlanarPiece} (hw : wordAfter n w = m)
  (hw' : wordAfter m w' = c)

variable (k) in
/-- The stacked words of two stages. -/
abbrev pairWord : TangleKom k (n + c) :=
  (castTop hw' (wordComplex k m w')).stack (castTop hw (wordComplex k n w))

/-- **Two stages are their stacked words, shifted.** -/
def stagePairIso (e : q' + q = Q) :
    towerArrow k n [(h, q, w)] hw ≫ towerArrow k m [(h', q', w')] hw' ≅
      komArrow ((pairWord k hw hw').shift (h' + h) Q) :=
  whiskerRightIso (stageShiftIso h q w hw) _ ≪≫ whiskerLeftIso _ (stageShiftIso h' q' w' hw') ≪≫
    pairArrowIso _ _ h q h' q' Q e

/-- A dot below two stages is the dot below their stacked words. -/
theorem stageDot_pair_below (e : q' + q = Q) (i : Fin n) :
    stageDot (k := k) h q w hw (boundaryEquiv n m (Sum.inl i)) ▷
        towerArrow k m [(h', q', w')] hw' ≫
        (stagePairIso h (q + 2) h' q' (Q + 2) hw hw' (by omega)).hom =
      (stagePairIso h q h' q' Q hw hw' e).hom ≫
        shiftDot (pairWord k hw hw') (boundaryEquiv n c (Sum.inl i)) (h' + h) Q := by
  simp only [stagePairIso, stageDot, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]
  rw [← whisker_exchange_assoc, shiftDot_pair_below _ _ h q h' q' Q e]

/-- A dot on top of two stages is the dot on top of their stacked words. -/
theorem stageDot_pair_above (e : q' + q = Q) (i : Fin c) :
    towerArrow k n [(h, q, w)] hw ◁
        stageDot (k := k) h' q' w' hw' (boundaryEquiv m c (Sum.inr i)) ≫
        (stagePairIso h q h' (q' + 2) (Q + 2) hw hw' (by omega)).hom =
      (stagePairIso h q h' q' Q hw hw' e).hom ≫
        shiftDot (pairWord k hw hw') (boundaryEquiv n c (Sum.inr i)) (h' + h) Q := by
  simp only [stagePairIso, stageDot, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    whiskerLeft_comp, Category.assoc]
  rw [whisker_exchange_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    whiskerLeft_inv_hom_assoc, shiftDot_pair_above _ _ h q h' q' Q e]

/-- The dots of the two stages at their seam are one dot of the stacked words. -/
theorem stageDot_pair_seam {r r' : ℤ} (e : q' + q = Q) (e' : r' + r = Q) (p : Fin m) :
    (stagePairIso h r h' r' Q hw hw' e').inv ≫
        stageDot (k := k) h r w hw (boundaryEquiv n m (Sum.inr p)) ▷
          towerArrow k m [(h', r', w')] hw' ≫
        (stagePairIso h (r + 2) h' r' (Q + 2) hw hw' (by omega)).hom =
      (stagePairIso h q h' q' Q hw hw' e).inv ≫
        towerArrow k n [(h, q, w)] hw ◁
          stageDot (k := k) h' q' w' hw' (boundaryEquiv m c (Sum.inl p)) ≫
        (stagePairIso h q h' (q' + 2) (Q + 2) hw hw' (by omega)).hom := by
  simp only [stagePairIso, stageDot, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc, inv_hom_whiskerRight_assoc]
  rw [whisker_exchange_assoc, whiskerLeft_inv_hom_assoc, whisker_exchange_assoc,
    whiskerLeft_inv_hom_assoc, whisker_exchange_assoc, whiskerLeft_inv_hom_assoc,
    whisker_exchange_assoc, inv_hom_whiskerRight_assoc, shiftDot_pair_seam _ _ h q h' q' Q e e']

/-- **Quantum degrees moved between two stages.** -/
def stageShareIso {r r' : ℤ} (e : r' + r = q' + q) :
    towerArrow k n [(h, q, w)] hw ≫ towerArrow k m [(h', q', w')] hw' ≅
      towerArrow k n [(h, r, w)] hw ≫ towerArrow k m [(h', r', w')] hw' :=
  stagePairIso h q h' q' (q' + q) hw hw' rfl ≪≫ (stagePairIso h r h' r' (q' + q) hw hw' e).symm

/-- Moving through the stack with any name of the total. -/
theorem stageShareIso_hom {r r' : ℤ} (e : r' + r = q' + q) (e₁ : q' + q = Q) :
    (stageShareIso (k := k) h q h' q' hw hw' e).hom =
      (stagePairIso h q h' q' Q hw hw' e₁).hom ≫
        (stagePairIso h r h' r' Q hw hw' (e.trans e₁)).inv := by
  subst e₁
  rfl

/-- Moving passes a dot below the two stages. -/
theorem stageDot_share_below {r r' : ℤ} (e : r' + r = q' + q) (i : Fin n) :
    stageDot (k := k) h q w hw (boundaryEquiv n m (Sum.inl i)) ▷
        towerArrow k m [(h', q', w')] hw' ≫
        (stageShareIso h (q + 2) h' q' hw hw' (r := r + 2) (r' := r') (by omega)).hom =
      (stageShareIso h q h' q' hw hw' e).hom ≫
        stageDot (k := k) h r w hw (boundaryEquiv n m (Sum.inl i)) ▷
          towerArrow k m [(h', r', w')] hw' := by
  rw [stageShareIso_hom h (q + 2) h' q' (q' + q + 2) hw hw' _ (by omega),
    stageShareIso_hom h q h' q' (q' + q) hw hw' e rfl, ← Category.assoc,
    stageDot_pair_below h q h' q' (q' + q) hw hw' rfl i, Category.assoc, Category.assoc,
    cancel_epi, Iso.eq_inv_comp, ← Category.assoc,
    ← stageDot_pair_below h r h' r' (q' + q) hw hw' e i, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- Moving passes a dot on top of the two stages. -/
theorem stageDot_share_above {r r' : ℤ} (e : r' + r = q' + q) (i : Fin c) :
    towerArrow k n [(h, q, w)] hw ◁
        stageDot (k := k) h' q' w' hw' (boundaryEquiv m c (Sum.inr i)) ≫
        (stageShareIso h q h' (q' + 2) hw hw' (r := r) (r' := r' + 2) (by omega)).hom =
      (stageShareIso h q h' q' hw hw' e).hom ≫
        towerArrow k n [(h, r, w)] hw ◁
          stageDot (k := k) h' r' w' hw' (boundaryEquiv m c (Sum.inr i)) := by
  rw [stageShareIso_hom h q h' (q' + 2) (q' + q + 2) hw hw' _ (by omega),
    stageShareIso_hom h q h' q' (q' + q) hw hw' e rfl, ← Category.assoc,
    stageDot_pair_above h q h' q' (q' + q) hw hw' rfl i, Category.assoc, Category.assoc,
    cancel_epi, Iso.eq_inv_comp, ← Category.assoc,
    ← stageDot_pair_above h r h' r' (q' + q) hw hw' e i, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- **Moving passes a dot at the seam**, on top of the lower stage before and below the upper one
after. -/
theorem stageDot_share_seam {r r' : ℤ} (e : r' + r = q' + q) (p : Fin m) :
    stageDot (k := k) h q w hw (boundaryEquiv n m (Sum.inr p)) ▷
        towerArrow k m [(h', q', w')] hw' ≫
        (stageShareIso h (q + 2) h' q' hw hw' (r := r) (r' := r' + 2) (by omega)).hom =
      (stageShareIso h q h' q' hw hw' e).hom ≫
        towerArrow k n [(h, r, w)] hw ◁
          stageDot (k := k) h' r' w' hw' (boundaryEquiv m c (Sum.inl p)) := by
  rw [stageShareIso_hom h (q + 2) h' q' (q' + q + 2) hw hw' _ (by omega),
    stageShareIso_hom h q h' q' (q' + q) hw hw' e rfl, Category.assoc, ← cancel_epi
      (stagePairIso (k := k) h q h' q' (q' + q) hw hw' rfl).inv, Iso.inv_hom_id_assoc,
    ← cancel_mono (stagePairIso (k := k) h r h' (r' + 2) (q' + q + 2) hw hw' (by omega)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact stageDot_pair_seam h r h' r' (q' + q) hw hw' e rfl p

/-- **Two quantum degrees moved from a stage to the one above it.** -/
def seamStageIso :
    towerArrow k n [(h, q + 2, w)] hw ≫ towerArrow k m [(h', q', w')] hw' ≅
      towerArrow k n [(h, q, w)] hw ≫ towerArrow k m [(h', q' + 2, w')] hw' :=
  stageShareIso h (q + 2) h' q' hw hw' (by omega)

/-- **The dots at the seam**: on top of the lower stage and below the upper one. -/
theorem stageDot_seam (p : Fin m) :
    stageDot (k := k) h q w hw (boundaryEquiv n m (Sum.inr p)) ▷
        towerArrow k m [(h', q', w')] hw' ≫ (seamStageIso h q h' q' hw hw').hom =
      towerArrow k n [(h, q, w)] hw ◁
        stageDot h' q' w' hw' (boundaryEquiv m c (Sum.inl p)) := by
  refine (stageDot_share_seam h q h' q' hw hw' (r := q) (r' := q') rfl p).trans ?_
  simp [stageShareIso]

end Stages

end FoamCat

end
