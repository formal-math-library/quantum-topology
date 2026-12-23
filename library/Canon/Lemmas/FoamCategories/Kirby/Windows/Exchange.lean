/-
Windows that share a junction: moves of its two halves commute.
-/
import Canon.Lemmas.FoamCategories.Kirby.RegionHoms
import Canon.Lemmas.FoamCategories.Kirby.Windows.Lift

/-!
# Exchange at a shared junction

Two windows share stages `Z` that split as an upper and a lower half, `[Z] ≅ [X] ≫ [Y]`.  A map
that changes the stages below and the lower half, and a map that changes the upper half and the
stages above, are carried to the windows; so carried, they commute.

## Main definitions

* `FoamCat.junctionBelow`, `FoamCat.junctionAbove`: a window read at the split junction.
* `FoamCat.lowerConj`, `FoamCat.upperConj`: maps of a half, carried to the window.

## Main results

* `FoamCat.IsLift.of_extendBelow`, `FoamCat.IsLift.of_extendAbove`: lifts from larger windows.
* `FoamCat.extend_conj_comm`: the carried maps commute in the union of the windows.
* `FoamCat.IsLift.exchange`: their lifts commute.
* `FoamCat.exists_junctionIso`: a stage whose word is the two halves splits.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n n' m p c e b : ℕ} {P Z X Y U : List TowerStage}

/-- Extending below and above in either order. -/
theorem extendAbove_extendBelow {B B' : List TowerStage} (P U : List TowerStage)
    (hP : towerAfter n P = m) (hB : towerAfter m B = c) (hB' : towerAfter m B' = c)
    (hU : towerAfter c U = e) (g : towerArrow k m B hB ⟶ towerArrow k m B' hB') :
    extendAbove U (towerAfter_window hP hB) (towerAfter_window hP hB') hU
        (towerAfter_window (towerAfter_window hP hB) hU)
        (towerAfter_window (towerAfter_window hP hB') hU)
        (extendBelow P hP hB hB' (towerAfter_window hP hB) (towerAfter_window hP hB') g) ≫
      eqToHom (towerArrow_congr (List.append_assoc P B' U)
        (towerAfter_window (towerAfter_window hP hB') hU) (towerAfter_cut hP hB' hU)) =
    eqToHom (towerArrow_congr (List.append_assoc P B U)
        (towerAfter_window (towerAfter_window hP hB) hU) (towerAfter_cut hP hB hU)) ≫
      extendBelow P hP (towerAfter_window hB hU) (towerAfter_window hB' hU)
        (towerAfter_cut hP hB hU) (towerAfter_cut hP hB' hU)
        (extendAbove U hB hB' hU (towerAfter_window hB hU) (towerAfter_window hB' hU) g) := by
  have e₀ := joinIso_assoc (k := k) (q := e) P B U hP hB hU (towerAfter_window hP hB)
    (towerAfter_window hB hU) (towerAfter_window (towerAfter_window hP hB) hU)
    (towerAfter_cut hP hB hU) rfl
  have e₁ := joinIso_assoc (k := k) (q := e) P B' U hP hB' hU (towerAfter_window hP hB')
    (towerAfter_window hB' hU) (towerAfter_window (towerAfter_window hP hB') hU)
    (towerAfter_cut hP hB' hU) rfl
  rw [← cancel_mono ((joinIso P (B' ++ U) hP (towerAfter_window hB' hU)
    (towerAfter_cut hP hB' hU)).hom ≫
      towerArrow k n P hP ◁ (joinIso B' U hB' hU (towerAfter_window hB' hU)).hom)]
  simp only [extendAbove, extendBelow, Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  simp [e₁, reassoc_of% e₀]

/-- Extending below passes renamings. -/
theorem extendBelow_eqToHom_conj (pre : List TowerStage) (hpre : towerAfter n pre = m)
    {C C' D D' : List TowerStage} (eC : C = C') (eD : D = D') {hC : towerAfter m C = e}
    {hC' : towerAfter m C' = e} {hD : towerAfter m D = e} {hD' : towerAfter m D' = e}
    (w : towerArrow k m C' hC' ⟶ towerArrow k m D hD) :
    extendBelow pre hpre hC hD' (towerAfter_window hpre hC) (towerAfter_window hpre hD')
        (eqToHom (towerArrow_congr eC hC hC') ≫ w ≫ eqToHom (towerArrow_congr eD hD hD')) =
      eqToHom (towerArrow_congr (congrArg (pre ++ ·) eC) (towerAfter_window hpre hC)
          (towerAfter_window hpre hC')) ≫
        extendBelow pre hpre hC' hD (towerAfter_window hpre hC') (towerAfter_window hpre hD) w ≫
          eqToHom (towerArrow_congr (congrArg (pre ++ ·) eD) (towerAfter_window hpre hD)
            (towerAfter_window hpre hD')) := by
  subst eC eD
  simp

namespace IsLift

variable {n' : ℕ} {S S' : List TowerStage} {hS : towerAfter n S = b}
  {hS' : towerAfter n S' = b} {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
  {W W' B B' : List TowerStage} {hW : towerAfter n' W = e} {hW' : towerAfter n' W' = e}
  {pos : ℕ} {w : towerArrow k n' W hW ⟶ towerArrow k n' W' hW'}

/-- A lift from a window with more stages above. -/
theorem of_extendAbove (h : IsLift pos w f) {hB : towerAfter n' B = c}
    {hB' : towerAfter n' B' = c} {g : towerArrow k n' B hB ⟶ towerArrow k n' B' hB'}
    (hU : towerAfter c U = e) (eW : W = B ++ U) (eW' : W' = B' ++ U)
    (hw : w = eqToHom (towerArrow_congr eW hW (towerAfter_window hB hU)) ≫
      extendAbove U hB hB' hU (towerAfter_window hB hU) (towerAfter_window hB' hU) g ≫
        eqToHom (towerArrow_congr eW'.symm (towerAfter_window hB' hU) hW')) :
    IsLift pos g f := by
  subst eW eW' hw
  obtain ⟨pre, post, hpre, hpost, rfl, rfl, hl, rfl⟩ := h
  refine ⟨pre, U ++ post, hpre, towerAfter_window hU hpost, by simp, by simp, hl, ?_⟩
  have h₁ := extendAbove_extendAbove U post hB hB' hU hpost (towerAfter_window hU hpost)
    (towerAfter_window hB hU) (towerAfter_window hB' hU)
    (towerAfter_window (towerAfter_window hB hU) hpost)
    (towerAfter_window (towerAfter_window hB' hU) hpost)
    (towerAfter_window hB (towerAfter_window hU hpost))
    (towerAfter_window hB' (towerAfter_window hU hpost)) g
  simp only [windowMap, eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [comp_eqToHom_iff] at h₁
  rw [h₁, Category.assoc]
  exact (extendBelow_eqToHom_conj pre hpre (List.append_assoc B U post)
    (List.append_assoc B' U post).symm _).trans rfl

/-- A lift from a window with more stages below. -/
theorem of_extendBelow (h : IsLift pos w f) (hP : towerAfter n' P = m)
    {hB : towerAfter m B = e} {hB' : towerAfter m B' = e}
    {g : towerArrow k m B hB ⟶ towerArrow k m B' hB'} (eW : W = P ++ B) (eW' : W' = P ++ B')
    (hw : w = eqToHom (towerArrow_congr eW hW (towerAfter_window hP hB)) ≫
      extendBelow P hP hB hB' (towerAfter_window hP hB) (towerAfter_window hP hB') g ≫
        eqToHom (towerArrow_congr eW'.symm (towerAfter_window hP hB') hW')) :
    IsLift (pos + P.length) g f := by
  subst eW eW' hw
  obtain ⟨pre, post, hpre, hpost, rfl, rfl, hl, rfl⟩ := h
  refine ⟨pre ++ P, post, towerAfter_window hpre hP, hpost, by simp, by simp,
    by simp [hl], ?_⟩
  simp only [windowMap, eqToHom_refl, Category.id_comp, Category.comp_id]
  have h₁ := extendAbove_extendBelow P post hP hB hB' hpost g
  rw [comp_eqToHom_iff] at h₁
  rw [h₁]
  have h₂ := extendBelow_extendBelow pre P hpre hP (towerAfter_window hB hpost)
    (towerAfter_window hB' hpost) (towerAfter_window hpre hP)
    (towerAfter_cut hP hB hpost) (towerAfter_cut hP hB' hpost)
    (towerAfter_window hpre (towerAfter_cut hP hB hpost))
    (towerAfter_window hpre (towerAfter_cut hP hB' hpost))
    (towerAfter_cut (towerAfter_window hpre hP) hB hpost)
    (towerAfter_cut (towerAfter_window hpre hP) hB' hpost)
    (extendAbove post hB hB' hpost (towerAfter_window hB hpost) (towerAfter_window hB' hpost) g)
  rw [eqToHom_comp_iff] at h₂
  rw [Category.assoc, extendBelow_eqToHom_conj pre hpre (List.append_assoc P B post)
    (List.append_assoc P B' post).symm, h₂]
  simp

end IsLift

/-- Stages below and a junction, read at the split. -/
def junctionBelow (hP : towerAfter n P = m) (hX : towerAfter m X = p) (hY : towerAfter p Y = c)
    (hZ : towerAfter m Z = c)
    (ζ : towerArrow k m Z hZ ≅ towerArrow k m X hX ≫ towerArrow k p Y hY) :
    towerArrow k n (P ++ Z) (towerAfter_window hP hZ) ≅
      towerArrow k n (P ++ X) (towerAfter_window hP hX) ≫ towerArrow k p Y hY :=
  joinIso P Z hP hZ _ ≪≫ whiskerLeftIso _ ζ ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (joinIso P X hP hX _).symm _

/-- A junction and stages above, read at the split. -/
def junctionAbove (hX : towerAfter m X = p) (hY : towerAfter p Y = c) (hZ : towerAfter m Z = c)
    (hU : towerAfter c U = e)
    (ζ : towerArrow k m Z hZ ≅ towerArrow k m X hX ≫ towerArrow k p Y hY) :
    towerArrow k m (Z ++ U) (towerAfter_window hZ hU) ≅
      towerArrow k m X hX ≫ towerArrow k p (Y ++ U) (towerAfter_window hY hU) :=
  joinIso Z U hZ hU _ ≪≫ whiskerRightIso ζ _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (joinIso Y U hY hU _).symm

/-- Stages below, a junction and stages above, read at the split. -/
def junctionWindow (hP : towerAfter n P = m) (hX : towerAfter m X = p) (hY : towerAfter p Y = c)
    (hZ : towerAfter m Z = c) (hU : towerAfter c U = e)
    (ζ : towerArrow k m Z hZ ≅ towerArrow k m X hX ≫ towerArrow k p Y hY) :
    towerArrow k n (P ++ (Z ++ U)) (towerAfter_cut hP hZ hU) ≅
      towerArrow k n (P ++ X) (towerAfter_window hP hX) ≫
        towerArrow k p (Y ++ U) (towerAfter_window hY hU) :=
  joinIso P (Z ++ U) hP (towerAfter_window hZ hU) _ ≪≫
    whiskerLeftIso _ (junctionAbove hX hY hZ hU ζ) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (joinIso P X hP hX _).symm _

/-- The two orders of reading at the split agree. -/
theorem junctionWindow_eq (hP : towerAfter n P = m) (hX : towerAfter m X = p)
    (hY : towerAfter p Y = c) (hZ : towerAfter m Z = c) (hU : towerAfter c U = e)
    (ζ : towerArrow k m Z hZ ≅ towerArrow k m X hX ≫ towerArrow k p Y hY) :
    eqToIso (towerArrow_congr (List.append_assoc P Z U)
        (towerAfter_window (towerAfter_window hP hZ) hU) (towerAfter_cut hP hZ hU)) ≪≫
      junctionWindow hP hX hY hZ hU ζ =
    joinIso (P ++ Z) U (towerAfter_window hP hZ) hU _ ≪≫
      whiskerRightIso (junctionBelow hP hX hY hZ ζ) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (joinIso Y U hY hU _).symm := by
  ext
  have e₀ := joinIso_assoc (k := k) (q := e) P Z U hP hZ hU (towerAfter_window hP hZ)
    (towerAfter_window hZ hU) (towerAfter_window (towerAfter_window hP hZ) hU)
    (towerAfter_cut hP hZ hU) rfl
  simp only [junctionWindow, junctionAbove, junctionBelow, Iso.trans_hom, eqToIso.hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeft_comp, comp_whiskerRight,
    Category.assoc]
  rw [reassoc_of% e₀]
  have key := whisker_exchange (joinIso (k := k) P X hP hX (towerAfter_window hP hX)).inv
    (joinIso (k := k) Y U hY hU (towerAfter_window hY hU)).inv
  simp only [associator_naturality_left_assoc]
  rw [← key]
  simp

section Conj

variable {P' Z' X' Y' U' : List TowerStage} {m' c' : ℕ}

/-- A map of the stages below and the lower half, carried to the window. -/
def lowerConj (hP : towerAfter n P = m) (hP' : towerAfter n P' = m') {hX : towerAfter m X = p}
    {hX' : towerAfter m' X' = p} {hY : towerAfter p Y = c} {hZ : towerAfter m Z = c}
    {hZ' : towerAfter m' Z' = c}
    (ζ : towerArrow k m Z hZ ≅ towerArrow k m X hX ≫ towerArrow k p Y hY)
    (ζ' : towerArrow k m' Z' hZ' ≅ towerArrow k m' X' hX' ≫ towerArrow k p Y hY)
    (g : towerArrow k n (P ++ X) (towerAfter_window hP hX) ⟶
      towerArrow k n (P' ++ X') (towerAfter_window hP' hX')) :
    towerArrow k n (P ++ Z) (towerAfter_window hP hZ) ⟶
      towerArrow k n (P' ++ Z') (towerAfter_window hP' hZ') :=
  (junctionBelow hP hX hY hZ ζ).hom ≫ g ▷ _ ≫ (junctionBelow hP' hX' hY hZ' ζ').inv

/-- A map of the upper half and the stages above, carried to the window. -/
def upperConj {hX : towerAfter m X = p} {hY : towerAfter p Y = c} {hY' : towerAfter p Y' = c'}
    {hZ : towerAfter m Z = c} {hZ' : towerAfter m Z' = c'} (hU : towerAfter c U = e)
    (hU' : towerAfter c' U' = e)
    (ζ : towerArrow k m Z hZ ≅ towerArrow k m X hX ≫ towerArrow k p Y hY)
    (ζ' : towerArrow k m Z' hZ' ≅ towerArrow k m X hX ≫ towerArrow k p Y' hY')
    (g : towerArrow k p (Y ++ U) (towerAfter_window hY hU) ⟶
      towerArrow k p (Y' ++ U') (towerAfter_window hY' hU')) :
    towerArrow k m (Z ++ U) (towerAfter_window hZ hU) ⟶
      towerArrow k m (Z' ++ U') (towerAfter_window hZ' hU') :=
  (junctionAbove hX hY hZ hU ζ).hom ≫ _ ◁ g ≫ (junctionAbove hX hY' hZ' hU' ζ').inv

/-- In the union of the windows a carried lower map is a whiskered map. -/
theorem extendAbove_lowerConj {hP : towerAfter n P = m} {hP' : towerAfter n P' = m'}
    {hX : towerAfter m X = p} {hX' : towerAfter m' X' = p} {hY : towerAfter p Y = c}
    {hZ : towerAfter m Z = c} {hZ' : towerAfter m' Z' = c} (hU : towerAfter c U = e)
    (ζ : towerArrow k m Z hZ ≅ towerArrow k m X hX ≫ towerArrow k p Y hY)
    (ζ' : towerArrow k m' Z' hZ' ≅ towerArrow k m' X' hX' ≫ towerArrow k p Y hY)
    (g : towerArrow k n (P ++ X) (towerAfter_window hP hX) ⟶
      towerArrow k n (P' ++ X') (towerAfter_window hP' hX')) :
    eqToHom (towerArrow_congr (List.append_assoc P Z U).symm (towerAfter_cut hP hZ hU)
        (towerAfter_window (towerAfter_window hP hZ) hU)) ≫
      extendAbove U (towerAfter_window hP hZ) (towerAfter_window hP' hZ') hU
        (towerAfter_window (towerAfter_window hP hZ) hU)
        (towerAfter_window (towerAfter_window hP' hZ') hU) (lowerConj hP hP' ζ ζ' g) ≫
      eqToHom (towerArrow_congr (List.append_assoc P' Z' U)
        (towerAfter_window (towerAfter_window hP' hZ') hU) (towerAfter_cut hP' hZ' hU)) =
    (junctionWindow hP hX hY hZ hU ζ).hom ≫ g ▷ _ ≫
      (junctionWindow hP' hX' hY hZ' hU ζ').inv := by
  have e₀ := congrArg Iso.hom (junctionWindow_eq hP hX hY hZ hU ζ)
  have e₁ := congrArg Iso.inv (junctionWindow_eq hP' hX' hY hZ' hU ζ')
  simp only [Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv, whiskerRightIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, eqToHom_comp_iff,
    comp_eqToHom_iff] at e₀ e₁
  simp [extendAbove, lowerConj, e₀, e₁, whisker_exchange_assoc]

/-- In the union of the windows a carried upper map is a whiskered map. -/
theorem extendBelow_upperConj {hX : towerAfter m X = p} {hY : towerAfter p Y = c}
    {hY' : towerAfter p Y' = c'} {hZ : towerAfter m Z = c} {hZ' : towerAfter m Z' = c'}
    {hU : towerAfter c U = e} {hU' : towerAfter c' U' = e} (hP : towerAfter n P = m)
    (ζ : towerArrow k m Z hZ ≅ towerArrow k m X hX ≫ towerArrow k p Y hY)
    (ζ' : towerArrow k m Z' hZ' ≅ towerArrow k m X hX ≫ towerArrow k p Y' hY')
    (g : towerArrow k p (Y ++ U) (towerAfter_window hY hU) ⟶
      towerArrow k p (Y' ++ U') (towerAfter_window hY' hU')) :
    extendBelow P hP (towerAfter_window hZ hU) (towerAfter_window hZ' hU')
        (towerAfter_cut hP hZ hU) (towerAfter_cut hP hZ' hU') (upperConj hU hU' ζ ζ' g) =
      (junctionWindow hP hX hY hZ hU ζ).hom ≫ _ ◁ g ≫
        (junctionWindow hP hX hY' hZ' hU' ζ').inv := by
  simp [extendBelow, upperConj, junctionWindow, ← whisker_exchange_assoc]

/-- Carrying respects composition below. -/
theorem lowerConj_comp {P'' Z'' X'' : List TowerStage} {m'' : ℕ} {hP : towerAfter n P = m}
    {hP' : towerAfter n P' = m'} {hP'' : towerAfter n P'' = m''} {hX : towerAfter m X = p}
    {hX' : towerAfter m' X' = p} {hX'' : towerAfter m'' X'' = p} {hY : towerAfter p Y = c}
    {hZ : towerAfter m Z = c} {hZ' : towerAfter m' Z' = c} {hZ'' : towerAfter m'' Z'' = c}
    (ζ : towerArrow k m Z hZ ≅ towerArrow k m X hX ≫ towerArrow k p Y hY)
    (ζ' : towerArrow k m' Z' hZ' ≅ towerArrow k m' X' hX' ≫ towerArrow k p Y hY)
    (ζ'' : towerArrow k m'' Z'' hZ'' ≅ towerArrow k m'' X'' hX'' ≫ towerArrow k p Y hY)
    (g : towerArrow k n (P ++ X) (towerAfter_window hP hX) ⟶
      towerArrow k n (P' ++ X') (towerAfter_window hP' hX'))
    (g' : towerArrow k n (P' ++ X') (towerAfter_window hP' hX') ⟶
      towerArrow k n (P'' ++ X'') (towerAfter_window hP'' hX'')) :
    lowerConj hP hP' ζ ζ' g ≫ lowerConj hP' hP'' ζ' ζ'' g' = lowerConj hP hP'' ζ ζ'' (g ≫ g') := by
  simp [lowerConj]

/-- Carrying respects composition above. -/
theorem upperConj_comp {Y'' Z'' U'' : List TowerStage} {c'' : ℕ} {hX : towerAfter m X = p}
    {hY : towerAfter p Y = c} {hY' : towerAfter p Y' = c'} {hY'' : towerAfter p Y'' = c''}
    {hZ : towerAfter m Z = c} {hZ' : towerAfter m Z' = c'} {hZ'' : towerAfter m Z'' = c''}
    {hU : towerAfter c U = e} {hU' : towerAfter c' U' = e} {hU'' : towerAfter c'' U'' = e}
    (ζ : towerArrow k m Z hZ ≅ towerArrow k m X hX ≫ towerArrow k p Y hY)
    (ζ' : towerArrow k m Z' hZ' ≅ towerArrow k m X hX ≫ towerArrow k p Y' hY')
    (ζ'' : towerArrow k m Z'' hZ'' ≅ towerArrow k m X hX ≫ towerArrow k p Y'' hY'')
    (g : towerArrow k p (Y ++ U) (towerAfter_window hY hU) ⟶
      towerArrow k p (Y' ++ U') (towerAfter_window hY' hU'))
    (g' : towerArrow k p (Y' ++ U') (towerAfter_window hY' hU') ⟶
      towerArrow k p (Y'' ++ U'') (towerAfter_window hY'' hU'')) :
    upperConj hU hU' ζ ζ' g ≫ upperConj hU' hU'' ζ' ζ'' g' = upperConj hU hU'' ζ ζ'' (g ≫ g') := by
  simp [upperConj]

instance isIso_lowerConj {hP : towerAfter n P = m} {hP' : towerAfter n P' = m'}
    {hX : towerAfter m X = p} {hX' : towerAfter m' X' = p} {hY : towerAfter p Y = c}
    {hZ : towerAfter m Z = c} {hZ' : towerAfter m' Z' = c}
    (ζ : towerArrow k m Z hZ ≅ towerArrow k m X hX ≫ towerArrow k p Y hY)
    (ζ' : towerArrow k m' Z' hZ' ≅ towerArrow k m' X' hX' ≫ towerArrow k p Y hY)
    (g : towerArrow k n (P ++ X) (towerAfter_window hP hX) ⟶
      towerArrow k n (P' ++ X') (towerAfter_window hP' hX')) [IsIso g] :
    IsIso (lowerConj hP hP' ζ ζ' g) := by
  unfold lowerConj
  infer_instance

instance isIso_upperConj {hX : towerAfter m X = p} {hY : towerAfter p Y = c}
    {hY' : towerAfter p Y' = c'} {hZ : towerAfter m Z = c} {hZ' : towerAfter m Z' = c'}
    {hU : towerAfter c U = e} {hU' : towerAfter c' U' = e}
    (ζ : towerArrow k m Z hZ ≅ towerArrow k m X hX ≫ towerArrow k p Y hY)
    (ζ' : towerArrow k m Z' hZ' ≅ towerArrow k m X hX ≫ towerArrow k p Y' hY')
    (g : towerArrow k p (Y ++ U) (towerAfter_window hY hU) ⟶
      towerArrow k p (Y' ++ U') (towerAfter_window hY' hU')) [IsIso g] :
    IsIso (upperConj hU hU' ζ ζ' g) := by
  unfold upperConj
  infer_instance

end Conj

section Exchange

variable {m₀ m₁ c₀ c₁ pos : ℕ} {P₀ P₁ X₀ X₁ Y₀ Y₁ U₀ U₁ Z₀₀ Z₀₁ Z₁₀ Z₁₁ : List TowerStage}
  {hP₀ : towerAfter n P₀ = m₀} {hP₁ : towerAfter n P₁ = m₁} {hX₀ : towerAfter m₀ X₀ = p}
  {hX₁ : towerAfter m₁ X₁ = p} {hY₀ : towerAfter p Y₀ = c₀} {hY₁ : towerAfter p Y₁ = c₁}
  {hU₀ : towerAfter c₀ U₀ = e} {hU₁ : towerAfter c₁ U₁ = e}
  {h₀₀ : towerAfter m₀ Z₀₀ = c₀} {h₀₁ : towerAfter m₀ Z₀₁ = c₁}
  {h₁₀ : towerAfter m₁ Z₁₀ = c₀} {h₁₁ : towerAfter m₁ Z₁₁ = c₁}

/-- **Carried maps of the two halves commute** in the union of the windows. -/
theorem extend_conj_comm
    (ζ₀₀ : towerArrow k m₀ Z₀₀ h₀₀ ≅ towerArrow k m₀ X₀ hX₀ ≫ towerArrow k p Y₀ hY₀)
    (ζ₀₁ : towerArrow k m₀ Z₀₁ h₀₁ ≅ towerArrow k m₀ X₀ hX₀ ≫ towerArrow k p Y₁ hY₁)
    (ζ₁₀ : towerArrow k m₁ Z₁₀ h₁₀ ≅ towerArrow k m₁ X₁ hX₁ ≫ towerArrow k p Y₀ hY₀)
    (ζ₁₁ : towerArrow k m₁ Z₁₁ h₁₁ ≅ towerArrow k m₁ X₁ hX₁ ≫ towerArrow k p Y₁ hY₁)
    (g : towerArrow k n (P₀ ++ X₀) (towerAfter_window hP₀ hX₀) ⟶
      towerArrow k n (P₁ ++ X₁) (towerAfter_window hP₁ hX₁))
    (g' : towerArrow k p (Y₀ ++ U₀) (towerAfter_window hY₀ hU₀) ⟶
      towerArrow k p (Y₁ ++ U₁) (towerAfter_window hY₁ hU₁)) :
    (eqToHom (towerArrow_congr (List.append_assoc P₀ Z₀₀ U₀).symm (towerAfter_cut hP₀ h₀₀ hU₀)
          (towerAfter_window (towerAfter_window hP₀ h₀₀) hU₀)) ≫
        extendAbove U₀ (towerAfter_window hP₀ h₀₀) (towerAfter_window hP₁ h₁₀) hU₀
          (towerAfter_window (towerAfter_window hP₀ h₀₀) hU₀)
          (towerAfter_window (towerAfter_window hP₁ h₁₀) hU₀) (lowerConj hP₀ hP₁ ζ₀₀ ζ₁₀ g) ≫
        eqToHom (towerArrow_congr (List.append_assoc P₁ Z₁₀ U₀)
          (towerAfter_window (towerAfter_window hP₁ h₁₀) hU₀) (towerAfter_cut hP₁ h₁₀ hU₀))) ≫
      extendBelow P₁ hP₁ (towerAfter_window h₁₀ hU₀) (towerAfter_window h₁₁ hU₁)
        (towerAfter_cut hP₁ h₁₀ hU₀) (towerAfter_cut hP₁ h₁₁ hU₁) (upperConj hU₀ hU₁ ζ₁₀ ζ₁₁ g') =
    extendBelow P₀ hP₀ (towerAfter_window h₀₀ hU₀) (towerAfter_window h₀₁ hU₁)
        (towerAfter_cut hP₀ h₀₀ hU₀) (towerAfter_cut hP₀ h₀₁ hU₁) (upperConj hU₀ hU₁ ζ₀₀ ζ₀₁ g') ≫
      eqToHom (towerArrow_congr (List.append_assoc P₀ Z₀₁ U₁).symm (towerAfter_cut hP₀ h₀₁ hU₁)
          (towerAfter_window (towerAfter_window hP₀ h₀₁) hU₁)) ≫
        extendAbove U₁ (towerAfter_window hP₀ h₀₁) (towerAfter_window hP₁ h₁₁) hU₁
          (towerAfter_window (towerAfter_window hP₀ h₀₁) hU₁)
          (towerAfter_window (towerAfter_window hP₁ h₁₁) hU₁) (lowerConj hP₀ hP₁ ζ₀₁ ζ₁₁ g) ≫
        eqToHom (towerArrow_congr (List.append_assoc P₁ Z₁₁ U₁)
          (towerAfter_window (towerAfter_window hP₁ h₁₁) hU₁) (towerAfter_cut hP₁ h₁₁ hU₁)) := by
  rw [extendAbove_lowerConj hU₀ ζ₀₀ ζ₁₀ g, extendAbove_lowerConj hU₁ ζ₀₁ ζ₁₁ g,
    extendBelow_upperConj hP₀ ζ₀₀ ζ₀₁ g', extendBelow_upperConj hP₁ ζ₁₀ ζ₁₁ g']
  simp [whisker_exchange_assoc]

/-- **Exchange at a shared junction**: the lifts of the carried maps commute. -/
theorem IsLift.exchange {S S₁ S₂ S' : List TowerStage} {hS : towerAfter n' S = b}
    {hS₁ : towerAfter n' S₁ = b} {hS₂ : towerAfter n' S₂ = b} {hS' : towerAfter n' S' = b}
    (ζ₀₀ : towerArrow k m₀ Z₀₀ h₀₀ ≅ towerArrow k m₀ X₀ hX₀ ≫ towerArrow k p Y₀ hY₀)
    (ζ₀₁ : towerArrow k m₀ Z₀₁ h₀₁ ≅ towerArrow k m₀ X₀ hX₀ ≫ towerArrow k p Y₁ hY₁)
    (ζ₁₀ : towerArrow k m₁ Z₁₀ h₁₀ ≅ towerArrow k m₁ X₁ hX₁ ≫ towerArrow k p Y₀ hY₀)
    (ζ₁₁ : towerArrow k m₁ Z₁₁ h₁₁ ≅ towerArrow k m₁ X₁ hX₁ ≫ towerArrow k p Y₁ hY₁)
    {g : towerArrow k n (P₀ ++ X₀) (towerAfter_window hP₀ hX₀) ⟶
      towerArrow k n (P₁ ++ X₁) (towerAfter_window hP₁ hX₁)}
    {g' : towerArrow k p (Y₀ ++ U₀) (towerAfter_window hY₀ hU₀) ⟶
      towerArrow k p (Y₁ ++ U₁) (towerAfter_window hY₁ hU₁)}
    {f₁ : towerArrow k n' S hS ⟶ towerArrow k n' S₁ hS₁}
    {f₂ : towerArrow k n' S₁ hS₁ ⟶ towerArrow k n' S' hS'}
    {e₂ : towerArrow k n' S hS ⟶ towerArrow k n' S₂ hS₂}
    {e₁ : towerArrow k n' S₂ hS₂ ⟶ towerArrow k n' S' hS'}
    (h₁ : IsLift pos (lowerConj hP₀ hP₁ ζ₀₀ ζ₁₀ g) f₁)
    (h₂ : IsLift (pos + P₁.length) (upperConj hU₀ hU₁ ζ₁₀ ζ₁₁ g') f₂)
    (k₂ : IsLift (pos + P₀.length) (upperConj hU₀ hU₁ ζ₀₀ ζ₀₁ g') e₂)
    (k₁ : IsLift pos (lowerConj hP₀ hP₁ ζ₀₁ ζ₁₁ g) e₁) : f₁ ≫ f₂ = e₂ ≫ e₁ := by
  obtain ⟨pre, post, hpre, hpost, eS, eS₁, hl, -⟩ := id h₁
  obtain ⟨pre', post', -, hpost', eS', eS₂, hl', -⟩ := id k₂
  obtain ⟨pre'', post'', -, -, eS₁', eT, hl'', -⟩ := id h₂
  have hq : (pre ++ P₀).length = pre'.length := by simp [hl, hl']
  obtain ⟨rfl, hp'⟩ : pre ++ P₀ = pre' ∧ Z₀₀ ++ post = (Z₀₀ ++ U₀) ++ post' :=
    List.append_inj (by rw [← eS', eS]; simp) hq
  obtain rfl : post = U₀ ++ post' :=
    List.append_cancel_left (hp'.trans (List.append_assoc _ _ _))
  have hq' : (pre ++ P₁).length = pre''.length := by simp [hl, hl'']
  obtain ⟨rfl, hp''⟩ : pre ++ P₁ = pre'' ∧
      (Z₁₀ ++ U₀) ++ post' = (Z₁₀ ++ U₀) ++ post'' :=
    List.append_inj (by rw [← eS₁', eS₁]; simp) hq'
  obtain rfl : post' = post'' := List.append_cancel_left hp''
  have mk : ∀ {W W' : List TowerStage} {T T' : List TowerStage} {hW : towerAfter n W = e}
      {hW' : towerAfter n W' = e} {hT : towerAfter n' T = b} {hT' : towerAfter n' T' = b}
      (w : towerArrow k n W hW ⟶ towerArrow k n W' hW'), T = pre ++ (W ++ post') →
      T' = pre ++ (W' ++ post') →
      ∃ f : towerArrow k n' T hT ⟶ towerArrow k n' T' hT', IsLift pos w f := fun w eT eT' =>
    hl ▸ exists_isLift w eT eT' hpre hpost'
  obtain ⟨F₁, H₁⟩ := mk (hT := hS) (hT' := hS₁)
    (eqToHom (towerArrow_congr (List.append_assoc P₀ Z₀₀ U₀).symm (towerAfter_cut hP₀ h₀₀ hU₀)
          (towerAfter_window (towerAfter_window hP₀ h₀₀) hU₀)) ≫
        extendAbove U₀ (towerAfter_window hP₀ h₀₀) (towerAfter_window hP₁ h₁₀) hU₀
          (towerAfter_window (towerAfter_window hP₀ h₀₀) hU₀)
          (towerAfter_window (towerAfter_window hP₁ h₁₀) hU₀) (lowerConj hP₀ hP₁ ζ₀₀ ζ₁₀ g) ≫
        eqToHom (towerArrow_congr (List.append_assoc P₁ Z₁₀ U₀)
          (towerAfter_window (towerAfter_window hP₁ h₁₀) hU₀) (towerAfter_cut hP₁ h₁₀ hU₀)))
    (by rw [eS]; simp) (by rw [eS₁]; simp)
  obtain ⟨F₂, H₂⟩ := mk (hT := hS₁) (hT' := hS')
    (extendBelow P₁ hP₁ (towerAfter_window h₁₀ hU₀) (towerAfter_window h₁₁ hU₁)
      (towerAfter_cut hP₁ h₁₀ hU₀) (towerAfter_cut hP₁ h₁₁ hU₁) (upperConj hU₀ hU₁ ζ₁₀ ζ₁₁ g'))
    (by rw [eS₁']; simp) (by rw [eT]; simp)
  obtain ⟨E₂, K₂⟩ := mk (hT := hS) (hT' := hS₂)
    (extendBelow P₀ hP₀ (towerAfter_window h₀₀ hU₀) (towerAfter_window h₀₁ hU₁)
      (towerAfter_cut hP₀ h₀₀ hU₀) (towerAfter_cut hP₀ h₀₁ hU₁) (upperConj hU₀ hU₁ ζ₀₀ ζ₀₁ g'))
    (by rw [eS']; simp) (by rw [eS₂]; simp)
  obtain ⟨E₁, K₁⟩ := mk (hT := hS₂) (hT' := hS')
    (eqToHom (towerArrow_congr (List.append_assoc P₀ Z₀₁ U₁).symm (towerAfter_cut hP₀ h₀₁ hU₁)
          (towerAfter_window (towerAfter_window hP₀ h₀₁) hU₁)) ≫
        extendAbove U₁ (towerAfter_window hP₀ h₀₁) (towerAfter_window hP₁ h₁₁) hU₁
          (towerAfter_window (towerAfter_window hP₀ h₀₁) hU₁)
          (towerAfter_window (towerAfter_window hP₁ h₁₁) hU₁) (lowerConj hP₀ hP₁ ζ₀₁ ζ₁₁ g) ≫
        eqToHom (towerArrow_congr (List.append_assoc P₁ Z₁₁ U₁)
          (towerAfter_window (towerAfter_window hP₁ h₁₁) hU₁) (towerAfter_cut hP₁ h₁₁ hU₁)))
    (by rw [eS₂]; simp) (by rw [eT]; simp)
  rw [h₁.eq (H₁.of_extendAbove hU₀ (List.append_assoc P₀ Z₀₀ U₀).symm
      (List.append_assoc P₁ Z₁₀ U₀).symm rfl),
    k₁.eq (K₁.of_extendAbove hU₁ (List.append_assoc P₀ Z₀₁ U₁).symm
      (List.append_assoc P₁ Z₁₁ U₁).symm rfl),
    h₂.eq (H₂.of_extendBelow hP₁ rfl rfl (by simp)),
    k₂.eq (K₂.of_extendBelow hP₀ rfl rfl (by simp))]
  have key := extend_conj_comm (hP₀ := hP₀) (hP₁ := hP₁) (hU₀ := hU₀) (hU₁ := hU₁) ζ₀₀ ζ₀₁ ζ₁₀ ζ₁₁
    g g'
  exact ((H₁.comp H₂).eq (key ▸ K₂.comp K₁))

end Exchange

/-- **A stage whose word is, up to moves, those of two halves splits.** -/
theorem exists_junctionIso {z zX zY : TowerStage}
    (hw : WordMove m z.word (zX.word ++ zY.word))
    (hcr : wordCrossings z.word = wordCrossings (zX.word ++ zY.word))
    (hh : z.hShift = zX.hShift + zY.hShift) (hq : z.qShift = zX.qShift + zY.qShift)
    (hX : towerAfter m [zX] = p) (hY : towerAfter p [zY] = c) (hZ : towerAfter m [z] = c) :
    Nonempty (towerArrow k m [z] hZ ≅ towerArrow k m [zX] hX ≫ towerArrow k p [zY] hY) := by
  obtain ⟨i⟩ := nonempty_iso_stages (k := k) (n := m) (S := [z]) (S' := [zX, zY])
    (.of_wordMove (by simpa [stagesWord] using hw)) hZ (towerAfter_window hX hY)
    (by simp [stagesHShift, stagesWord, wordCrossings_append] at hcr ⊢; omega)
    (by simp [stagesQShift, stagesHShift]; omega)
  exact ⟨(tangleKomIso i : towerArrow k m [z] hZ ≅
    towerArrow k m ([zX] ++ [zY]) (towerAfter_window hX hY)) ≪≫ joinIso [zX] [zY] hX hY _⟩

end FoamCat

end
