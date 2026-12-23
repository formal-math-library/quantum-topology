/-
A turnback taken back through a band.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandSplit

/-!
# A turnback taken back through a band

The reverses of the squares of a turnback split at a band.  A saddle of the middle stage followed
by the crossing back from the start of one way to the end of another closes the start into the
band and opens the end from it, and a saddle back of the band followed by a ring closed is one
local move, the way back and a closing.

## Main results

* `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_turn_join`: the crossing back at a band.
* `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_stop_square`: a saddle passes a closing into the
  band.
* `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_stop_death`: the closing from a death.
* `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_finger_death`: a saddle back and a ring closed.
* `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_merge_step`,
  `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_merge_top`: a saddle back passes the way back.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram)

variable {k : Type} [Field k]

namespace TangleMarking.IsBandSite

open PlanarPiece (move)

section States

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T}
  {m : Fin r → ℕ} {i : Fin r} {a P₀ : ℕ} (h : M.IsBandSite m i a P₀) {q q' : ℕ → ℤ}
  {hst : IsPassState (M.path i).length 0 true}

include h

/-- **A saddle passes a closing into the band.** -/
theorem eqUpToUnit_stop_square {β β₁ W W₁ : List PlanarPiece}
    (hp : IsApartPair k h.siteWidth h.siteWidth' β β₁ (-1)) {hW : M.IsSiteWord m i P₀ W}
    {hW₁ : M.IsSiteWord m i P₀ W₁}
    {D D₁ : Diagram (M.siteStrands m i) (M.siteStrands m i)}
    (hD : HasSmoothing k _ (W.map (move (M.siteOffset m i P₀))) D 0)
    (hD₁ : HasSmoothing k _ (W₁.map (move (M.siteOffset m i P₀))) D₁ 0)
    (hE : HasSmoothing k _ ((M.startWord m i a P₀ β).map (move (M.siteOffset m i P₀))) D 0)
    (hE₁ : HasSmoothing k _ ((M.startWord m i a P₀ β₁).map (move (M.siteOffset m i P₀))) D₁ 0)
    {g g₁ : ℤ} (hg : g - g₁ = -1)
    {L : h.passArrow k hst q q' g hp.planar ⟶ h.siteArrow k q q' g hW}
    (hL : IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_passTower hst hp.planar q q' g)
      (h.towerAfter_siteTower q q' g hW) L)
    {U : h.middleArrow k hst g hp.planar ⟶ h.middleArrow k hst g₁ hp.planar₁}
    {F : h.passArrow k hst q q' g hp.planar ⟶ h.passArrow k hst q q' g₁ hp.planar₁}
    (hU : U ≠ 0) (hF : IsLift (2 * (M.point i).1 + 1) U F)
    {V : siteStage k g hW ⟶ siteStage k g₁ hW₁}
    {R : h.siteArrow k q q' g hW ⟶ h.siteArrow k q q' g₁ hW₁}
    (hV : V ≠ 0) (hR : IsLift (2 * (M.point i).1 + 1) V R)
    {L₁ : h.passArrow k hst q q' g₁ hp.planar₁ ⟶ h.siteArrow k q q' g₁ hW₁}
    (hL₁ : IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_passTower hst hp.planar₁ q q' g₁)
      (h.towerAfter_siteTower q q' g₁ hW₁) L₁) :
    EqUpToUnit k (F ≫ L₁) (L ≫ R) := by
  obtain ⟨pre, post, hX, qX, hZ, qZ, wX, wZ, hl, -, cuts⟩ :=
    h.exists_passCuts hst m (M.reachedMultiplicity_start m i) (M.startWord m i a P₀) q q'
      (fun X Z => X = [] ∨ Z = []) (h.startWin q q')
  obtain ⟨-, eS, em, ew, c₀⟩ := cuts g β
  obtain ⟨-, eS₁, em₁, ew₁, c₁⟩ := cuts g₁ β₁
  obtain ⟨eW, -, -, -, -⟩ := cuts g W
  obtain ⟨eW₁, -, -, -, -⟩ := cuts g₁ W₁
  obtain ⟨px, py, pz, hpre, hpost⟩ := c₀ hp.planar
  obtain ⟨-, py₁, -, -, -⟩ := c₁ hp.planar₁
  have pn : IsPlanarWord (M.siteStrands m i) (M.siteStrands m i) ([] : List PlanarPiece) :=
    ⟨trivial, rfl, rfl⟩
  have w := IsPlainWindow.triple (k := k) (hx := hX) (qx := qX) (hy := 0) (g := g) (hz := hZ)
    (qz := qZ) pn hW pn (D := D) (by simpa using hD) rfl rfl
  have w' := IsPlainWindow.triple (k := k) (hx := hX) (qx := qX) (hy := 0) (g := g) (hz := hZ)
    (qz := qZ) px py pz (D := D) (ew ▸ hE) rfl rfl
  have w₁ := IsPlainWindow.triple (k := k) (hx := hX) (qx := qX) (hy := 0) (g := g₁) (hz := hZ)
    (qz := qZ) pn hW₁ pn (D := D₁) (by simpa using hD₁) rfl rfl
  have w₁' := IsPlainWindow.triple (k := k) (hx := hX) (qx := qX) (hy := 0) (g := g₁) (hz := hZ)
    (qz := qZ) px py₁ pz (D := D₁) (ew₁ ▸ hE₁) rfl rfl
  obtain ⟨f, hf, hfL⟩ := hL.exists_window_lift eS eW hl rfl rfl w'.after w.after hpre
  obtain ⟨f', hf', hfF⟩ := h.exists_cutLift hst hp hg px py py₁ pz (ew ▸ hE) (ew₁ ▸ hE₁) em em₁
    eS eS₁ hl hpre hpost hU hF
  obtain ⟨g', hg', hgL⟩ := hL₁.exists_window_lift eS₁ eW₁ hl rfl rfl w₁'.after w₁.after hpre
  exact ((hfL.comp (hR.to_window pn hW hW₁ pn eW hpre hl)).eqUpToUnit (hfF.comp hgL)
    (w'.eqUpToUnit_square w w₁' w₁ (by omega) hf (extend_straight_ne_zero pn hW hW₁ pn hV) hf'
      hg')).symm

/-- **A saddle and the death** are a closing into the band. -/
theorem eqUpToUnit_stop_death {β β₁ W : List PlanarPiece}
    (hp : IsApartPair k h.siteWidth h.siteWidth' β β₁ (-1)) {hW : M.IsSiteWord m i P₀ W}
    {D E : Diagram (M.siteStrands m i) (M.siteStrands m i)}
    (hD : HasSmoothing k _ (W.map (move (M.siteOffset m i P₀))) D 0)
    (hE : HasSmoothing k _ ((M.startWord m i a P₀ β).map (move (M.siteOffset m i P₀))) E 1)
    (hE₁ : HasSmoothing k _ ((M.startWord m i a P₀ β₁).map (move (M.siteOffset m i P₀))) D 0)
    {g g₀ : ℤ} (hg : g - g₀ = -1)
    {B : h.passArrow k hst q q' g₀ hp.planar ⟶ h.siteArrow k q q' g hW}
    (hB : IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_passTower hst hp.planar q q' g₀)
      (h.towerAfter_siteTower q q' g hW) B)
    {U : h.middleArrow k hst g hp.swap.planar ⟶ h.middleArrow k hst g₀ hp.swap.planar₁}
    {F : h.passArrow k hst q q' g hp.swap.planar ⟶ h.passArrow k hst q q' g₀ hp.swap.planar₁}
    (hU : U ≠ 0) (hF : IsLift (2 * (M.point i).1 + 1) U F)
    {L : h.passArrow k hst q q' g hp.planar₁ ⟶ h.siteArrow k q q' g hW}
    (hL : IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_passTower hst hp.planar₁ q q' g)
      (h.towerAfter_siteTower q q' g hW) L) :
    EqUpToUnit k (F ≫ B) L := by
  obtain ⟨pre, post, hX, qX, hZ, qZ, wX, wZ, hl, hside, cuts⟩ :=
    h.exists_passCuts hst m (M.reachedMultiplicity_start m i) (M.startWord m i a P₀) q q'
      (fun X Z => X = [] ∨ Z = []) (h.startWin q q')
  obtain ⟨eW, -, -, -, -⟩ := cuts g W
  obtain ⟨-, eS, em, ew, c₀⟩ := cuts g₀ β
  obtain ⟨-, eS₁, em₁, ew₁, c₁⟩ := cuts g β₁
  obtain ⟨px, py, pz, hpre, -⟩ := c₀ hp.planar
  obtain ⟨-, py₁, -, -, -⟩ := c₁ hp.planar₁
  have pn : IsPlanarWord (M.siteStrands m i) (M.siteStrands m i) ([] : List PlanarPiece) :=
    ⟨trivial, rfl, rfl⟩
  have w := IsPlainWindow.triple (k := k) (hx := hX) (qx := qX) (hy := 0) (g := g) (hz := hZ)
    (qz := qZ) pn hW pn (D := D) (by simpa using hD) rfl rfl
  have w₁ := IsPlainWindow.triple (k := k) (hx := hX) (qx := qX) (hy := 0) (g := g) (hz := hZ)
    (qz := qZ) px py₁ pz (D := D) (ew₁ ▸ hE₁) rfl rfl
  obtain ⟨α, hα, hαB⟩ := hB.exists_window_lift eS eW hl rfl rfl
    (towerAfter_planarWindow px py pz) w.after hpre
  obtain ⟨U', hU', hU'0⟩ := hF.exists_congr_window
    (D := [((0 : ℤ), g, β₁.map (move (M.siteOffset m i P₀)))])
    (D' := [((0 : ℤ), g₀, β.map (move (M.siteOffset m i P₀)))])
    (hD := py₁.after) (hD' := py.after) rfl rfl (by rw [em₁]) (by rw [em])
  obtain ⟨A, hA⟩ := h.exists_passMiddle_smoothing (k := k) hst hp.planar hp.capsCups
  obtain ⟨A₁, hA₁⟩ := h.exists_passMiddle_smoothing (k := k) hst hp.planar₁ hp.capsCups₁
  rw [em] at hA
  rw [em₁] at hA₁
  have hne := middleSaddle_comp_ne_zero px py py₁ pz w hside hA hA₁ (ew ▸ hE) (ew₁ ▸ hE₁)
    zero_le_one
    (h := 0) (g := g₀) (g₁ := g) (hx := hX) (qx := qX) (hz := hZ) (qz := qZ) rfl (by omega) hg hα
    (hU'0 hU)
  obtain ⟨f, hf, hfL⟩ := hL.exists_window_lift eS₁ eW hl rfl rfl w₁.after w.after hpre
  exact ((hU'.to_window px py₁ py pz eS₁ hpre hl).comp hαB).eqUpToUnit hfL
    (eqUpToUnit_planarStages w₁.planar.crossings w.planar.crossings ⟨_, _, w₁.smoothing⟩
      ⟨_, _, w.smoothing⟩ (w₁.hShift_eq.trans w.hShift_eq.symm) rfl
      (by rw [w₁.qShift_eq, w.qShift_eq]; omega) hne hf)

variable {hst' : IsPassState (M.path i).length (M.path i).length false}

/-- **A saddle back and a ring closed**: one move out of the band of one more, the way back and a
closing into the band. -/
theorem eqUpToUnit_finger_death {φ : h.PassFamily k hst hst' q q'}
    [∀ g β hβ, IsIso (φ g β hβ)] (hnat : h.IsNaturalPass φ)
    {β β₁ W Bp Bt : List PlanarPiece} (hp : IsApartPair k h.siteWidth h.siteWidth' β β₁ (-1))
    {hW : M.IsSiteWord m i P₀ W}
    {hBp : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ Bp}
    {hBt : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ Bt}
    {D E : Diagram (M.siteStrands m i) (M.siteStrands m i)}
    (hD : HasSmoothing k _ (W.map (move (M.siteOffset m i P₀))) D 0)
    (hE : HasSmoothing k _ ((M.startWord m i a P₀ β).map (move (M.siteOffset m i P₀))) E 1)
    (hE₁ : HasSmoothing k _ ((M.startWord m i a P₀ β₁).map (move (M.siteOffset m i P₀))) D 0)
    {D' D'' Dp Dt : Diagram (M.siteStrands (Function.update m i (m i + 2)) i)
      (M.siteStrands (Function.update m i (m i + 2)) i)}
    (hD' : HasSmoothing k _ ((M.endWord m i a P₀ β).map
      (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) D' 0)
    (hD'' : HasSmoothing k _ ((M.endWord m i a P₀ β₁).map
      (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) D'' 0)
    (hDp : HasSmoothing k _
      (Bp.map (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) Dp 0)
    (hDt : HasSmoothing k _
      (Bt.map (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) Dt 0)
    (hne : Dt ≠ D') {g g₁ g₀ : ℤ} (hg : g - g₁ = -1) (hg₁ : g₁ - g₀ = -1)
    {V : siteStage k g hBt ⟶ siteStage k g₁ hBp}
    {R : h.update.siteArrow k q q' g hBt ⟶ h.update.siteArrow k q q' g₁ hBp}
    (hV : V ≠ 0) (hR : IsLift (2 * (M.point i).1 + 1) V R)
    {C : h.update.siteArrow k q q' g₁ hBp ⟶ h.passArrow k hst' q q' g₀ hp.planar}
    (hC : IsStageMove (2 * (M.point i).1) _ _ (h.update.towerAfter_siteTower q q' g₁ hBp)
      (h.towerAfter_passTower hst' hp.planar q q' g₀) C)
    {B : h.passArrow k hst q q' g₀ hp.planar ⟶ h.siteArrow k q q' g₁ hW}
    (hB : IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_passTower hst hp.planar q q' g₀)
      (h.towerAfter_siteTower q q' g₁ hW) B)
    {C₁ : h.update.siteArrow k q q' g hBt ⟶ h.passArrow k hst' q q' g₁ hp.planar₁}
    (hC₁ : IsStageMove (2 * (M.point i).1) _ _ (h.update.towerAfter_siteTower q q' g hBt)
      (h.towerAfter_passTower hst' hp.planar₁ q q' g₁) C₁)
    {L : h.passArrow k hst q q' g₁ hp.planar₁ ⟶ h.siteArrow k q q' g₁ hW}
    (hL : IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_passTower hst hp.planar₁ q q' g₁)
      (h.towerAfter_siteTower q q' g₁ hW) L) :
    EqUpToUnit k (R ≫ C ≫ inv (φ g₀ β hp.planar) ≫ B)
      (C₁ ≫ inv (φ g₁ β₁ hp.planar₁) ≫ L) := by
  obtain ⟨U, hU, -⟩ := h.exists_middleClass (k := k) hst hp.swap hg₁
  obtain ⟨U', hU', -⟩ := h.exists_middleClass (k := k) hst' hp.swap hg₁
  obtain ⟨F, hF⟩ := h.exists_passLift hst q q' hp.planar₁ hp.planar U
  obtain ⟨F', hF'⟩ := h.exists_passLift hst' q q' hp.planar₁ hp.planar U'
  have e₁ := (h.eqUpToUnit_saddle_out hD' hD'' hDp hDt hp.swap hne hg hg₁ hV hR hC hC₁ hU'
    hF').comp_right (inv (φ g₀ β hp.planar) ≫ B)
  have e₂ := ((hnat hp.swap hg₁ hU hU' hF hF').comp_left
    (C₁ ≫ inv (φ g₁ β₁ hp.planar₁))).comp_right (inv (φ g₀ β hp.planar) ≫ B)
  have e₃ := (h.eqUpToUnit_stop_death hp hD hE hE₁ hg₁ hB hU hF hL).comp_left
    (C₁ ≫ inv (φ g₁ β₁ hp.planar₁))
  simp only [Category.assoc, IsIso.inv_hom_id_assoc, IsIso.hom_inv_id_assoc] at e₁ e₂ e₃ ⊢
  exact e₁.trans (e₂.trans e₃)

/-- **A saddle back passes a closing into the band**: out of the band of one more, the way back
and the closing, then the saddle of the closed words. -/
theorem eqUpToUnit_merge_step {φ : h.PassFamily k hst hst' q q'}
    [∀ g β hβ, IsIso (φ g β hβ)] (hnat : h.IsNaturalPass φ)
    {β β₁ W W₁ Bp Bt : List PlanarPiece} (hp : IsApartPair k h.siteWidth h.siteWidth' β β₁ (-1))
    {hW : M.IsSiteWord m i P₀ W} {hW₁ : M.IsSiteWord m i P₀ W₁}
    {hBp : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ Bp}
    {hBt : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ Bt}
    {D D₁ : Diagram (M.siteStrands m i) (M.siteStrands m i)}
    (hD : HasSmoothing k _ (W.map (move (M.siteOffset m i P₀))) D 0)
    (hD₁ : HasSmoothing k _ (W₁.map (move (M.siteOffset m i P₀))) D₁ 0)
    (hE : HasSmoothing k _ ((M.startWord m i a P₀ β).map (move (M.siteOffset m i P₀))) D 0)
    (hE₁ : HasSmoothing k _ ((M.startWord m i a P₀ β₁).map (move (M.siteOffset m i P₀))) D₁ 0)
    {D' D'' Dp Dt : Diagram (M.siteStrands (Function.update m i (m i + 2)) i)
      (M.siteStrands (Function.update m i (m i + 2)) i)}
    (hD' : HasSmoothing k _ ((M.endWord m i a P₀ β₁).map
      (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) D' 0)
    (hD'' : HasSmoothing k _ ((M.endWord m i a P₀ β).map
      (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) D'' 0)
    (hDp : HasSmoothing k _
      (Bp.map (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) Dp 0)
    (hDt : HasSmoothing k _
      (Bt.map (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) Dt 0)
    (hne : Dt ≠ D') {g g₁ g₀ : ℤ} (hg : g - g₁ = -1) (hg₁ : g₁ - g₀ = -1)
    {V : siteStage k g hBt ⟶ siteStage k g₁ hBp}
    {R : h.update.siteArrow k q q' g hBt ⟶ h.update.siteArrow k q q' g₁ hBp}
    (hV : V ≠ 0) (hR : IsLift (2 * (M.point i).1 + 1) V R)
    {C : h.update.siteArrow k q q' g₁ hBp ⟶ h.passArrow k hst' q q' g₀ hp.planar₁}
    (hC : IsStageMove (2 * (M.point i).1) _ _ (h.update.towerAfter_siteTower q q' g₁ hBp)
      (h.towerAfter_passTower hst' hp.planar₁ q q' g₀) C)
    {L₁ : h.passArrow k hst q q' g₀ hp.planar₁ ⟶ h.siteArrow k q q' g₀ hW₁}
    (hL₁ : IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_passTower hst hp.planar₁ q q' g₀)
      (h.towerAfter_siteTower q q' g₀ hW₁) L₁)
    {C₁ : h.update.siteArrow k q q' g hBt ⟶ h.passArrow k hst' q q' g₁ hp.planar}
    (hC₁ : IsStageMove (2 * (M.point i).1) _ _ (h.update.towerAfter_siteTower q q' g hBt)
      (h.towerAfter_passTower hst' hp.planar q q' g₁) C₁)
    {L : h.passArrow k hst q q' g₁ hp.planar ⟶ h.siteArrow k q q' g₁ hW}
    (hL : IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_passTower hst hp.planar q q' g₁)
      (h.towerAfter_siteTower q q' g₁ hW) L)
    {Vw : siteStage k g₁ hW ⟶ siteStage k g₀ hW₁}
    {Rw : h.siteArrow k q q' g₁ hW ⟶ h.siteArrow k q q' g₀ hW₁}
    (hVw : Vw ≠ 0) (hRw : IsLift (2 * (M.point i).1 + 1) Vw Rw) :
    EqUpToUnit k (R ≫ C ≫ inv (φ g₀ β₁ hp.planar₁) ≫ L₁)
      ((C₁ ≫ inv (φ g₁ β hp.planar) ≫ L) ≫ Rw) := by
  obtain ⟨U, hU, -⟩ := h.exists_middleClass (k := k) hst hp hg₁
  obtain ⟨U', hU', -⟩ := h.exists_middleClass (k := k) hst' hp hg₁
  obtain ⟨F, hF⟩ := h.exists_passLift hst q q' hp.planar hp.planar₁ U
  obtain ⟨F', hF'⟩ := h.exists_passLift hst' q q' hp.planar hp.planar₁ U'
  have e₁ := (h.eqUpToUnit_saddle_out hD' hD'' hDp hDt hp hne hg hg₁ hV hR hC hC₁ hU'
    hF').comp_right (inv (φ g₀ β₁ hp.planar₁) ≫ L₁)
  have e₂ := ((hnat hp hg₁ hU hU' hF hF').comp_left
    (C₁ ≫ inv (φ g₁ β hp.planar))).comp_right (inv (φ g₀ β₁ hp.planar₁) ≫ L₁)
  have e₃ := (h.eqUpToUnit_stop_square hp hD hD₁ hE hE₁ hg₁ hL hU hF hVw hRw hL₁).comp_left
    (C₁ ≫ inv (φ g₁ β hp.planar))
  simp only [Category.assoc, IsIso.inv_hom_id_assoc, IsIso.hom_inv_id_assoc] at e₁ e₂ e₃ ⊢
  exact e₁.trans (e₂.trans e₃)

end States

section Two

variable {r r' : ℕ} {u v : List Bool} {T : FramedTangle r u v} {T' : FramedTangle r' u v}
  {M : TangleMarking T} {M' : TangleMarking T'} {m : Fin r → ℕ} {m₁ : Fin r' → ℕ} {i : Fin r}
  {i' : Fin r'} {a a' P₀ P₀' : ℕ} (h : M.IsBandSite m i a P₀) (h' : M'.IsBandSite m₁ i' a' P₀')
  {q q' : ℕ → ℤ}

include h h'

/-- **A turnback joins at a band**: a saddle and back from the start of one way to the end of
another are a closing into the band and the saddle that opens the end from it.  The second marking
may be another one, with the same towers at the site. -/
theorem eqUpToUnit_turn_join (hlev : (M.point i).1 = (M'.point i').1)
    (hn : M.siteStrands (Function.update m i (m i + 2)) i = M'.siteStrands m₁ i')
    (hT : ∀ g β, M.siteTower (Function.update m i (m i + 2)) i P₀ q q' g β =
      M'.siteTower m₁ i' P₀' q q' g β)
    {hst : IsPassState (M.path i).length (M.path i).length false}
    {hst' : IsPassState (M'.path i').length 0 true} {μ β β₁ W : List PlanarPiece}
    {hμ : IsPlanarWord h.siteWidth h.siteWidth' μ}
    (hp : IsApartPair k h'.siteWidth h'.siteWidth' β₁ β (-1))
    {hW : M'.IsSiteWord m₁ i' P₀' W}
    {D₀ : Diagram (M.siteStrands (Function.update m i (m i + 2)) i)
      (M.siteStrands (Function.update m i (m i + 2)) i)}
    {D D₁ : Diagram (M'.siteStrands m₁ i') (M'.siteStrands m₁ i')}
    (hμD : HasSmoothing k _ ((M.endWord m i a P₀ μ).map
      (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) D₀ 0) (eD : HEq D₀ D)
    (hW₁ : HasSmoothing k _ (W.map (move (M'.siteOffset m₁ i' P₀'))) D₁ 0)
    (hE : HasSmoothing k _ ((M'.startWord m₁ i' a' P₀' β).map
      (move (M'.siteOffset m₁ i' P₀'))) D 0)
    (hE₁ : HasSmoothing k _ ((M'.startWord m₁ i' a' P₀' β₁).map
      (move (M'.siteOffset m₁ i' P₀'))) D₁ 0)
    {g g₁ : ℤ} (hg : g - g₁ = -1)
    {θ : h'.passArrow k hst' q q' g₁ hp.planar₁ ⟶ h.passArrow k hst q q' g₁ hμ}
    (hθ : IsStageMove (2 * (M.point i).1) _ _ (h'.towerAfter_passTower hst' hp.planar₁ q q' g₁)
      (h.towerAfter_passTower hst hμ q q' g₁) θ)
    {U : h'.middleArrow k hst' g hp.planar ⟶ h'.middleArrow k hst' g₁ hp.planar₁}
    {F : h'.passArrow k hst' q q' g hp.planar ⟶ h'.passArrow k hst' q q' g₁ hp.planar₁}
    (hU : U ≠ 0) (hF : IsLift (2 * (M'.point i').1 + 1) U F)
    {L : h'.passArrow k hst' q q' g hp.planar ⟶ h'.siteArrow k q q' g hW}
    (hL : IsStageMove (2 * (M'.point i').1) _ _ (h'.towerAfter_passTower hst' hp.planar q q' g)
      (h'.towerAfter_siteTower q q' g hW) L)
    {S : h'.siteArrow k q q' g hW ⟶ h.passArrow k hst q q' g₁ hμ}
    (hS : IsStageMove (2 * (M.point i).1) _ _ (h'.towerAfter_siteTower q q' g hW)
      (h.towerAfter_passTower hst hμ q q' g₁) S) :
    EqUpToUnit k (F ≫ θ) (L ≫ S) := by
  obtain ⟨pre, post, hX, qX, hZ, qZ, wX, wZ, hl, -, cuts⟩ :=
    h.exists_passCuts hst _ (M.reachedMultiplicity_end m i) (M.endWord m i a P₀) q q'
      (fun X Z => X = [] ∨ Z = []) (h.endWin q q')
  obtain ⟨pre', post', hX', qX', hZ', qZ', wX', wZ', hl', -, cuts'⟩ :=
    h'.exists_passCuts hst' m₁ (M'.reachedMultiplicity_start m₁ i') (M'.startWord m₁ i' a' P₀')
      q q' (fun X Z => X = [] ∨ Z = []) (h'.startWin q q')
  obtain ⟨e₀, -, -, -, -⟩ := cuts 0 []
  obtain ⟨e₀', -, -, -, -⟩ := cuts' 0 []
  obtain ⟨rfl, e'⟩ := List.append_inj (e₀.symm.trans ((hT 0 []).trans e₀'))
    (hl.trans ((congrArg (2 * ·) hlev).trans hl'.symm))
  simp only [List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq, and_true,
    List.map_nil, true_and] at e'
  obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ := e'
  obtain ⟨-, eS, em, ew, c₀⟩ := cuts g₁ μ
  obtain ⟨-, eβ₁, em₁, ew₁, c₁⟩ := cuts' g β₁
  obtain ⟨-, eβ, em', ew', c'⟩ := cuts' g₁ β
  obtain ⟨eW, -, -, -, -⟩ := cuts' g W
  obtain ⟨px, py, pz, -, -⟩ := c₀ hμ
  obtain ⟨px', py₁, pz', hpre, hpost⟩ := c₁ hp.planar
  obtain ⟨-, py', -, -, -⟩ := c' hp.planar₁
  have key : ∀ {n₀ : ℕ} {E₀ : Diagram n₀ n₀} {x y z : List PlanarPiece}
      (hx : IsPlanarWord n₀ (M.midBelow m i (M.path i).length false).sum x)
      (hy : IsPlanarWord (M.midBelow m i (M.path i).length false).sum
        (M.midAbove m i (M.path i).length false).sum y)
      (hz : IsPlanarWord (M.midAbove m i (M.path i).length false).sum n₀ z),
      n₀ = M'.siteStrands m₁ i' → HEq E₀ D → HasSmoothing k n₀ (x ++ y ++ z) E₀ 0 →
      IsPlainWindow k (M'.siteStrands m₁ i') (M'.siteStrands m₁ i')
        [(hX, qX, x), (0, g₁, y), (hZ, qZ, z)] D (hX + 0 + hZ) (qX + g₁ + qZ) := by
    rintro _ _ x y z hx hy hz rfl hD hs
    obtain rfl := eq_of_heq hD
    exact IsPlainWindow.triple hx hy hz hs rfl rfl
  have pn : IsPlanarWord (M'.siteStrands m₁ i') (M'.siteStrands m₁ i') ([] : List PlanarPiece) :=
    ⟨trivial, rfl, rfl⟩
  have wμ := key px py pz hn eD (ew ▸ hμD)
  have w' := IsPlainWindow.triple (k := k) (hx := hX) (qx := qX) (hy := 0) (g := g₁) (hz := hZ)
    (qz := qZ) px' py' pz' (D := D) (ew' ▸ hE) rfl rfl
  have w₁ := IsPlainWindow.triple (k := k) (hx := hX) (qx := qX) (hy := 0) (g := g) (hz := hZ)
    (qz := qZ) pn hW pn (D := D₁) (by simpa using hW₁) rfl rfl
  have w₁' := IsPlainWindow.triple (k := k) (hx := hX) (qx := qX) (hy := 0) (g := g) (hz := hZ)
    (qz := qZ) px' py₁ pz' (D := D₁) (ew₁ ▸ hE₁) rfl rfl
  obtain ⟨f, hf, hfθ⟩ := hθ.exists_window_lift eβ eS hl rfl rfl w'.after wμ.after hpre
  obtain ⟨f', hf', hfF⟩ := h'.exists_cutLift hst' hp hg px' py₁ py' pz' (ew₁ ▸ hE₁) (ew' ▸ hE)
    em₁ em' eβ₁ eβ hl' hpre hpost hU hF
  obtain ⟨s, hs, hsS⟩ := hS.exists_window_lift eW eS hl rfl rfl w₁.after wμ.after hpre
  obtain ⟨l, hl₀, hlL⟩ := hL.exists_window_lift eβ₁ eW hl' rfl rfl w₁'.after w₁.after hpre
  rw [← hlev] at hfF hlL
  exact ((hlL.comp hsS).eqUpToUnit (hfF.comp hfθ)
    (w₁'.eqUpToUnit_square w₁ w' wμ (by omega) hl₀ hs hf' hf)).symm

/-- **A saddle back passes the crossing back at a band**: out of the band of one more, the way
back and a closing, then the move that opens the end of the other way. -/
theorem eqUpToUnit_merge_top (hlev : (M.point i).1 = (M'.point i').1)
    (hn : M.siteStrands (Function.update m i (m i + 2)) i = M'.siteStrands m₁ i')
    (hT : ∀ g β, M.siteTower (Function.update m i (m i + 2)) i P₀ q q' g β =
      M'.siteTower m₁ i' P₀' q q' g β)
    {hst : IsPassState (M.path i).length (M.path i).length false}
    {hs₀ : IsPassState (M'.path i').length 0 true}
    {hs₁ : IsPassState (M'.path i').length (M'.path i').length false}
    {φ : h'.PassFamily k hs₀ hs₁ q q'} [∀ g β hβ, IsIso (φ g β hβ)] (hnat : h'.IsNaturalPass φ)
    {μ β β₁ W Bp Bt : List PlanarPiece} {hμ : IsPlanarWord h.siteWidth h.siteWidth' μ}
    (hp : IsApartPair k h'.siteWidth h'.siteWidth' β₁ β (-1))
    {hW : M'.IsSiteWord m₁ i' P₀' W}
    {hBp : M'.IsSiteWord (Function.update m₁ i' (m₁ i' + 2)) i' P₀' Bp}
    {hBt : M'.IsSiteWord (Function.update m₁ i' (m₁ i' + 2)) i' P₀' Bt}
    {D₀ : Diagram (M.siteStrands (Function.update m i (m i + 2)) i)
      (M.siteStrands (Function.update m i (m i + 2)) i)}
    {D D₁ : Diagram (M'.siteStrands m₁ i') (M'.siteStrands m₁ i')}
    (hμD : HasSmoothing k _ ((M.endWord m i a P₀ μ).map
      (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) D₀ 0) (eD : HEq D₀ D)
    (hW₁ : HasSmoothing k _ (W.map (move (M'.siteOffset m₁ i' P₀'))) D₁ 0)
    (hE : HasSmoothing k _ ((M'.startWord m₁ i' a' P₀' β).map
      (move (M'.siteOffset m₁ i' P₀'))) D 0)
    (hE₁ : HasSmoothing k _ ((M'.startWord m₁ i' a' P₀' β₁).map
      (move (M'.siteOffset m₁ i' P₀'))) D₁ 0)
    {D' D'' Dp Dt : Diagram (M'.siteStrands (Function.update m₁ i' (m₁ i' + 2)) i')
      (M'.siteStrands (Function.update m₁ i' (m₁ i' + 2)) i')}
    (hD' : HasSmoothing k _ ((M'.endWord m₁ i' a' P₀' β).map
      (move (M'.siteOffset (Function.update m₁ i' (m₁ i' + 2)) i' P₀'))) D' 0)
    (hD'' : HasSmoothing k _ ((M'.endWord m₁ i' a' P₀' β₁).map
      (move (M'.siteOffset (Function.update m₁ i' (m₁ i' + 2)) i' P₀'))) D'' 0)
    (hDp : HasSmoothing k _
      (Bp.map (move (M'.siteOffset (Function.update m₁ i' (m₁ i' + 2)) i' P₀'))) Dp 0)
    (hDt : HasSmoothing k _
      (Bt.map (move (M'.siteOffset (Function.update m₁ i' (m₁ i' + 2)) i' P₀'))) Dt 0)
    (hne : Dt ≠ D') {g g₁ g₀ : ℤ} (hg : g - g₁ = -1) (hg₁ : g₁ - g₀ = -1)
    {V : siteStage k g hBt ⟶ siteStage k g₁ hBp}
    {R : h'.update.siteArrow k q q' g hBt ⟶ h'.update.siteArrow k q q' g₁ hBp}
    (hV : V ≠ 0) (hR : IsLift (2 * (M'.point i').1 + 1) V R)
    {C : h'.update.siteArrow k q q' g₁ hBp ⟶ h'.passArrow k hs₁ q q' g₀ hp.planar₁}
    (hC : IsStageMove (2 * (M'.point i').1) _ _ (h'.update.towerAfter_siteTower q q' g₁ hBp)
      (h'.towerAfter_passTower hs₁ hp.planar₁ q q' g₀) C)
    {θ : h'.passArrow k hs₀ q q' g₀ hp.planar₁ ⟶ h.passArrow k hst q q' g₀ hμ}
    (hθ : IsStageMove (2 * (M.point i).1) _ _ (h'.towerAfter_passTower hs₀ hp.planar₁ q q' g₀)
      (h.towerAfter_passTower hst hμ q q' g₀) θ)
    {C₁ : h'.update.siteArrow k q q' g hBt ⟶ h'.passArrow k hs₁ q q' g₁ hp.planar}
    (hC₁ : IsStageMove (2 * (M'.point i').1) _ _ (h'.update.towerAfter_siteTower q q' g hBt)
      (h'.towerAfter_passTower hs₁ hp.planar q q' g₁) C₁)
    {L : h'.passArrow k hs₀ q q' g₁ hp.planar ⟶ h'.siteArrow k q q' g₁ hW}
    (hL : IsStageMove (2 * (M'.point i').1) _ _ (h'.towerAfter_passTower hs₀ hp.planar q q' g₁)
      (h'.towerAfter_siteTower q q' g₁ hW) L)
    {S : h'.siteArrow k q q' g₁ hW ⟶ h.passArrow k hst q q' g₀ hμ}
    (hS : IsStageMove (2 * (M.point i).1) _ _ (h'.towerAfter_siteTower q q' g₁ hW)
      (h.towerAfter_passTower hst hμ q q' g₀) S) :
    EqUpToUnit k (R ≫ C ≫ inv (φ g₀ β hp.planar₁) ≫ θ)
      ((C₁ ≫ inv (φ g₁ β₁ hp.planar) ≫ L) ≫ S) := by
  obtain ⟨U, hU, -⟩ := h'.exists_middleClass (k := k) hs₀ hp hg₁
  obtain ⟨U', hU', -⟩ := h'.exists_middleClass (k := k) hs₁ hp hg₁
  obtain ⟨F, hF⟩ := h'.exists_passLift hs₀ q q' hp.planar hp.planar₁ U
  obtain ⟨F', hF'⟩ := h'.exists_passLift hs₁ q q' hp.planar hp.planar₁ U'
  have e₁ := (h'.eqUpToUnit_saddle_out hD' hD'' hDp hDt hp hne hg hg₁ hV hR hC hC₁ hU'
    hF').comp_right (inv (φ g₀ β hp.planar₁) ≫ θ)
  have e₂ := ((hnat hp hg₁ hU hU' hF hF').comp_left
    (C₁ ≫ inv (φ g₁ β₁ hp.planar))).comp_right (inv (φ g₀ β hp.planar₁) ≫ θ)
  have e₃ := (h.eqUpToUnit_turn_join h' hlev hn hT hp hμD eD hW₁ hE hE₁ hg₁ hθ hU hF hL
    hS).comp_left (C₁ ≫ inv (φ g₁ β₁ hp.planar))
  simp only [Category.assoc, IsIso.inv_hom_id_assoc, IsIso.hom_inv_id_assoc] at e₁ e₂ e₃ ⊢
  exact e₁.trans (e₂.trans e₃)

end Two

end TangleMarking.IsBandSite

end FoamCat

end
