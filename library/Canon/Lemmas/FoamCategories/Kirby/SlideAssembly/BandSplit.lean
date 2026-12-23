/-
A turnback split off at a band.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteFingers

/-!
# A turnback split at a band

Where no circle closes, a square of moves between windows of planar stages with two of its sides
of degree zero commutes up to a unit.  So a turnback that reaches a band at the end of a way, goes
on at the start of the next and is joined to the band by a saddle splits into the saddle that
closes it and the start of the next turnback, out of the band.  A turnback born at the mark and
joined to the band is such a start too, and so the saddle back after a ring is one saddle, the way
and another saddle.

## Main results

* `FoamCat.IsPlainWindow.eqUpToUnit_square`: the squares.
* `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_turn_split`: the split at a band.
* `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_start_square`: a saddle passes such a start.
* `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_start_birth`: the start from a birth.
* `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_finger`: a ring and the saddle back.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram)

variable {k : Type} [Field k] {n c : ℕ}

/-- **A square of moves between plain windows with two sides of degree zero** commutes up to a
unit. -/
theorem IsPlainWindow.eqUpToUnit_square {B B₁ B₂ B₃ : List TowerStage} {D D' : Diagram n c}
    {H Q Q' : ℤ} (h : IsPlainWindow k n c B D H Q) (h₁ : IsPlainWindow k n c B₁ D H Q)
    (h₂ : IsPlainWindow k n c B₂ D' H Q') (h₃ : IsPlainWindow k n c B₃ D' H Q')
    (hQ : -1 ≤ Q - Q') {f : towerArrow k n B h.after ⟶ towerArrow k n B₁ h₁.after} (hf : f ≠ 0)
    {g : towerArrow k n B₁ h₁.after ⟶ towerArrow k n B₃ h₃.after} (hg : g ≠ 0)
    {f' : towerArrow k n B h.after ⟶ towerArrow k n B₂ h₂.after} (hf' : f' ≠ 0)
    {g' : towerArrow k n B₂ h₂.after ⟶ towerArrow k n B₃ h₃.after} (hg' : g' ≠ 0) :
    EqUpToUnit k (f ≫ g) (f' ≫ g') := by
  have := h.isIso_of_ne_zero h₁ hf
  have := h₂.isIso_of_ne_zero h₃ hg'
  exact eqUpToUnit_planarStages h.planar.crossings h₃.planar.crossings ⟨_, _, h.smoothing⟩
    ⟨_, _, h₃.smoothing⟩ (h.hShift_eq.trans h₃.hShift_eq.symm) rfl
    (by rw [h.qShift_eq, h₃.qShift_eq]; omega) (isIso_comp_ne_zero f hg)
    (comp_isIso_ne_zero hf' g')

namespace TangleMarking.IsBandSite

open PlanarPiece (move)

section States

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T}
  {m m' : Fin r → ℕ} {i : Fin r} {a P₀ x : ℕ} {e : Bool} (h : M.IsBandSite m i a P₀)
  {q q' : ℕ → ℤ}

include h

/-- **A map of the middle stage of a state in the windows of its cut**: a nonzero map, where no
circle closes. -/
theorem exists_cutLift (hst : IsPassState (M.path i).length x e) {β β₁ : List PlanarPiece}
    {δ g g₁ : ℤ} (hp : IsApartPair k h.siteWidth h.siteWidth' β β₁ δ) (hg : g - g₁ = δ)
    {pre post : List TowerStage} {hX qX hZ qZ : ℤ} {wX wZ : List PlanarPiece}
    (px : IsPlanarWord (M.siteStrands m' i) (M.midBelow m i x e).sum wX)
    (py : IsPlanarWord (M.midBelow m i x e).sum (M.midAbove m i x e).sum
      (β.map (move (M.siteOffset m' i P₀))))
    (py₁ : IsPlanarWord (M.midBelow m i x e).sum (M.midAbove m i x e).sum
      (β₁.map (move (M.siteOffset m' i P₀))))
    (pz : IsPlanarWord (M.midAbove m i x e).sum (M.siteStrands m' i) wZ)
    {E E₁ : Diagram (M.siteStrands m' i) (M.siteStrands m' i)}
    (hE : HasSmoothing k _ (wX ++ β.map (move (M.siteOffset m' i P₀)) ++ wZ) E 0)
    (hE₁ : HasSmoothing k _ (wX ++ β₁.map (move (M.siteOffset m' i P₀)) ++ wZ) E₁ 0)
    (em : (M.passRows m i a P₀ x e).middle β = β.map (move (M.siteOffset m' i P₀)))
    (em₁ : (M.passRows m i a P₀ x e).middle β₁ = β₁.map (move (M.siteOffset m' i P₀)))
    (eS : M.passTower m i a P₀ x e q q' g β = pre ++
      ([(hX, qX, wX), (0, g, β.map (move (M.siteOffset m' i P₀))), (hZ, qZ, wZ)] ++ post))
    (eS₁ : M.passTower m i a P₀ x e q q' g₁ β₁ = pre ++
      ([(hX, qX, wX), (0, g₁, β₁.map (move (M.siteOffset m' i P₀))), (hZ, qZ, wZ)] ++ post))
    (hl : pre.length = 2 * (M.point i).1) (hpre : towerAfter u.length pre = M.siteStrands m' i)
    (hpost : towerAfter (M.siteStrands m' i) post = v.length)
    {U : h.middleArrow k hst g hp.planar ⟶ h.middleArrow k hst g₁ hp.planar₁}
    {F : h.passArrow k hst q q' g hp.planar ⟶ h.passArrow k hst q q' g₁ hp.planar₁}
    (hU : U ≠ 0) (hF : IsLift (2 * (M.point i).1 + 1) U F) :
    ∃ f : towerArrow k (M.siteStrands m' i)
        [(hX, qX, wX), ((0 : ℤ), g, β.map (move (M.siteOffset m' i P₀))), (hZ, qZ, wZ)]
        (towerAfter_planarWindow px py pz) ⟶
      towerArrow k (M.siteStrands m' i)
        [(hX, qX, wX), ((0 : ℤ), g₁, β₁.map (move (M.siteOffset m' i P₀))), (hZ, qZ, wZ)]
        (towerAfter_planarWindow px py₁ pz),
      f ≠ 0 ∧ IsLift (2 * (M.point i).1) f F := by
  obtain ⟨U', hU', hU'0⟩ := hF.exists_congr_window
    (D := [((0 : ℤ), g, β.map (move (M.siteOffset m' i P₀)))])
    (D' := [((0 : ℤ), g₁, β₁.map (move (M.siteOffset m' i P₀)))])
    (hD := py.after) (hD' := py₁.after) rfl rfl (by rw [em]) (by rw [em₁])
  obtain ⟨-, f, hf, hfU⟩ := exists_middleWindow (hx := hX) (qx := qX) (hz := hZ) (qz := qZ)
    (h := 0) (g := g) (g₁ := g₁) px py py₁ pz hE hE₁
    (fun A A₁ hA hA₁ => h.apart_passMiddle hst hp A A₁ (by rwa [em]) (by rwa [em₁]))
    hp.le hg (hU'0 hU)
  obtain ⟨F₁, hF₁⟩ := exists_isLift f (hS := h.towerAfter_passTower hst hp.planar q q' g)
    (hS' := h.towerAfter_passTower hst hp.planar₁ q q' g₁) eS eS₁ hpre hpost
  rw [hl] at hF₁
  obtain rfl : F₁ = F := (hfU hF₁).eq hU'
  exact ⟨f, hf, hF₁⟩

variable {hst : IsPassState (M.path i).length 0 true}

/-- **A saddle passes a start out of the band.** -/
theorem eqUpToUnit_start_square {β β₁ W W₁ : List PlanarPiece}
    (hp : IsApartPair k h.siteWidth h.siteWidth' β β₁ (-1)) {hW : M.IsSiteWord m i P₀ W}
    {hW₁ : M.IsSiteWord m i P₀ W₁}
    {D D₁ : Diagram (M.siteStrands m i) (M.siteStrands m i)}
    (hD : HasSmoothing k _ (W.map (move (M.siteOffset m i P₀))) D 0)
    (hD₁ : HasSmoothing k _ (W₁.map (move (M.siteOffset m i P₀))) D₁ 0)
    (hE : HasSmoothing k _ ((M.startWord m i a P₀ β).map (move (M.siteOffset m i P₀))) D 0)
    (hE₁ : HasSmoothing k _ ((M.startWord m i a P₀ β₁).map (move (M.siteOffset m i P₀))) D₁ 0)
    {g g₁ : ℤ} (hg : g - g₁ = -1)
    {L : h.siteArrow k q q' g hW ⟶ h.passArrow k hst q q' g hp.planar}
    (hL : IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_siteTower q q' g hW)
      (h.towerAfter_passTower hst hp.planar q q' g) L)
    {U : h.middleArrow k hst g hp.planar ⟶ h.middleArrow k hst g₁ hp.planar₁}
    {F : h.passArrow k hst q q' g hp.planar ⟶ h.passArrow k hst q q' g₁ hp.planar₁}
    (hU : U ≠ 0) (hF : IsLift (2 * (M.point i).1 + 1) U F)
    {V : siteStage k g hW ⟶ siteStage k g₁ hW₁}
    {R : h.siteArrow k q q' g hW ⟶ h.siteArrow k q q' g₁ hW₁}
    (hV : V ≠ 0) (hR : IsLift (2 * (M.point i).1 + 1) V R)
    {L₁ : h.siteArrow k q q' g₁ hW₁ ⟶ h.passArrow k hst q q' g₁ hp.planar₁}
    (hL₁ : IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_siteTower q q' g₁ hW₁)
      (h.towerAfter_passTower hst hp.planar₁ q q' g₁) L₁) :
    EqUpToUnit k (L ≫ F) (R ≫ L₁) := by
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
  obtain ⟨f, hf, hfL⟩ := hL.exists_window_lift eW eS hl rfl rfl w.after w'.after hpre
  obtain ⟨f', hf', hfF⟩ := h.exists_cutLift hst hp hg px py py₁ pz (ew ▸ hE) (ew₁ ▸ hE₁) em em₁
    eS eS₁ hl hpre hpost hU hF
  obtain ⟨g', hg', hgL⟩ := hL₁.exists_window_lift eW₁ eS₁ hl rfl rfl w₁.after w₁'.after hpre
  exact (hfL.comp hfF).eqUpToUnit ((hR.to_window pn hW hW₁ pn eW hpre hl).comp hgL)
    (w.eqUpToUnit_square w' w₁ w₁' (by omega) hf hf' (extend_straight_ne_zero pn hW hW₁ pn hV) hg')

/-- **A birth and the saddle into the band** are a start out of the band. -/
theorem eqUpToUnit_start_birth {β β₁ W : List PlanarPiece}
    (hp : IsApartPair k h.siteWidth h.siteWidth' β β₁ (-1)) {hW : M.IsSiteWord m i P₀ W}
    {D E : Diagram (M.siteStrands m i) (M.siteStrands m i)}
    (hD : HasSmoothing k _ (W.map (move (M.siteOffset m i P₀))) D 0)
    (hE : HasSmoothing k _ ((M.startWord m i a P₀ β).map (move (M.siteOffset m i P₀))) E 1)
    (hE₁ : HasSmoothing k _ ((M.startWord m i a P₀ β₁).map (move (M.siteOffset m i P₀))) D 0)
    {g g₀ : ℤ} (hg : g₀ - g = -1)
    {B : h.siteArrow k q q' g hW ⟶ h.passArrow k hst q q' g₀ hp.planar}
    (hB : IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_siteTower q q' g hW)
      (h.towerAfter_passTower hst hp.planar q q' g₀) B)
    {U : h.middleArrow k hst g₀ hp.planar ⟶ h.middleArrow k hst g hp.planar₁}
    {F : h.passArrow k hst q q' g₀ hp.planar ⟶ h.passArrow k hst q q' g hp.planar₁}
    (hU : U ≠ 0) (hF : IsLift (2 * (M.point i).1 + 1) U F)
    {L : h.siteArrow k q q' g hW ⟶ h.passArrow k hst q q' g hp.planar₁}
    (hL : IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_siteTower q q' g hW)
      (h.towerAfter_passTower hst hp.planar₁ q q' g) L) :
    EqUpToUnit k (B ≫ F) L := by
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
  obtain ⟨α, hα, hαB⟩ := hB.exists_window_lift eW eS hl rfl rfl w.after
    (towerAfter_planarWindow px py pz) hpre
  obtain ⟨U', hU', hU'0⟩ := hF.exists_congr_window
    (D := [((0 : ℤ), g₀, β.map (move (M.siteOffset m i P₀)))])
    (D' := [((0 : ℤ), g, β₁.map (move (M.siteOffset m i P₀)))])
    (hD := py.after) (hD' := py₁.after) rfl rfl (by rw [em]) (by rw [em₁])
  obtain ⟨A, hA⟩ := h.exists_passMiddle_smoothing (k := k) hst hp.planar hp.capsCups
  obtain ⟨A₁, hA₁⟩ := h.exists_passMiddle_smoothing (k := k) hst hp.planar₁ hp.capsCups₁
  rw [em] at hA
  rw [em₁] at hA₁
  have hne := comp_middleSaddle_ne_zero px py py₁ pz w hside hA hA₁ (ew ▸ hE) (ew₁ ▸ hE₁)
    zero_le_one (h := 0) (g := g₀) (g₁ := g) (hx := hX) (qx := qX) (hz := hZ) (qz := qZ) rfl
    (by omega) hg hα
    (hU'0 hU)
  obtain ⟨f, hf, hfL⟩ := hL.exists_window_lift eW eS₁ hl rfl rfl w.after w₁.after hpre
  exact (hαB.comp (hU'.to_window px py py₁ pz eS hpre hl)).eqUpToUnit hfL
    (eqUpToUnit_planarStages w.planar.crossings w₁.planar.crossings ⟨_, _, w.smoothing⟩
      ⟨_, _, w₁.smoothing⟩ (w.hShift_eq.trans w₁.hShift_eq.symm) rfl
      (by rw [w.qShift_eq, w₁.qShift_eq]; omega) hne hf)

variable {hst' : IsPassState (M.path i).length (M.path i).length false}

/-- **A ring and the saddle back**: a start out of the band, the way, and one saddle into the band
of one more. -/
theorem eqUpToUnit_finger {φ : h.PassFamily k hst hst' q q'} (hnat : h.IsNaturalPass φ)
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
    (hne : D' ≠ Dt) {g g₀ g₁ : ℤ} (hg : g₀ - g = -1) (hg₁ : g - g₁ = -1)
    {B : h.siteArrow k q q' g hW ⟶ h.passArrow k hst q q' g₀ hp.planar}
    (hB : IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_siteTower q q' g hW)
      (h.towerAfter_passTower hst hp.planar q q' g₀) B)
    {C : h.passArrow k hst' q q' g₀ hp.planar ⟶ h.update.siteArrow k q q' g hBp}
    (hC : IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_passTower hst' hp.planar q q' g₀)
      (h.update.towerAfter_siteTower q q' g hBp) C)
    {V : siteStage k g hBp ⟶ siteStage k g₁ hBt}
    {R : h.update.siteArrow k q q' g hBp ⟶ h.update.siteArrow k q q' g₁ hBt}
    (hV : V ≠ 0) (hR : IsLift (2 * (M.point i).1 + 1) V R)
    {L : h.siteArrow k q q' g hW ⟶ h.passArrow k hst q q' g hp.planar₁}
    (hL : IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_siteTower q q' g hW)
      (h.towerAfter_passTower hst hp.planar₁ q q' g) L)
    {C₂ : h.passArrow k hst' q q' g hp.planar₁ ⟶ h.update.siteArrow k q q' g₁ hBt}
    (hC₂ : IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_passTower hst' hp.planar₁ q q' g)
      (h.update.towerAfter_siteTower q q' g₁ hBt) C₂) :
    EqUpToUnit k ((B ≫ φ g₀ β hp.planar ≫ C) ≫ R) (L ≫ φ g β₁ hp.planar₁ ≫ C₂) := by
  obtain ⟨U, hU, -⟩ := h.exists_middleClass (k := k) hst hp hg
  obtain ⟨U', hU', -⟩ := h.exists_middleClass (k := k) hst' hp hg
  obtain ⟨F, hF⟩ := h.exists_passLift hst q q' hp.planar hp.planar₁ U
  obtain ⟨F', hF'⟩ := h.exists_passLift hst' q q' hp.planar hp.planar₁ U'
  have e₁ := (h.eqUpToUnit_saddle_in hD' hD'' hDp hDt hp hne hg hg₁ hC hV hR hU' hF'
    hC₂).comp_left (B ≫ φ g₀ β hp.planar)
  have e₂ := ((hnat hp hg hU hU' hF hF').comp_right C₂).comp_left B
  have e₃ := (h.eqUpToUnit_start_birth hp hD hE hE₁ hg hB hU hF hL).comp_right
    (φ g β₁ hp.planar₁ ≫ C₂)
  simp only [Category.assoc] at e₁ e₂ e₃ ⊢
  exact e₁.trans (e₂.trans e₃)

end States

section Two

variable {r r' : ℕ} {u v : List Bool} {T : FramedTangle r u v} {T' : FramedTangle r' u v}
  {M : TangleMarking T} {M' : TangleMarking T'} {m : Fin r → ℕ} {m₁ : Fin r' → ℕ} {i : Fin r}
  {i' : Fin r'} {a a' P₀ P₀' : ℕ} (h : M.IsBandSite m i a P₀) (h' : M'.IsBandSite m₁ i' a' P₀')
  {q q' : ℕ → ℤ}

include h h'

/-- **A turnback splits at a band**: over from the end of one way to the start of the next and the
saddle there are the saddle that closes it and a start out of the band.  The second marking may
be another one, with the same towers at the site. -/
theorem eqUpToUnit_turn_split (hlev : (M.point i).1 = (M'.point i').1)
    (hn : M.siteStrands (Function.update m i (m i + 2)) i = M'.siteStrands m₁ i')
    (hT : ∀ g β, M.siteTower (Function.update m i (m i + 2)) i P₀ q q' g β =
      M'.siteTower m₁ i' P₀' q q' g β)
    {hst : IsPassState (M.path i).length (M.path i).length false}
    {hst' : IsPassState (M'.path i').length 0 true} {μ β β₁ W : List PlanarPiece}
    {hμ : IsPlanarWord h.siteWidth h.siteWidth' μ}
    (hp : IsApartPair k h'.siteWidth h'.siteWidth' β β₁ (-1))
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
    {θ : h.passArrow k hst q q' g hμ ⟶ h'.passArrow k hst' q q' g hp.planar}
    (hθ : IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_passTower hst hμ q q' g)
      (h'.towerAfter_passTower hst' hp.planar q q' g) θ)
    {U : h'.middleArrow k hst' g hp.planar ⟶ h'.middleArrow k hst' g₁ hp.planar₁}
    {F : h'.passArrow k hst' q q' g hp.planar ⟶ h'.passArrow k hst' q q' g₁ hp.planar₁}
    (hU : U ≠ 0) (hF : IsLift (2 * (M'.point i').1 + 1) U F)
    {S : h.passArrow k hst q q' g hμ ⟶ h'.siteArrow k q q' g₁ hW}
    (hS : IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_passTower hst hμ q q' g)
      (h'.towerAfter_siteTower q q' g₁ hW) S)
    {L : h'.siteArrow k q q' g₁ hW ⟶ h'.passArrow k hst' q q' g₁ hp.planar₁}
    (hL : IsStageMove (2 * (M'.point i').1) _ _ (h'.towerAfter_siteTower q q' g₁ hW)
      (h'.towerAfter_passTower hst' hp.planar₁ q q' g₁) L) :
    EqUpToUnit k (θ ≫ F) (S ≫ L) := by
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
  obtain ⟨-, eS, em, ew, c₀⟩ := cuts g μ
  obtain ⟨-, eβ, em', ew', c'⟩ := cuts' g β
  obtain ⟨-, eβ₁, em₁, ew₁, c₁⟩ := cuts' g₁ β₁
  obtain ⟨eW, -, -, -, -⟩ := cuts' g₁ W
  obtain ⟨px, py, pz, -, -⟩ := c₀ hμ
  obtain ⟨px', py', pz', hpre, hpost⟩ := c' hp.planar
  obtain ⟨-, py₁, -, -, -⟩ := c₁ hp.planar₁
  have key : ∀ {n₀ : ℕ} {E₀ : Diagram n₀ n₀} {x y z : List PlanarPiece}
      (hx : IsPlanarWord n₀ (M.midBelow m i (M.path i).length false).sum x)
      (hy : IsPlanarWord (M.midBelow m i (M.path i).length false).sum
        (M.midAbove m i (M.path i).length false).sum y)
      (hz : IsPlanarWord (M.midAbove m i (M.path i).length false).sum n₀ z),
      n₀ = M'.siteStrands m₁ i' → HEq E₀ D → HasSmoothing k n₀ (x ++ y ++ z) E₀ 0 →
      IsPlainWindow k (M'.siteStrands m₁ i') (M'.siteStrands m₁ i')
        [(hX, qX, x), (0, g, y), (hZ, qZ, z)] D (hX + 0 + hZ) (qX + g + qZ) := by
    rintro _ _ x y z hx hy hz rfl hD hs
    obtain rfl := eq_of_heq hD
    exact IsPlainWindow.triple hx hy hz hs rfl rfl
  have pn : IsPlanarWord (M'.siteStrands m₁ i') (M'.siteStrands m₁ i') ([] : List PlanarPiece) :=
    ⟨trivial, rfl, rfl⟩
  have w := key px py pz hn eD (ew ▸ hμD)
  have w' := IsPlainWindow.triple (k := k) (hx := hX) (qx := qX) (hy := 0) (g := g) (hz := hZ)
    (qz := qZ) px' py' pz' (D := D) (ew' ▸ hE) rfl rfl
  have w₁ := IsPlainWindow.triple (k := k) (hx := hX) (qx := qX) (hy := 0) (g := g₁) (hz := hZ)
    (qz := qZ) pn hW pn (D := D₁) (by simpa using hW₁) rfl rfl
  have w₁' := IsPlainWindow.triple (k := k) (hx := hX) (qx := qX) (hy := 0) (g := g₁) (hz := hZ)
    (qz := qZ) px' py₁ pz' (D := D₁) (ew₁ ▸ hE₁) rfl rfl
  obtain ⟨f, hf, hfθ⟩ := hθ.exists_window_lift eS eβ hl rfl rfl w.after w'.after hpre
  obtain ⟨f', hf', hfF⟩ := h'.exists_cutLift hst' hp hg px' py' py₁ pz' (ew' ▸ hE) (ew₁ ▸ hE₁)
    em' em₁ eβ eβ₁ hl' hpre hpost hU hF
  obtain ⟨s, hs, hsS⟩ := hS.exists_window_lift eS eW hl rfl rfl w.after w₁.after hpre
  obtain ⟨l, hl₀, hlL⟩ := hL.exists_window_lift eW eβ₁ hl' rfl rfl w₁.after w₁'.after hpre
  rw [← hlev] at hfF hlL
  exact (hfθ.comp hfF).eqUpToUnit (hsS.comp hlL)
    (w.eqUpToUnit_square w' w₁ w₁' (by omega) hf hf' hs hl₀)

end Two

end TangleMarking.IsBandSite

end FoamCat

end
