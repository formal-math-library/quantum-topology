/-
A turnback born at the mark, slid round its component and joined to a band.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteWindows
import Canon.Lemmas.FoamCategories.Kirby.Windows.MoveFamily
import Canon.Lemmas.FoamCategories.Kirby.Windows.SoloMovie
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.WindowSaddles
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandPairs

/-!
# Fingers of a band

A turnback born at the mark beside a band, slid round its component and joined to the band by a
saddle, is the same as an isomorphism at the start, the slide of the longer band, and one saddle.
So the saddle out of the band, the turnback taken round and closed, born again, taken round and
joined, is a saddle followed by the saddle back: the dots at two points of the band.

## Main results

* `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_death_birth`: the start of the way.
* `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_saddle_out`,
  `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_saddle_in`: the end of the way.
* `FoamCat.TangleMarking.IsBandSite.exists_fingerDots`: the round trip.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram)

variable {k : Type} [Field k] {N b n c pos : ℕ}

/-- A local move between towers with known windows of three stages is the lift of a map of these
windows that is not zero. -/
theorem IsStageMove.exists_window_lift {S S' pre post : List TowerStage} {B B' : List TowerStage}
    {hS : towerAfter N S = b} {hS' : towerAfter N S' = b}
    {f : towerArrow k N S hS ⟶ towerArrow k N S' hS'} (hM : IsStageMove pos S S' hS hS' f)
    (eS : S = pre ++ (B ++ post)) (eS' : S' = pre ++ (B' ++ post)) (hl : pre.length = pos)
    (hB₃ : B.length = 3) (hB₃' : B'.length = 3) (hB : towerAfter n B = c)
    (hB' : towerAfter n B' = c) (hpre : towerAfter N pre = n) :
    ∃ g : towerArrow k n B hB ⟶ towerArrow k n B' hB', g ≠ 0 ∧ IsLift pos g f := by
  obtain ⟨x, y, z, x', y', z', n₁, c₁, hC, hC', g, hg, hlift⟩ := hM.exists_isLift
  obtain ⟨pre₁, post₁, hpre₁, -, eT, eT', hl₁, -⟩ := id hlift
  obtain ⟨rfl, e₁⟩ := List.append_inj (eS.symm.trans eT) (hl.trans hl₁.symm)
  obtain ⟨rfl, -⟩ := List.append_inj e₁ (hB₃.trans rfl)
  obtain ⟨-, e₂⟩ := List.append_inj (eS'.symm.trans eT') rfl
  obtain ⟨rfl, -⟩ := List.append_inj e₂ (hB₃'.trans rfl)
  obtain rfl : n = n₁ := hpre.symm.trans hpre₁
  obtain rfl : c = c₁ := hB.symm.trans hC
  exact ⟨g, hg, hlift⟩

/-- A lift of a map of a middle stage is one of the window of three stages around it. -/
theorem IsLift.to_window {m p : ℕ} {hx qx h g g₁ hz qz : ℤ} {x y y₁ z : List PlanarPiece}
    (px : IsPlanarWord n m x) (py : IsPlanarWord m p y) (py₁ : IsPlanarWord m p y₁)
    (pz : IsPlanarWord p c z) {S S' pre post : List TowerStage}
    {hS : towerAfter N S = b} {hS' : towerAfter N S' = b}
    (eS : S = pre ++ ([(hx, qx, x), (h, g, y), (hz, qz, z)] ++ post))
    (hpre : towerAfter N pre = n) (hl : pre.length = pos)
    {U : towerArrow k m [(h, g, y)] py.after ⟶ towerArrow k m [(h, g₁, y₁)] py₁.after}
    {F : towerArrow k N S hS ⟶ towerArrow k N S' hS'} (hF : IsLift (pos + 1) U F) :
    IsLift pos (extendBelow [(hx, qx, x)] px.after
      (towerAfter_window (B := [(h, g, y)]) py.after (post := [(hz, qz, z)]) pz.after)
      (towerAfter_window (B := [(h, g₁, y₁)]) py₁.after (post := [(hz, qz, z)]) pz.after)
      (towerAfter_planarWindow px py pz) (towerAfter_planarWindow px py₁ pz)
      (extendAbove (B := [(h, g, y)]) (B' := [(h, g₁, y₁)]) [(hz, qz, z)] py.after py₁.after
        pz.after _ _ U)) F := by
  have h₁ := hF.to_extendAbove (U := [(hz, qz, z)]) (pre := pre ++ [(hx, qx, x)]) (post := post)
    pz.after (by simp [eS]) (by simp [hl])
  exact h₁.to_extendBelow (d := 1) (P := [(hx, qx, x)]) (pre := pre) (post := post) px.after
    (by simp [eS]) hl rfl hpre

/-- A map of a stage between straight ones is not zero on the window. -/
theorem extend_straight_ne_zero {hx qx h g g₁ hz qz : ℤ} {y y₁ : List PlanarPiece}
    (pn : IsPlanarWord n n ([] : List PlanarPiece)) (py : IsPlanarWord n c y)
    (py₁ : IsPlanarWord n c y₁) (pc : IsPlanarWord c c ([] : List PlanarPiece))
    {U : towerArrow k n [(h, g, y)] py.after ⟶ towerArrow k n [(h, g₁, y₁)] py₁.after}
    (hU : U ≠ 0) :
    extendBelow [(hx, qx, [])] pn.after
        (towerAfter_window (B := [(h, g, y)]) py.after (post := [(hz, qz, [])]) pc.after)
        (towerAfter_window (B := [(h, g₁, y₁)]) py₁.after (post := [(hz, qz, [])]) pc.after)
        (towerAfter_planarWindow pn py pc) (towerAfter_planarWindow pn py₁ pc)
        (extendAbove (B := [(h, g, y)]) (B' := [(h, g₁, y₁)]) [(hz, qz, [])] py.after py₁.after
          pc.after _ _ U) ≠ 0 := by
  intro H0
  refine hU ((extendAbove_straight_bijective (k := k) hz qz pc.after (B := [(h, g, y)])
    (B' := [(h, g₁, y₁)]) py.after py₁.after
    (towerAfter_window (B := [(h, g, y)]) py.after (post := [(hz, qz, [])]) pc.after)
    (towerAfter_window (B := [(h, g₁, y₁)]) py₁.after (post := [(hz, qz, [])]) pc.after)).1 ?_)
  refine (extendBelow_straight_bijective (k := k) hx qx pn.after
    (towerAfter_window (B := [(h, g, y)]) py.after (post := [(hz, qz, [])]) pc.after)
    (towerAfter_window (B := [(h, g₁, y₁)]) py₁.after (post := [(hz, qz, [])]) pc.after)
    (towerAfter_planarWindow pn py pc) (towerAfter_planarWindow pn py₁ pc)).1 ?_
  exact H0.trans (by simp [extendBelow, extendAbove])

namespace TangleMarking.IsBandSite

open PlanarPiece (move)

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T} {m : Fin r → ℕ}
  {i : Fin r} {a P₀ x : ℕ} {e : Bool} (h : M.IsBandSite m i a P₀)

include h

/-- The middle stage of a word of the shape caps then cups closes no circle. -/
theorem exists_passMiddle_smoothing (hst : IsPassState (M.path i).length x e)
    {β : List PlanarPiece} (hβ : IsPlanarWord h.siteWidth h.siteWidth' β)
    (hc : IsCapsCups h.siteWidth β) :
    ∃ A : Diagram (M.midBelow m i x e).sum (M.midAbove m i x e).sum,
      HasSmoothing k _ ((M.passRows m i a P₀ x e).middle β) A 0 := by
  obtain ⟨el, -⟩ := h.midBelow_eq_midAbove (x := x) (e := e)
  have s₁ := congrArg List.sum (eq_take_pair_drop (h.getElem?_midBelow hst (Or.inl rfl))
    (h.getElem?_midBelow hst (Or.inr rfl)))
  simp only [List.sum_append, List.sum_cons] at s₁
  have em : (M.passRows m i a P₀ x e).middle β =
      β.map (move ((M.midBelow m i x e).take P₀).sum) := by
    rw [PassRows.middle, ← h.tops_passLower hst]
    simp [passRows, sideTops, List.map_take]
  have py := h.planar_passMiddle hst hβ
  have hs : (M.midBelow m i x e).sum = ((M.midBelow m i x e).take P₀).sum +
      (h.siteWidth + ((M.midBelow m i x e).drop (P₀ + 2)).sum) := by
    rw [s₁, IsBandSite.siteWidth]
    omega
  have key : ∀ {N N' : ℕ} {w : List PlanarPiece}, IsPlanarWord N N' w → IsCapsCups N w →
      ∃ A : Diagram N N', HasSmoothing k N w A 0 := by
    intro N N' w pw cw
    obtain ⟨b', A, hA⟩ := cw.exists_hasSmoothing k
    obtain rfl : b' = N' := hA.wordAfter_eq.symm.trans pw.after
    exact ⟨A, hA⟩
  refine key py ?_
  rw [hs, em]
  exact hc.amongStraight _ _

variable {q q' : ℕ → ℤ}

/-- **A saddle at the start of the way, a death, the birth and the saddle back** are a unit, if
the longer word straightens to the word of the cable. -/
theorem eqUpToUnit_death_birth {hst : IsPassState (M.path i).length 0 true}
    {β β' β'' : List PlanarPiece} (hp : IsApartPair k h.siteWidth h.siteWidth' β' β'' (-1))
    {hβ : M.IsSiteWord m i P₀ β} {E E₁ : Diagram (M.siteStrands m i) (M.siteStrands m i)}
    (hE : HasSmoothing k _ (β.map (move (M.siteOffset m i P₀))) E 0)
    (hE' : HasSmoothing k _ ((M.startWord m i a P₀ β').map (move (M.siteOffset m i P₀))) E₁ 1)
    (hE'' : HasSmoothing k _ ((M.startWord m i a P₀ β'').map (move (M.siteOffset m i P₀))) E 0)
    {g g₀ g₂ : ℤ} (hg : g - g₂ = -1) (hg₀ : g₀ - g = -1)
    {V : h.middleArrow k hst g hp.swap.planar ⟶ h.middleArrow k hst g₂ hp.swap.planar₁}
    {R : h.passArrow k hst q q' g hp.swap.planar ⟶ h.passArrow k hst q q' g₂ hp.swap.planar₁}
    (hV : V ≠ 0) (hR : IsLift (2 * (M.point i).1 + 1) V R)
    {D : h.passArrow k hst q q' g₂ hp.planar ⟶ h.siteArrow k q q' g hβ}
    (hD : IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_passTower hst hp.planar q q' g₂)
      (h.towerAfter_siteTower q q' g hβ) D)
    {B : h.siteArrow k q q' g hβ ⟶ h.passArrow k hst q q' g₀ hp.planar}
    (hB : IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_siteTower q q' g hβ)
      (h.towerAfter_passTower hst hp.planar q q' g₀) B)
    {U : h.middleArrow k hst g₀ hp.planar ⟶ h.middleArrow k hst g hp.planar₁}
    {F : h.passArrow k hst q q' g₀ hp.planar ⟶ h.passArrow k hst q q' g hp.planar₁}
    (hU : U ≠ 0) (hF : IsLift (2 * (M.point i).1 + 1) U F) :
    EqUpToUnit k (R ≫ D ≫ B ≫ F) (𝟙 _) := by
  obtain ⟨pre, post, hX, qX, hZ, qZ, wX, wZ, hl, hside, cuts⟩ :=
    h.exists_passCuts hst m (M.reachedMultiplicity_start m i) (M.startWord m i a P₀) q q'
      (fun X Z => X = [] ∨ Z = []) (h.startWin q q')
  obtain ⟨eS, -, -, -, -⟩ := cuts g β
  obtain ⟨-, eS', em', ew', c'⟩ := cuts g₀ β'
  obtain ⟨-, eS₂, -, -, -⟩ := cuts g₂ β'
  obtain ⟨-, eS'', em'', ew'', c''⟩ := cuts g β''
  obtain ⟨px, py', pz, hpre, -⟩ := c' hp.planar
  obtain ⟨-, py'', -, -, -⟩ := c'' hp.planar₁
  have pn : IsPlanarWord (M.siteStrands m i) (M.siteStrands m i) ([] : List PlanarPiece) :=
    ⟨trivial, rfl, rfl⟩
  have w₀ := IsPlainWindow.triple (k := k) (hx := hX) (qx := qX) (hy := 0) (g := g) (hz := hZ)
    (qz := qZ) pn hβ pn (D := E) (by simpa using hE) rfl rfl
  have w₂ := IsPlainWindow.triple (k := k) (hx := hX) (qx := qX) (hy := 0) (g := g) (hz := hZ)
    (qz := qZ) px py'' pz (D := E) (ew'' ▸ hE'') rfl rfl
  obtain ⟨α, hα, hαL⟩ := hB.exists_window_lift eS eS' hl rfl rfl w₀.after
    (towerAfter_planarWindow px py' pz) hpre
  obtain ⟨U', hU', hU'0⟩ := hF.exists_congr_window
    (D := [((0 : ℤ), g₀, β'.map (move (M.siteOffset m i P₀)))])
    (D' := [((0 : ℤ), g, β''.map (move (M.siteOffset m i P₀)))])
    (hD := py'.after) (hD' := py''.after) rfl rfl (by rw [em']) (by rw [em''])
  obtain ⟨A, hA⟩ := h.exists_passMiddle_smoothing (k := k) hst hp.planar hp.capsCups
  obtain ⟨A₁, hA₁⟩ := h.exists_passMiddle_smoothing (k := k) hst hp.planar₁ hp.capsCups₁
  obtain ⟨α', hα', hαL'⟩ := hD.exists_window_lift eS₂ eS hl rfl rfl
    (towerAfter_planarWindow px py' pz) w₀.after hpre
  obtain ⟨V', hV', hV'0⟩ := hR.exists_congr_window
    (D := [((0 : ℤ), g, β''.map (move (M.siteOffset m i P₀)))])
    (D' := [((0 : ℤ), g₂, β'.map (move (M.siteOffset m i P₀)))])
    (hD := py''.after) (hD' := py'.after) rfl rfl (by rw [em'']) (by rw [em'])
  rw [em'] at hA
  rw [em''] at hA₁
  have hne := comp_middleSaddle_ne_zero px py' py'' pz w₀ hside hA hA₁ (ew' ▸ hE') (ew'' ▸ hE'')
    zero_le_one
    (h := 0) (g := g₀) (g₁ := g) (hx := hX) (qx := qX) (hz := hZ) (qz := qZ) rfl (by omega) hg₀ hα
    (hU'0 hU)
  have hne' := middleSaddle_comp_ne_zero px py' py'' pz w₀ hside hA hA₁ (ew' ▸ hE') (ew'' ▸ hE'')
    zero_le_one
    (h := 0) (g := g₂) (g₁ := g) (hx := hX) (qx := qX) (hz := hZ) (qz := qZ) rfl (by omega) hg hα'
    (hV'0 hV)
  have := w₀.isIso_of_ne_zero w₂ hne
  have hL := ((hV'.to_window px py'' py' pz eS'' hpre hl).comp hαL').comp
    (hαL.comp (hU'.to_window px py' py'' pz eS' hpre hl))
  rw [Category.assoc, Category.assoc] at hL
  refine hL.eqUpToUnit (hl ▸ IsLift.id_lift eS'' hpre (c'' hp.planar₁).2.2.2.2)
    (w₂.eqUpToUnit_id fun e => hne' ?_)
  rw [← Category.assoc] at e
  exact (Preadditive.IsIso.comp_right_eq_zero _ _).1 e

/-- **The saddle out of the band at the end of the way**: into a turnback round the band and
joined, or out of the band and into the turnback. -/
theorem eqUpToUnit_saddle_in {hst' : IsPassState (M.path i).length (M.path i).length false}
    {β' β'' Bp Bt : List PlanarPiece}
    {hBp : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ Bp}
    {hBt : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ Bt}
    {D' D'' Dp Dt : Diagram (M.siteStrands (Function.update m i (m i + 2)) i)
      (M.siteStrands (Function.update m i (m i + 2)) i)}
    (hD' : HasSmoothing k _ ((M.endWord m i a P₀ β').map
      (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) D' 0)
    (hD'' : HasSmoothing k _ ((M.endWord m i a P₀ β'').map
      (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) D'' 0)
    (hDp : HasSmoothing k _
      (Bp.map (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) Dp 0)
    (hDt : HasSmoothing k _
      (Bt.map (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) Dt 0)
    (hp : IsApartPair k h.siteWidth h.siteWidth' β' β'' (-1)) (hne : D' ≠ Dt)
    {g₀ g₁ g₂ : ℤ} (hg : g₀ - g₁ = -1) (hg₁ : g₁ - g₂ = -1)
    {C : h.passArrow k hst' q q' g₀ hp.planar ⟶ h.update.siteArrow k q q' g₁ hBp}
    (hC : IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_passTower hst' hp.planar q q' g₀)
      (h.update.towerAfter_siteTower q q' g₁ hBp) C)
    {V : siteStage k g₁ hBp ⟶ siteStage k g₂ hBt}
    {R : h.update.siteArrow k q q' g₁ hBp ⟶ h.update.siteArrow k q q' g₂ hBt}
    (hV : V ≠ 0) (hR : IsLift (2 * (M.point i).1 + 1) V R)
    {U : h.middleArrow k hst' g₀ hp.planar ⟶ h.middleArrow k hst' g₁ hp.planar₁}
    {F : h.passArrow k hst' q q' g₀ hp.planar ⟶ h.passArrow k hst' q q' g₁ hp.planar₁}
    (hU : U ≠ 0) (hF : IsLift (2 * (M.point i).1 + 1) U F)
    {C₂ : h.passArrow k hst' q q' g₁ hp.planar₁ ⟶ h.update.siteArrow k q q' g₂ hBt}
    (hC₂ : IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_passTower hst' hp.planar₁ q q' g₁)
      (h.update.towerAfter_siteTower q q' g₂ hBt) C₂) :
    EqUpToUnit k (C ≫ R) (F ≫ C₂) := by
  obtain ⟨pre, post, hX, qX, hZ, qZ, wX, wZ, hl, -, cuts⟩ :=
    h.exists_passCuts hst' _ (M.reachedMultiplicity_end m i) (M.endWord m i a P₀) q q'
      (fun X Z => X = [] ∨ Z = []) (h.endWin q q')
  obtain ⟨-, e', em', ew', c'⟩ := cuts g₀ β'
  obtain ⟨-, e'', em'', ew'', c''⟩ := cuts g₁ β''
  obtain ⟨ep, -, -, -, -⟩ := cuts g₁ Bp
  obtain ⟨et, -, -, -, -⟩ := cuts g₂ Bt
  have pn : IsPlanarWord (M.siteStrands (Function.update m i (m i + 2)) i)
      (M.siteStrands (Function.update m i (m i + 2)) i) ([] : List PlanarPiece) :=
    ⟨trivial, rfl, rfl⟩
  obtain ⟨px, py', pz, hpre, hpost⟩ := c' hp.planar
  obtain ⟨-, py'', -, -, -⟩ := c'' hp.planar₁
  have w' := IsPlainWindow.triple (k := k) (hx := hX) (qx := qX) (hy := 0) (g := g₀) (hz := hZ)
    (qz := qZ) px py' pz (D := D') (ew' ▸ hD') rfl rfl
  have w'' := IsPlainWindow.triple (k := k) (hx := hX) (qx := qX) (hy := 0) (g := g₁) (hz := hZ)
    (qz := qZ) px py'' pz (D := D'') (ew'' ▸ hD'') rfl rfl
  have wp := IsPlainWindow.triple (k := k) (hx := hX) (qx := qX) (hy := 0) (g := g₁) (hz := hZ)
    (qz := qZ) pn hBp pn (D := Dp) (by simpa using hDp) rfl rfl
  have wt := IsPlainWindow.triple (k := k) (hx := hX) (qx := qX) (hy := 0) (g := g₂) (hz := hZ)
    (qz := qZ) pn hBt pn (D := Dt) (by simpa using hDt) rfl rfl
  obtain ⟨c₁, hc₁, hcL⟩ := hC.exists_window_lift e' ep hl rfl rfl w'.after wp.after hpre
  obtain ⟨c₂, hc₂, hc₂L⟩ := hC₂.exists_window_lift e'' et hl rfl rfl w''.after wt.after hpre
  obtain ⟨U', hU', hU'0⟩ := hF.exists_congr_window
    (D := [((0 : ℤ), g₀, β'.map (move (M.siteOffset (Function.update m i (m i + 2)) i P₀)))])
    (D' := [((0 : ℤ), g₁, β''.map (move (M.siteOffset (Function.update m i (m i + 2)) i P₀)))])
    (hD := py'.after) (hD' := py''.after) rfl rfl (by rw [em']) (by rw [em''])
  obtain ⟨-, f, hf, hfU⟩ := exists_middleWindow (hx := hX) (qx := qX) (hz := hZ) (qz := qZ)
    (h := 0) (g := g₀) (g₁ := g₁) px py' py'' pz (ew' ▸ hD') (ew'' ▸ hD'')
    (fun A A₁ hA hA₁ => h.apart_passMiddle hst' hp A A₁ (by rwa [em']) (by rwa [em'']))
    le_rfl hg (hU'0 hU)
  obtain ⟨F₁, hF₁⟩ := exists_isLift f (hS := h.towerAfter_passTower hst' hp.planar q q' g₀)
    (hS' := h.towerAfter_passTower hst' hp.planar₁ q q' g₁) e' e'' hpre hpost
  rw [hl] at hF₁
  obtain rfl : F₁ = F := (hfU hF₁).eq hU'
  exact (hcL.comp (hR.to_window pn hBp hBt pn ep hpre hl)).eqUpToUnit (hF₁.comp hc₂L)
    (w'.eqUpToUnit_saddles wp w'' wt (by omega) (by omega) (by omega) hne hc₁
      (extend_straight_ne_zero pn hBp hBt pn hV) hf hc₂)

/-- **The saddle out of the band, then into the turnback**, agrees up to a unit with a saddle
into the longer word and the saddle of the middle stage. -/
theorem eqUpToUnit_saddle_out {hst' : IsPassState (M.path i).length (M.path i).length false}
    {β' β'' Bp Bt : List PlanarPiece}
    {hBp : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ Bp}
    {hBt : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ Bt}
    {D' D'' Dp Dt : Diagram (M.siteStrands (Function.update m i (m i + 2)) i)
      (M.siteStrands (Function.update m i (m i + 2)) i)}
    (hD' : HasSmoothing k _ ((M.endWord m i a P₀ β').map
      (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) D' 0)
    (hD'' : HasSmoothing k _ ((M.endWord m i a P₀ β'').map
      (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) D'' 0)
    (hDp : HasSmoothing k _
      (Bp.map (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) Dp 0)
    (hDt : HasSmoothing k _
      (Bt.map (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) Dt 0)
    (hp : IsApartPair k h.siteWidth h.siteWidth' β'' β' (-1)) (hne : Dt ≠ D')
    {g g₁ g₀ : ℤ} (hg : g - g₁ = -1) (hg₁ : g₁ - g₀ = -1)
    {V : siteStage k g hBt ⟶ siteStage k g₁ hBp}
    {R : h.update.siteArrow k q q' g hBt ⟶ h.update.siteArrow k q q' g₁ hBp}
    (hV : V ≠ 0) (hR : IsLift (2 * (M.point i).1 + 1) V R)
    {C : h.update.siteArrow k q q' g₁ hBp ⟶ h.passArrow k hst' q q' g₀ hp.planar₁}
    (hC : IsStageMove (2 * (M.point i).1) _ _ (h.update.towerAfter_siteTower q q' g₁ hBp)
      (h.towerAfter_passTower hst' hp.planar₁ q q' g₀) C)
    {C₁ : h.update.siteArrow k q q' g hBt ⟶ h.passArrow k hst' q q' g₁ hp.planar}
    (hC₁ : IsStageMove (2 * (M.point i).1) _ _ (h.update.towerAfter_siteTower q q' g hBt)
      (h.towerAfter_passTower hst' hp.planar q q' g₁) C₁)
    {U : h.middleArrow k hst' g₁ hp.planar ⟶ h.middleArrow k hst' g₀ hp.planar₁}
    {F : h.passArrow k hst' q q' g₁ hp.planar ⟶ h.passArrow k hst' q q' g₀ hp.planar₁}
    (hU : U ≠ 0) (hF : IsLift (2 * (M.point i).1 + 1) U F) :
    EqUpToUnit k (R ≫ C) (C₁ ≫ F) := by
  obtain ⟨pre, post, hX, qX, hZ, qZ, wX, wZ, hl, -, cuts⟩ :=
    h.exists_passCuts hst' _ (M.reachedMultiplicity_end m i) (M.endWord m i a P₀) q q'
      (fun X Z => X = [] ∨ Z = []) (h.endWin q q')
  obtain ⟨-, e', em', ew', c'⟩ := cuts g₀ β'
  obtain ⟨-, e'', em'', ew'', c''⟩ := cuts g₁ β''
  obtain ⟨ep, -, -, -, -⟩ := cuts g₁ Bp
  obtain ⟨et, -, -, -, -⟩ := cuts g Bt
  have pn : IsPlanarWord (M.siteStrands (Function.update m i (m i + 2)) i)
      (M.siteStrands (Function.update m i (m i + 2)) i) ([] : List PlanarPiece) :=
    ⟨trivial, rfl, rfl⟩
  obtain ⟨px, py', pz, hpre, hpost⟩ := c' hp.planar₁
  obtain ⟨-, py'', -, -, -⟩ := c'' hp.planar
  have w' := IsPlainWindow.triple (k := k) (hx := hX) (qx := qX) (hy := 0) (g := g₀) (hz := hZ)
    (qz := qZ) px py' pz (D := D') (ew' ▸ hD') rfl rfl
  have w'' := IsPlainWindow.triple (k := k) (hx := hX) (qx := qX) (hy := 0) (g := g₁) (hz := hZ)
    (qz := qZ) px py'' pz (D := D'') (ew'' ▸ hD'') rfl rfl
  have wp := IsPlainWindow.triple (k := k) (hx := hX) (qx := qX) (hy := 0) (g := g₁) (hz := hZ)
    (qz := qZ) pn hBp pn (D := Dp) (by simpa using hDp) rfl rfl
  have wt := IsPlainWindow.triple (k := k) (hx := hX) (qx := qX) (hy := 0) (g := g) (hz := hZ)
    (qz := qZ) pn hBt pn (D := Dt) (by simpa using hDt) rfl rfl
  obtain ⟨c₁, hc₁, hcL⟩ := hC.exists_window_lift ep e' hl rfl rfl wp.after w'.after hpre
  obtain ⟨c₂, hc₂, hc₂L⟩ := hC₁.exists_window_lift et e'' hl rfl rfl wt.after w''.after hpre
  obtain ⟨U', hU', hU'0⟩ := hF.exists_congr_window
    (D := [((0 : ℤ), g₁, β''.map (move (M.siteOffset (Function.update m i (m i + 2)) i P₀)))])
    (D' := [((0 : ℤ), g₀, β'.map (move (M.siteOffset (Function.update m i (m i + 2)) i P₀)))])
    (hD := py''.after) (hD' := py'.after) rfl rfl (by rw [em'']) (by rw [em'])
  obtain ⟨-, f, hf, hfU⟩ := exists_middleWindow (hx := hX) (qx := qX) (hz := hZ) (qz := qZ)
    (h := 0) (g := g₁) (g₁ := g₀) px py'' py' pz (ew'' ▸ hD'') (ew' ▸ hD')
    (fun A A₁ hA hA₁ => h.apart_passMiddle hst' hp A A₁ (by rwa [em'']) (by rwa [em']))
    le_rfl hg₁ (hU'0 hU)
  obtain ⟨F₁, hF₁⟩ := exists_isLift f (hS := h.towerAfter_passTower hst' hp.planar q q' g₁)
    (hS' := h.towerAfter_passTower hst' hp.planar₁ q q' g₀) e'' e' hpre hpost
  rw [hl] at hF₁
  obtain rfl : F₁ = F := (hfU hF₁).eq hU'
  exact ((hR.to_window pn hBt hBp pn et hpre hl).comp hcL).eqUpToUnit (hc₂L.comp hF₁)
    (wt.eqUpToUnit_saddles wp w'' w' (by omega) (by omega) (by omega) hne
      (extend_straight_ne_zero pn hBt hBp pn hV) hc₁ hc₂ hf)

variable {hst : IsPassState (M.path i).length 0 true}
  {hst' : IsPassState (M.path i).length (M.path i).length false}

/-- **Out of the band, round and closed, born, round and back into the band**: the dots at the
ends `z` of an arc of the band and at the point joined to it in the longer word. -/
theorem exists_fingerDots {φ : h.PassFamily k hst hst' q q'} (hφ : ∀ g β hβ, IsIso (φ g β hβ))
    (hnat : h.IsNaturalPass φ) {β β' β'' Bp Bt : List PlanarPiece}
    (hp : IsApartPair k h.siteWidth h.siteWidth' β' β'' (-1)) {hβ : M.IsSiteWord m i P₀ β}
    {hBp : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ Bp}
    {hBt : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ Bt}
    {E E₁ : Diagram (M.siteStrands m i) (M.siteStrands m i)}
    (hE : HasSmoothing k _ (β.map (move (M.siteOffset m i P₀))) E 0)
    (hE' : HasSmoothing k _ ((M.startWord m i a P₀ β').map (move (M.siteOffset m i P₀))) E₁ 1)
    (hE'' : HasSmoothing k _ ((M.startWord m i a P₀ β'').map (move (M.siteOffset m i P₀))) E 0)
    {D' D'' Dp Dt : Diagram (M.siteStrands (Function.update m i (m i + 2)) i)
      (M.siteStrands (Function.update m i (m i + 2)) i)}
    (hD' : HasSmoothing k _ ((M.endWord m i a P₀ β').map
      (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) D' 0)
    (hD'' : HasSmoothing k _ ((M.endWord m i a P₀ β'').map
      (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) D'' 0)
    (hDp : HasSmoothing k _
      (Bp.map (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) Dp 0)
    (hDt : HasSmoothing k _
      (Bt.map (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) Dt 0)
    (hne : D' ≠ Dt) (hap : IsApart (-1) Dt 0 D'' 0)
    {z : Fin (M.siteStrands (Function.update m i (m i + 2)) i) ⊕
      Fin (M.siteStrands (Function.update m i (m i + 2)) i)} (hz : D''.1 z ≠ Dt.1 z)
    {g g₁ g₂ : ℤ} (hg : g - g₁ = -1) (hg₁ : g₁ - g₂ = -1)
    {V : siteStage k g hBt ⟶ siteStage k g₁ hBp}
    {R : h.update.siteArrow k q q' g hBt ⟶ h.update.siteArrow k q q' g₁ hBp}
    (hV : V ≠ 0) (hR : IsLift (2 * (M.point i).1 + 1) V R)
    {C : h.update.siteArrow k q q' g₁ hBp ⟶ h.passArrow k hst' q q' g₂ hp.planar}
    (hC : IsStageMove (2 * (M.point i).1) _ _ (h.update.towerAfter_siteTower q q' g₁ hBp)
      (h.towerAfter_passTower hst' hp.planar q q' g₂) C)
    {P : h.passArrow k hst' q q' g₂ hp.planar ⟶ h.passArrow k hst q q' g₂ hp.planar}
    (hP : φ g₂ β' hp.planar ≫ P = 𝟙 _)
    {D : h.passArrow k hst q q' g₂ hp.planar ⟶ h.siteArrow k q q' g₁ hβ}
    (hD : IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_passTower hst hp.planar q q' g₂)
      (h.towerAfter_siteTower q q' g₁ hβ) D)
    {B : h.siteArrow k q q' g₁ hβ ⟶ h.passArrow k hst q q' g hp.planar}
    (hB : IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_siteTower q q' g₁ hβ)
      (h.towerAfter_passTower hst hp.planar q q' g) B)
    {C' : h.passArrow k hst' q q' g hp.planar ⟶ h.update.siteArrow k q q' g₁ hBp}
    (hC' : IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_passTower hst' hp.planar q q' g)
      (h.update.towerAfter_siteTower q q' g₁ hBp) C')
    {V' : siteStage k g₁ hBp ⟶ siteStage k g₂ hBt}
    {R' : h.update.siteArrow k q q' g₁ hBp ⟶ h.update.siteArrow k q q' g₂ hBt}
    (hV' : V' ≠ 0) (hR' : IsLift (2 * (M.point i).1 + 1) V' R') :
    ∃ (c : kˣ) (A A' : h.update.siteArrow k q q' g hBt ⟶ h.update.siteArrow k q q' (g + 2) hBt),
      IsLift (2 * (M.point i).1 + 1) (stageDot (k := k) 0 g
        (Bt.map (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) hBt.after
        (boundaryEquiv _ _ z)) A ∧
      IsLift (2 * (M.point i).1 + 1) (stageDot (k := k) 0 g
        (Bt.map (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) hBt.after
        (boundaryEquiv _ _ (D''.1 z))) A' ∧
      R ≫ C ≫ P ≫ D ≫ B ≫ φ g β' hp.planar ≫ C' ≫ R' =
        (c : k) • ((A + A') ≫ eqToHom (by rw [show g + 2 = g₂ by omega])) := by
  obtain ⟨pre, post, hX, qX, hZ, qZ, wX, wZ, hl, -, cuts⟩ :=
    h.exists_passCuts hst' _ (M.reachedMultiplicity_end m i) (M.endWord m i a P₀) q q'
      (fun X Z => X = [] ∨ Z = []) (h.endWin q q')
  obtain ⟨et, -, -, -, -⟩ := cuts g Bt
  obtain ⟨et₂, -, -, -, -⟩ := cuts g₂ Bt
  obtain ⟨-, e'', -, ew'', c''⟩ := cuts g₁ β''
  obtain ⟨px, py'', pz, hpre, hpost⟩ := c'' hp.planar₁
  have pn : IsPlanarWord (M.siteStrands (Function.update m i (m i + 2)) i)
      (M.siteStrands (Function.update m i (m i + 2)) i) ([] : List PlanarPiece) :=
    ⟨trivial, rfl, rfl⟩
  have hW : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ (M.endWord m i a P₀ β'') :=
    show IsPlanarWord _ _ _ from ew'' ▸ (px.append py'').append pz
  -- the longer word, collapsed
  obtain ⟨pv, G, P₁, hG, hP₁, hL⟩ := exists_collapse (k := k) (h := 0) (g := g₁)
    (hx := hX) (qx := qX) (hz := hZ) (qz := qZ) (hx₀ := hX) (qx₀ := qX) (hz₀ := hZ) (qz₀ := qZ)
    (S := M.passTower m i a P₀ (M.path i).length false q q' g₁ β'')
    (hS := h.towerAfter_passTower hst' hp.planar₁ q q' g₁)
    (hS₀ := h.update.towerAfter_siteTower q q' g₁ hW) px py'' pz ew'' rfl rfl e''
    (cuts g₁ (M.endWord m i a P₀ β'')).1 hpre hpost
  rw [hl] at hL
  have ht := isTopPair_planarObj (hp := hBt) (hp' := hW) hDt hD'' hap hg
  have ht' := isTopPair_planarObj (hp := hW) (hp' := hBt) hD'' hDt hap.symm hg₁
  obtain ⟨F₁, hF₁⟩ := h.update.exists_siteLift (q := q) (q' := q')
    (hβ := hBt) (hβ₁ := hW) (topClass 0 ht)
  obtain ⟨F₂, hF₂⟩ := h.update.exists_siteLift (q := q) (q' := q')
    (hβ := hW) (hβ₁ := hBt) (topClass 0 ht')
  have w₁ := hF₁.to_window pn hBt hW pn et hpre hl
  have w₂ := hF₂.to_window pn hW hBt pn (cuts g₁ (M.endWord m i a P₀ β'')).1 hpre hl
  have hC₁ : IsStageMove (2 * (M.point i).1) _ _ (h.update.towerAfter_siteTower q q' g hBt)
      (h.towerAfter_passTower hst' hp.planar₁ q q' g₁) 
      (F₁ ≫ inv P₁ : h.update.siteArrow k q q' g hBt ⟶ h.passArrow k hst' q q' g₁ hp.planar₁) :=
    (w₁.comp hL.inv).isStageMove_of_length rfl rfl fun e =>
      extend_straight_ne_zero pn hBt hW pn (topClass_ne_zero 0 ht)
        ((Preadditive.IsIso.comp_right_eq_zero _ _).1 e)
  have hC₂ : IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_passTower hst' hp.planar₁ q q' g₁)
      (h.update.towerAfter_siteTower q q' g₂ hBt) (P₁ ≫ F₂) :=
    (hL.comp w₂).isStageMove_of_length rfl rfl fun e =>
      extend_straight_ne_zero pn hW hBt pn (topClass_ne_zero 0 ht')
        ((Preadditive.IsIso.comp_left_eq_zero _ _).1 e)
  -- the middle stage of the turnback
  obtain ⟨U, hU, -⟩ := h.exists_middleClass (k := k) hst hp hg
  obtain ⟨U', hU', -⟩ := h.exists_middleClass (k := k) hst' hp hg
  obtain ⟨W, hW₀, -⟩ := h.exists_middleClass (k := k) hst hp.swap hg₁
  obtain ⟨W', hW', -⟩ := h.exists_middleClass (k := k) hst' hp.swap hg₁
  obtain ⟨F, hF⟩ := h.exists_passLift hst q q' hp.planar hp.planar₁ U
  obtain ⟨F', hF'⟩ := h.exists_passLift hst' q q' hp.planar hp.planar₁ U'
  obtain ⟨S, hS⟩ := h.exists_passLift hst q q' hp.planar₁ hp.planar W
  obtain ⟨S', hS'⟩ := h.exists_passLift hst' q q' hp.planar₁ hp.planar W'
  have out := h.eqUpToUnit_saddle_out hD' hD'' hDp hDt hp.swap (Ne.symm hne) hg hg₁ hV hR hC
    hC₁ hW' hS'
  have into := h.eqUpToUnit_saddle_in hD' hD'' hDp hDt hp hne hg hg₁ hC' hV' hR' hU' hF' hC₂
  have mid := h.eqUpToUnit_death_birth hp hE hE' hE'' hg₁ hg hW₀ hS hD hB hU hF
  have n₁ : EqUpToUnit k (φ g β' hp.planar ≫ F') (F ≫ φ g₁ β'' hp.planar₁) :=
    hnat hp hg hU hU' hF hF'
  have := hφ g₁ β'' hp.planar₁
  have n₂ : EqUpToUnit k (S' ≫ P) (inv (φ g₁ β'' hp.planar₁) ≫ S) := by
    have e := ((hnat hp.swap hg₁ hW₀ hW' hS hS').comp_left
      (inv (φ g₁ β'' hp.planar₁))).comp_right P
    simpa [hP] using e
  have key : EqUpToUnit k (R ≫ C ≫ P ≫ D ≫ B ≫ φ g β' hp.planar ≫ C' ≫ R') (F₁ ≫ F₂) := by
    have e₁ := out.comp_right (P ≫ D ≫ B ≫ φ g β' hp.planar ≫ C' ≫ R')
    have e₂ := ((n₂.comp_right (D ≫ B ≫ φ g β' hp.planar)).comp into).comp_left (F₁ ≫ inv P₁)
    have e₃ := n₁.comp_right (P₁ ≫ F₂) |>.comp_left
      (F₁ ≫ inv P₁ ≫ inv (φ g₁ β'' hp.planar₁) ≫ S ≫ D ≫ B)
    have e₄ := (mid.comp_right (φ g₁ β'' hp.planar₁ ≫ P₁ ≫ F₂)).comp_left
      (F₁ ≫ inv P₁ ≫ inv (φ g₁ β'' hp.planar₁))
    simp only [Category.assoc, Category.id_comp] at e₁ e₂ e₃ e₄ ⊢
    simp only [IsIso.inv_hom_id_assoc] at e₄
    exact e₁.trans (e₂.trans (e₃.trans e₄))
  obtain ⟨c, A, A', hA, hA', e⟩ := h.update.siteLift_comp_back (g := g) (g₁ := g₁) (g₂ := g₂) hg
    (by omega) hDt hD'' hz (topClass_ne_zero 0 ht) (topClass_ne_zero 0 ht') hF₁ hF₂
  obtain ⟨s, es⟩ := key
  refine ⟨s * c, A, A', hA, hA', ?_⟩
  rw [es, Units.val_mul, mul_smul]
  refine congrArg _ ?_
  rw [← Linear.smul_comp, ← e]
  simp

end TangleMarking.IsBandSite

end FoamCat

end
