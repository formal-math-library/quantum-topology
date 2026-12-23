/-
A turnback that crosses a band into the slid component and back.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandSplit
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.RingSquares

/-!
# Bridges at a band

A turnback that starts out of a band, goes round the component and is closed into the band by a
saddle is a bridge map.  A ring of the sum whose first half is the way of the other component and
whose second half is the way of the component is, after one saddle out of the band, the ring of
the other component followed by a bridge map.  Bridge maps pass the saddles of the outer caps, and
the last is a ring followed by a saddle back.

## Main definitions

* `FoamCat.TangleMarking.IsBandSite.IsBridgeMap`: the bridge maps.

## Main results

* `FoamCat.TangleMarking.IsBandSite.exists_bridgeMap`: they exist.
* `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_bridge_top`: the ring of the sum and a saddle.
* `FoamCat.TangleMarking.IsBandSite.IsBridgeMap.eqUpToUnit_saddle`: saddles pass.
* `FoamCat.TangleMarking.IsBandSite.IsBridgeMap.eqUpToUnit_ringBirth`: the last bridge map.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat.TangleMarking.IsBandSite

open PlanarPiece (move)
open TemperleyLiebB (Diagram)

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T}
  {m : Fin r → ℕ} {i : Fin r} {a P₀ : ℕ} (h : M.IsBandSite m i a P₀) {k : Type} [Field k]
  {q q' : ℕ → ℤ}

include h

/-- **A bridge map**: a start out of the band into the middle word `β`, the way, and a saddle into
the band. -/
def IsBridgeMap {g g₁ : ℤ} {W β Wt : List PlanarPiece} (hW : M.IsSiteWord m i P₀ W)
    (hβ : IsPlanarWord h.siteWidth h.siteWidth' β)
    (hWt : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ Wt)
    (f : h.siteArrow k q q' g hW ⟶ h.update.siteArrow k q q' g₁ hWt) : Prop :=
  ∃ (L : h.siteArrow k q q' g hW ⟶ h.passArrow k h.passStart q q' g hβ)
    (C : h.passArrow k h.passEnd q q' g hβ ⟶ h.update.siteArrow k q q' g₁ hWt),
    IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_siteTower q q' g hW)
      (h.towerAfter_passTower h.passStart hβ q q' g) L ∧
    IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_passTower h.passEnd hβ q q' g)
      (h.update.towerAfter_siteTower q q' g₁ hWt) C ∧
    f = L ≫ h.wayFamily k q q' g β hβ ≫ C

variable {W W₁ β β₁ Bp Bt : List PlanarPiece} {hW : M.IsSiteWord m i P₀ W}
  {hW₁ : M.IsSiteWord m i P₀ W₁}
  {hBp : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ Bp}
  {hBt : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ Bt}
  {D D₁ : Diagram (M.siteStrands m i) (M.siteStrands m i)}
  {D' D'' Dp Dt : Diagram (M.siteStrands (Function.update m i (m i + 2)) i)
    (M.siteStrands (Function.update m i (m i + 2)) i)}

/-- **Bridge maps exist** where the bridge starts with the diagram of the word and ends a saddle
from the band. -/
theorem exists_bridgeMap (hβ : IsPlanarWord h.siteWidth h.siteWidth' β)
    (hD : HasSmoothing k _ (W.map (move (M.siteOffset m i P₀))) D 0)
    (hE : HasSmoothing k _ ((M.startWord m i a P₀ β).map (move (M.siteOffset m i P₀))) D 0)
    (hD' : HasSmoothing k _ ((M.endWord m i a P₀ β).map
      (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) D' 0)
    (hDt : HasSmoothing k _
      (Bt.map (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) Dt 0)
    (ha : IsApart (-1) D' 0 Dt 0) {g g₁ : ℤ} (hg : g - g₁ = -1) :
    ∃ f : h.siteArrow k q q' g hW ⟶ h.update.siteArrow k q q' g₁ hBt,
      h.IsBridgeMap hW hβ hBt f := by
  obtain ⟨pre, post, B, B', hl, hlB, hlB', hpre, hpost, w, w', p, p', eh, eq, eS, eS'⟩ :=
    h.exists_cutPair h.passStart m (M.reachedMultiplicity_start m i) (M.startWord m i a P₀) q q'
      (h.startWin q q') (g := g) (g₁ := g) hW hβ
  obtain ⟨pre₁, post₁, S, S', hl₁, hlS, hlS', hpre₁, hpost₁, v₁, v₁', p₁, p₁', eh₁, eq₁, eT,
    eT'⟩ :=
    h.exists_cutPair h.passEnd _ (M.reachedMultiplicity_end m i) (M.endWord m i a P₀) q q'
      (h.endWin q q') (g := g₁) (g₁ := g) hBt hβ
  obtain ⟨L, hL⟩ := exists_localMove_planar (hS := h.towerAfter_siteTower q q' g hW)
    (hS' := h.towerAfter_passTower h.passStart hβ q q' g) eS eS' hl hlB hlB' hpre hpost
    p p' (w.symm ▸ hD) (w'.symm ▸ hE) (isApart_birth D 0 0) eh (by push_cast; omega)
  obtain ⟨C, hC⟩ := exists_localMove_planar
    (hS := h.towerAfter_passTower h.passEnd hβ q q' g)
    (hS' := h.update.towerAfter_siteTower q q' g₁ hBt) eT' eT hl₁ hlS' hlS hpre₁ hpost₁
    p₁' p₁ (v₁'.symm ▸ hD') (v₁.symm ▸ hDt) ha eh₁.symm (by omega)
  exact ⟨_, L, C, hL, hC, rfl⟩

omit h in
variable {h : M.IsBandSite m i a P₀} in
/-- **A saddle of the outer caps passes a bridge map.** -/
theorem IsBridgeMap.eqUpToUnit_saddle (hp : IsApartPair k h.siteWidth h.siteWidth' β β₁ (-1))
    (hD : HasSmoothing k _ (W.map (move (M.siteOffset m i P₀))) D 0)
    (hE : HasSmoothing k _ ((M.startWord m i a P₀ β).map (move (M.siteOffset m i P₀))) D 0)
    (hD₁ : HasSmoothing k _ (W₁.map (move (M.siteOffset m i P₀))) D₁ 0)
    (hE₁ : HasSmoothing k _ ((M.startWord m i a P₀ β₁).map (move (M.siteOffset m i P₀))) D₁ 0)
    (hD' : HasSmoothing k _ ((M.endWord m i a P₀ β).map
      (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) D' 0)
    (hD'' : HasSmoothing k _ ((M.endWord m i a P₀ β₁).map
      (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) D'' 0)
    (hDp : HasSmoothing k _
      (Bp.map (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) Dp 0)
    (hDt : HasSmoothing k _
      (Bt.map (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) Dt 0)
    (hne : D' ≠ Dt) {g g₁ g₂ : ℤ} (hg : g - g₁ = -1) (hg₁ : g₁ - g₂ = -1)
    {V : siteStage k g hW ⟶ siteStage k g₁ hW₁}
    {R : h.siteArrow k q q' g hW ⟶ h.siteArrow k q q' g₁ hW₁}
    (hV : V ≠ 0) (hR : IsLift (2 * (M.point i).1 + 1) V R)
    {V' : siteStage k g₁ hBp ⟶ siteStage k g₂ hBt}
    {R' : h.update.siteArrow k q q' g₁ hBp ⟶ h.update.siteArrow k q q' g₂ hBt}
    (hV' : V' ≠ 0) (hR' : IsLift (2 * (M.point i).1 + 1) V' R')
    {f : h.siteArrow k q q' g hW ⟶ h.update.siteArrow k q q' g₁ hBp}
    {f₁ : h.siteArrow k q q' g₁ hW₁ ⟶ h.update.siteArrow k q q' g₂ hBt}
    (hf : h.IsBridgeMap hW hp.planar hBp f) (hf₁ : h.IsBridgeMap hW₁ hp.planar₁ hBt f₁) :
    EqUpToUnit k (f ≫ R') (R ≫ f₁) := by
  obtain ⟨L, C, hL, hC, rfl⟩ := hf
  obtain ⟨L₁, C₁, hL₁, hC₁, rfl⟩ := hf₁
  obtain ⟨U, hU, -⟩ := h.exists_middleClass (k := k) h.passStart hp hg
  obtain ⟨U', hU', -⟩ := h.exists_middleClass (k := k) h.passEnd hp hg
  obtain ⟨F, hF⟩ := h.exists_passLift h.passStart q q' hp.planar hp.planar₁ U
  obtain ⟨F', hF'⟩ := h.exists_passLift h.passEnd q q' hp.planar hp.planar₁ U'
  have e₁ := (h.eqUpToUnit_saddle_in hD' hD'' hDp hDt hp hne hg hg₁ hC hV' hR' hU' hF'
    hC₁).comp_left (L ≫ h.wayFamily k q q' g β hp.planar)
  have e₂ := (((h.isNaturalPass_wayFamily k q q') hp hg hU hU' hF hF').comp_right C₁).comp_left L
  have e₃ := (h.eqUpToUnit_start_square hp hD hD₁ hE hE₁ hg hL hU hF hV hR hL₁).comp_right
    (h.wayFamily k q q' g₁ β₁ hp.planar₁ ≫ C₁)
  simp only [Category.assoc] at e₁ e₂ e₃ ⊢
  exact e₁.trans (e₂.trans e₃)

omit h in
variable {h : M.IsBandSite m i a P₀} in
/-- **The last bridge map** is a ring followed by the saddle back. -/
theorem IsBridgeMap.eqUpToUnit_ringBirth {E : Diagram (M.siteStrands m i) (M.siteStrands m i)}
    (hp : IsApartPair k h.siteWidth h.siteWidth' β β₁ (-1))
    (hD : HasSmoothing k _ (W.map (move (M.siteOffset m i P₀))) D 0)
    (hE : HasSmoothing k _ ((M.startWord m i a P₀ β).map (move (M.siteOffset m i P₀))) E 1)
    (hE₁ : HasSmoothing k _ ((M.startWord m i a P₀ β₁).map (move (M.siteOffset m i P₀))) D 0)
    (hD' : HasSmoothing k _ ((M.endWord m i a P₀ β).map
      (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) D' 0)
    (hD'' : HasSmoothing k _ ((M.endWord m i a P₀ β₁).map
      (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) D'' 0)
    (hDp : HasSmoothing k _
      (Bp.map (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) Dp 0)
    (hDt : HasSmoothing k _
      (Bt.map (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) Dt 0)
    (hne : D' ≠ Dt) {g g₁ : ℤ} (hg : g - g₁ = -1)
    {V : siteStage k g hBp ⟶ siteStage k g₁ hBt}
    {R : h.update.siteArrow k q q' g hBp ⟶ h.update.siteArrow k q q' g₁ hBt}
    (hV : V ≠ 0) (hR : IsLift (2 * (M.point i).1 + 1) V R)
    {f : h.siteArrow k q q' g hW ⟶ h.update.siteArrow k q q' g hBp}
    {f₁ : h.siteArrow k q q' g hW ⟶ h.update.siteArrow k q q' g₁ hBt}
    (hf : h.IsRingBirth hW hp.planar hBp f) (hf₁ : h.IsBridgeMap hW hp.planar₁ hBt f₁) :
    EqUpToUnit k f₁ (f ≫ R) := by
  obtain ⟨B, C, hB, hC, rfl⟩ := hf
  obtain ⟨L, C₁, hL, hC₁, rfl⟩ := hf₁
  exact (h.eqUpToUnit_finger (h.isNaturalPass_wayFamily k q q') hp hD hE hE₁ hD' hD'' hDp hDt
    hne (by ring) hg hB hC hV hR hL hC₁).symm

section Top

variable {r' : ℕ} {T' : FramedTangle r' u v} {M' : TangleMarking T'} {mJ : Fin r' → ℕ}
  {J : Fin r'} {aJ PJ : ℕ} (hJ : M'.IsBandSite mJ J aJ PJ)

include hJ

/-- **The ring of the sum and the saddle out of the band**: over the first way, across the band and
over the second way is the ring of the first component and a bridge map. -/
theorem eqUpToUnit_bridge_top (hlev : (M'.point J).1 = (M.point i).1)
    (hn : M'.siteStrands (Function.update mJ J (mJ J + 2)) J = M.siteStrands m i)
    (hT : ∀ g x, M'.siteTower (Function.update mJ J (mJ J + 2)) J PJ q q' g x =
      M.siteTower m i P₀ q q' g x)
    {μ W₀ : List PlanarPiece} {hW₀ : M'.IsSiteWord mJ J PJ W₀}
    (hμ : IsPlanarWord hJ.siteWidth hJ.siteWidth' μ)
    (l₀ : HasLoops k (M'.siteStrands mJ J) (W₀.map (move (M'.siteOffset mJ J PJ))) 0)
    (l₁ : HasLoops k (M'.siteStrands mJ J)
      ((M'.startWord mJ J aJ PJ μ).map (move (M'.siteOffset mJ J PJ))) 1)
    {hWJ : M'.IsSiteWord (Function.update mJ J (mJ J + 2)) J PJ W₁}
    (hp : IsApartPair k h.siteWidth h.siteWidth' β β₁ (-1))
    {D₀ : Diagram (M'.siteStrands (Function.update mJ J (mJ J + 2)) J)
      (M'.siteStrands (Function.update mJ J (mJ J + 2)) J)}
    (hμD : HasSmoothing k _ ((M'.endWord mJ J aJ PJ μ).map
      (move (M'.siteOffset (Function.update mJ J (mJ J + 2)) J PJ))) D₀ 0) (eD : HEq D₀ D)
    (hE : HasSmoothing k _ ((M.startWord m i a P₀ β).map (move (M.siteOffset m i P₀))) D 0)
    (hD₁ : HasSmoothing k _ (W₁.map (move (M.siteOffset m i P₀))) D₁ 0)
    (hE₁ : HasSmoothing k _ ((M.startWord m i a P₀ β₁).map (move (M.siteOffset m i P₀))) D₁ 0)
    (hD' : HasSmoothing k _ ((M.endWord m i a P₀ β).map
      (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) D' 0)
    (hD'' : HasSmoothing k _ ((M.endWord m i a P₀ β₁).map
      (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) D'' 0)
    (hDp : HasSmoothing k _
      (Bp.map (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) Dp 0)
    (hDt : HasSmoothing k _
      (Bt.map (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) Dt 0)
    (hne : D' ≠ Dt) {g g₀ g₁ : ℤ} (hg : g₀ - g = -1) (hg₁ : g - g₁ = -1)
    {B : hJ.siteArrow k q q' g hW₀ ⟶ hJ.passArrow k hJ.passStart q q' g₀ hμ}
    (hB : IsStageMove (2 * (M'.point J).1) _ _ (hJ.towerAfter_siteTower q q' g hW₀)
      (hJ.towerAfter_passTower hJ.passStart hμ q q' g₀) B)
    {θ : hJ.passArrow k hJ.passEnd q q' g₀ hμ ⟶ h.passArrow k h.passStart q q' g₀ hp.planar}
    (hθ : IsStageMove (2 * (M'.point J).1) _ _ (hJ.towerAfter_passTower hJ.passEnd hμ q q' g₀)
      (h.towerAfter_passTower h.passStart hp.planar q q' g₀) θ)
    {E : h.passArrow k h.passEnd q q' g₀ hp.planar ⟶ h.update.siteArrow k q q' g hBp}
    (hEm : IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_passTower h.passEnd hp.planar q q' g₀)
      (h.update.towerAfter_siteTower q q' g hBp) E)
    {V : siteStage k g hBp ⟶ siteStage k g₁ hBt}
    {R : h.update.siteArrow k q q' g hBp ⟶ h.update.siteArrow k q q' g₁ hBt}
    (hV : V ≠ 0) (hR : IsLift (2 * (M.point i).1 + 1) V R)
    {fJ : hJ.siteArrow k q q' g hW₀ ⟶ hJ.update.siteArrow k q q' g hWJ}
    (hfJ : hJ.IsRingBirth hW₀ hμ hWJ fJ) (hW₁' : M.IsSiteWord m i P₀ W₁)
    {f : h.siteArrow k q q' g hW₁' ⟶ h.update.siteArrow k q q' g₁ hBt}
    (hf : h.IsBridgeMap hW₁' hp.planar₁ hBt f)
    (eX : hJ.update.siteArrow k q q' g hWJ = h.siteArrow k q q' g hW₁') :
    EqUpToUnit k
      ((B ≫ hJ.wayFamily k q q' g₀ μ hμ ≫ θ ≫ h.wayFamily k q q' g₀ β hp.planar ≫ E) ≫ R)
      (fJ ≫ eqToHom eX ≫ f) := by
  have hfJ' : ∀ g', g - 1 = g' →
      ∃ (B₁ : hJ.siteArrow k q q' g hW₀ ⟶ hJ.passArrow k hJ.passStart q q' g' hμ)
        (S : hJ.passArrow k hJ.passEnd q q' g' hμ ⟶ hJ.update.siteArrow k q q' g hWJ),
      IsStageMove (2 * (M'.point J).1) _ _ (hJ.towerAfter_siteTower q q' g hW₀)
        (hJ.towerAfter_passTower hJ.passStart hμ q q' g') B₁ ∧
      IsStageMove (2 * (M'.point J).1) _ _ (hJ.towerAfter_passTower hJ.passEnd hμ q q' g')
        (hJ.update.towerAfter_siteTower q q' g hWJ) S ∧
      fJ = B₁ ≫ hJ.wayFamily k q q' g' μ hμ ≫ S := by
    rintro _ rfl
    exact hfJ
  obtain ⟨B₁, S, hB₁, hS, rfl⟩ := hfJ' g₀ (by omega)
  obtain ⟨L, C₁, hL, hC₁, rfl⟩ := hf
  have tr : ∀ {N b pos : ℕ} {X Y Y' : List TowerStage} (hX : towerAfter N X = b)
      (hY : towerAfter N Y = b) (hY' : towerAfter N Y' = b) (f : towerArrow k N X hX ⟶
        towerArrow k N Y hY) (e : towerArrow k N Y hY = towerArrow k N Y' hY'), Y = Y' →
      IsStageMove pos X Y hX hY f → IsStageMove pos X Y' hX hY'
        (f ≫ eqToHom e : towerArrow k N X hX ⟶ towerArrow k N Y' hY') := by
    intro N b pos X Y Y' hX hY hY' f e eY hf
    subst eY
    simpa using hf
  have hS' := tr _ _ (h.towerAfter_siteTower q q' g hW₁') S eX (hT g W₁) hS
  obtain ⟨U, hU, -⟩ := h.exists_middleClass (k := k) h.passStart hp hg
  obtain ⟨U', hU', -⟩ := h.exists_middleClass (k := k) h.passEnd hp hg
  obtain ⟨F, hF⟩ := h.exists_passLift h.passStart q q' hp.planar hp.planar₁ U
  obtain ⟨F', hF'⟩ := h.exists_passLift h.passEnd q q' hp.planar hp.planar₁ U'
  have sB : EqUpToUnit k B B₁ := by
    obtain ⟨pre, post, X, X', hl, hlX, hlX', hpre, -, w, w', p, p', eh, eq, eS, eS'⟩ :=
      hJ.exists_cutPair hJ.passStart mJ (M'.reachedMultiplicity_start mJ J)
        (M'.startWord mJ J aJ PJ) q q' (hJ.startWin q q') (g := g) (g₁ := g₀) hW₀ hμ
    exact eqUpToUnit_localMoves hl hlX hlX' hpre ((wordAfter_stagesWord _ _).symm.trans p.after)
      ((wordAfter_stagesWord _ _).symm.trans p'.after) eS eS' p.crossings p'.crossings
      (w.symm ▸ l₀) (w'.symm ▸ l₁) eh (δ := 1) (by omega) (by norm_num) hB hB₁
  have e₁ := (h.eqUpToUnit_saddle_in hD' hD'' hDp hDt hp hne hg hg₁ hEm hV hR hU' hF'
    hC₁).comp_left (B ≫ hJ.wayFamily k q q' g₀ μ hμ ≫ θ ≫ h.wayFamily k q q' g₀ β hp.planar)
  have e₂ := (((h.isNaturalPass_wayFamily k q q') hp hg hU hU' hF hF').comp_right C₁).comp_left
    (B ≫ hJ.wayFamily k q q' g₀ μ hμ ≫ θ)
  have e₃ := ((hJ.eqUpToUnit_turn_split h hlev hn hT hp hμD eD hD₁ hE hE₁ hg hθ hU hF hS'
    hL).comp_right (h.wayFamily k q q' g β₁ hp.planar₁ ≫ C₁)).comp_left
      (B ≫ hJ.wayFamily k q q' g₀ μ hμ)
  have e₄ := sB.comp_right (hJ.wayFamily k q q' g₀ μ hμ ≫ S ≫ eqToHom eX ≫ L ≫
    h.wayFamily k q q' g β₁ hp.planar₁ ≫ C₁)
  simp only [Category.assoc] at e₁ e₂ e₃ e₄ ⊢
  exact e₁.trans (e₂.trans (e₃.trans e₄))

end Top

end FoamCat.TangleMarking.IsBandSite

end
