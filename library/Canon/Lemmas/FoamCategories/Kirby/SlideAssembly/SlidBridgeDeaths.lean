/-
A turnback of the slid component taken back across a band.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandMerge
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.RingSquares

/-!
# Bridges back at a band

The reverses of the bridge maps.  A bridge death opens out of the band by a saddle, goes back
round the component and closes into the band.  A saddle back followed by a ring of the sum that is
closed is a bridge death followed by the ring of the other component closed.  The saddles back of
the outer caps pass bridge deaths, and the last is a saddle back followed by a ring closed.

## Main definitions

* `FoamCat.TangleMarking.IsBandSite.IsBridgeDeath`: the bridge deaths.

## Main results

* `FoamCat.TangleMarking.IsBandSite.exists_bridgeDeath`: they exist.
* `FoamCat.TangleMarking.IsBandSite.IsBridgeDeath.eqUpToUnit_saddle`: saddles back pass.
* `FoamCat.TangleMarking.IsBandSite.IsBridgeDeath.eqUpToUnit_ringDeath`: the last one.
* `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_bridgeDeath_top`: the ring of the sum closed.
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

/-- **A bridge death**: a saddle out of the band into the middle word `β`, the way back, and a
closing into the band. -/
def IsBridgeDeath {g g₁ : ℤ} {W β Wt : List PlanarPiece}
    (hWt : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ Wt)
    (hβ : IsPlanarWord h.siteWidth h.siteWidth' β) (hW : M.IsSiteWord m i P₀ W)
    (f : h.update.siteArrow k q q' g hWt ⟶ h.siteArrow k q q' g₁ hW) : Prop :=
  ∃ (C : h.update.siteArrow k q q' g hWt ⟶ h.passArrow k h.passEnd q q' g₁ hβ)
    (L : h.passArrow k h.passStart q q' g₁ hβ ⟶ h.siteArrow k q q' g₁ hW),
    IsStageMove (2 * (M.point i).1) _ _ (h.update.towerAfter_siteTower q q' g hWt)
      (h.towerAfter_passTower h.passEnd hβ q q' g₁) C ∧
    IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_passTower h.passStart hβ q q' g₁)
      (h.towerAfter_siteTower q q' g₁ hW) L ∧
    f = C ≫ inv (h.wayFamily k q q' g₁ β hβ) ≫ L

variable {W W₁ β β₁ Bp Bt : List PlanarPiece} {hW : M.IsSiteWord m i P₀ W}
  {hW₁ : M.IsSiteWord m i P₀ W₁}
  {hBp : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ Bp}
  {hBt : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ Bt}
  {D D₁ : Diagram (M.siteStrands m i) (M.siteStrands m i)}
  {D' D'' Dp Dt : Diagram (M.siteStrands (Function.update m i (m i + 2)) i)
    (M.siteStrands (Function.update m i (m i + 2)) i)}

/-- **Bridge deaths exist** where the bridge starts a saddle from the band and ends with the
diagram of the word. -/
theorem exists_bridgeDeath (hβ : IsPlanarWord h.siteWidth h.siteWidth' β)
    (hD : HasSmoothing k _ (W.map (move (M.siteOffset m i P₀))) D 0)
    (hE : HasSmoothing k _ ((M.startWord m i a P₀ β).map (move (M.siteOffset m i P₀))) D 0)
    (hD' : HasSmoothing k _ ((M.endWord m i a P₀ β).map
      (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) D' 0)
    (hDt : HasSmoothing k _
      (Bt.map (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) Dt 0)
    (ha : IsApart (-1) Dt 0 D' 0) {g g₁ : ℤ} (hg : g - g₁ = -1) :
    ∃ f : h.update.siteArrow k q q' g hBt ⟶ h.siteArrow k q q' g₁ hW,
      h.IsBridgeDeath hBt hβ hW f := by
  obtain ⟨pre, post, B, B', hl, hlB, hlB', hpre, hpost, w, w', p, p', eh, eq, eS, eS'⟩ :=
    h.exists_cutPair h.passStart m (M.reachedMultiplicity_start m i) (M.startWord m i a P₀) q q'
      (h.startWin q q') (g := g₁) (g₁ := g₁) hW hβ
  obtain ⟨pre₁, post₁, S, S', hl₁, hlS, hlS', hpre₁, hpost₁, v₁, v₁', p₁, p₁', eh₁, eq₁, eT,
    eT'⟩ :=
    h.exists_cutPair h.passEnd _ (M.reachedMultiplicity_end m i) (M.endWord m i a P₀) q q'
      (h.endWin q q') (g := g) (g₁ := g₁) hBt hβ
  obtain ⟨L, hL⟩ := exists_localMove_planar
    (hS := h.towerAfter_passTower h.passStart hβ q q' g₁)
    (hS' := h.towerAfter_siteTower q q' g₁ hW) eS' eS hl hlB' hlB hpre hpost
    p' p (w'.symm ▸ hE) (w.symm ▸ hD) (isApart_birth D 0 0) eh.symm (by push_cast; omega)
  obtain ⟨C, hC⟩ := exists_localMove_planar
    (hS := h.update.towerAfter_siteTower q q' g hBt)
    (hS' := h.towerAfter_passTower h.passEnd hβ q q' g₁) eT eT' hl₁ hlS hlS' hpre₁ hpost₁
    p₁ p₁' (v₁.symm ▸ hDt) (v₁'.symm ▸ hD') ha eh₁ (by omega)
  exact ⟨_, C, L, hC, hL, rfl⟩

omit h in
variable {h : M.IsBandSite m i a P₀} in
/-- **A saddle back of the outer caps passes a bridge death.** -/
theorem IsBridgeDeath.eqUpToUnit_saddle (hp : IsApartPair k h.siteWidth h.siteWidth' β β₁ (-1))
    (hD : HasSmoothing k _ (W.map (move (M.siteOffset m i P₀))) D 0)
    (hE : HasSmoothing k _ ((M.startWord m i a P₀ β).map (move (M.siteOffset m i P₀))) D 0)
    (hD₁ : HasSmoothing k _ (W₁.map (move (M.siteOffset m i P₀))) D₁ 0)
    (hE₁ : HasSmoothing k _ ((M.startWord m i a P₀ β₁).map (move (M.siteOffset m i P₀))) D₁ 0)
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
    {Vw : siteStage k g₁ hW ⟶ siteStage k g₀ hW₁}
    {Rw : h.siteArrow k q q' g₁ hW ⟶ h.siteArrow k q q' g₀ hW₁}
    (hVw : Vw ≠ 0) (hRw : IsLift (2 * (M.point i).1 + 1) Vw Rw)
    {f : h.update.siteArrow k q q' g hBt ⟶ h.siteArrow k q q' g₁ hW}
    {f₁ : h.update.siteArrow k q q' g₁ hBp ⟶ h.siteArrow k q q' g₀ hW₁}
    (hf : h.IsBridgeDeath hBt hp.planar hW f) (hf₁ : h.IsBridgeDeath hBp hp.planar₁ hW₁ f₁) :
    EqUpToUnit k (R ≫ f₁) (f ≫ Rw) := by
  obtain ⟨C₁, L, hC₁, hL, rfl⟩ := hf
  obtain ⟨C, L₁, hC, hL₁, rfl⟩ := hf₁
  exact h.eqUpToUnit_merge_step (h.isNaturalPass_wayFamily k q q') hp hD hD₁ hE hE₁ hD' hD'' hDp
    hDt hne hg hg₁ hV hR hC hL₁ hC₁ hL hVw hRw

omit h in
variable {h : M.IsBandSite m i a P₀} in
/-- **The last bridge death** is a saddle back followed by a ring closed. -/
theorem IsBridgeDeath.eqUpToUnit_ringDeath {E : Diagram (M.siteStrands m i) (M.siteStrands m i)}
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
    (hne : Dt ≠ D') {g g₁ : ℤ} (hg : g - g₁ = -1)
    {V : siteStage k g hBt ⟶ siteStage k g₁ hBp}
    {R : h.update.siteArrow k q q' g hBt ⟶ h.update.siteArrow k q q' g₁ hBp}
    (hV : V ≠ 0) (hR : IsLift (2 * (M.point i).1 + 1) V R)
    {f : h.update.siteArrow k q q' g₁ hBp ⟶ h.siteArrow k q q' g₁ hW}
    {f₁ : h.update.siteArrow k q q' g hBt ⟶ h.siteArrow k q q' g₁ hW}
    (hf : h.IsRingDeath hW hp.planar hBp f) (hf₁ : h.IsBridgeDeath hBt hp.planar₁ hW f₁) :
    EqUpToUnit k f₁ (R ≫ f) := by
  obtain ⟨C, B, hC, hB, rfl⟩ := hf
  obtain ⟨C₁, L, hC₁, hL, rfl⟩ := hf₁
  exact (h.eqUpToUnit_finger_death (h.isNaturalPass_wayFamily k q q') hp hD hE hE₁ hD' hD'' hDp
    hDt hne hg (by ring) hV hR hC hB hC₁ hL).symm

section Top

variable {r' : ℕ} {T' : FramedTangle r' u v} {M' : TangleMarking T'} {mJ : Fin r' → ℕ}
  {J : Fin r'} {aJ PJ : ℕ} (hJ : M'.IsBandSite mJ J aJ PJ)

include hJ

/-- **A saddle back and the ring of the sum closed**: back over the second way, across the band and
back over the first way is a bridge death and the ring of the first component closed. -/
theorem eqUpToUnit_bridgeDeath_top (hlev : (M'.point J).1 = (M.point i).1)
    (hn : M'.siteStrands (Function.update mJ J (mJ J + 2)) J = M.siteStrands m i)
    (hT : ∀ g x, M'.siteTower (Function.update mJ J (mJ J + 2)) J PJ q q' g x =
      M.siteTower m i P₀ q q' g x)
    {μ W₀ : List PlanarPiece} {hW₀ : M'.IsSiteWord mJ J PJ W₀}
    (hμ : IsPlanarWord hJ.siteWidth hJ.siteWidth' μ)
    (l₀ : HasLoops k (M'.siteStrands mJ J) (W₀.map (move (M'.siteOffset mJ J PJ))) 0)
    (l₁ : HasLoops k (M'.siteStrands mJ J)
      ((M'.startWord mJ J aJ PJ μ).map (move (M'.siteOffset mJ J PJ))) 1)
    {hWJ : M'.IsSiteWord (Function.update mJ J (mJ J + 2)) J PJ W}
    (hp : IsApartPair k h.siteWidth h.siteWidth' β₁ β (-1))
    {D₀ : Diagram (M'.siteStrands (Function.update mJ J (mJ J + 2)) J)
      (M'.siteStrands (Function.update mJ J (mJ J + 2)) J)}
    (hμD : HasSmoothing k _ ((M'.endWord mJ J aJ PJ μ).map
      (move (M'.siteOffset (Function.update mJ J (mJ J + 2)) J PJ))) D₀ 0) (eD : HEq D₀ D)
    (hE : HasSmoothing k _ ((M.startWord m i a P₀ β).map (move (M.siteOffset m i P₀))) D 0)
    (hD₁ : HasSmoothing k _ (W.map (move (M.siteOffset m i P₀))) D₁ 0)
    (hE₁ : HasSmoothing k _ ((M.startWord m i a P₀ β₁).map (move (M.siteOffset m i P₀))) D₁ 0)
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
    {E : h.update.siteArrow k q q' g₁ hBp ⟶ h.passArrow k h.passEnd q q' g₀ hp.planar₁}
    (hEm : IsStageMove (2 * (M.point i).1) _ _ (h.update.towerAfter_siteTower q q' g₁ hBp)
      (h.towerAfter_passTower h.passEnd hp.planar₁ q q' g₀) E)
    {θ : h.passArrow k h.passStart q q' g₀ hp.planar₁ ⟶ hJ.passArrow k hJ.passEnd q q' g₀ hμ}
    (hθ : IsStageMove (2 * (M'.point J).1) _ _
      (h.towerAfter_passTower h.passStart hp.planar₁ q q' g₀)
      (hJ.towerAfter_passTower hJ.passEnd hμ q q' g₀) θ)
    {B : hJ.passArrow k hJ.passStart q q' g₀ hμ ⟶ hJ.siteArrow k q q' g₁ hW₀}
    (hB : IsStageMove (2 * (M'.point J).1) _ _ (hJ.towerAfter_passTower hJ.passStart hμ q q' g₀)
      (hJ.towerAfter_siteTower q q' g₁ hW₀) B)
    {fJ : hJ.update.siteArrow k q q' g₁ hWJ ⟶ hJ.siteArrow k q q' g₁ hW₀}
    (hfJ : hJ.IsRingDeath hW₀ hμ hWJ fJ) (hW' : M.IsSiteWord m i P₀ W)
    {f : h.update.siteArrow k q q' g hBt ⟶ h.siteArrow k q q' g₁ hW'}
    (hf : h.IsBridgeDeath hBt hp.planar hW' f)
    (eX : h.siteArrow k q q' g₁ hW' = hJ.update.siteArrow k q q' g₁ hWJ) :
    EqUpToUnit k
      (R ≫ E ≫ inv (h.wayFamily k q q' g₀ β hp.planar₁) ≫ θ ≫
        inv (hJ.wayFamily k q q' g₀ μ hμ) ≫ B)
      (f ≫ eqToHom eX ≫ fJ) := by
  have hfJ' : ∀ g', g₁ + 1 = g' →
      ∃ (S : hJ.update.siteArrow k q q' g₁ hWJ ⟶ hJ.passArrow k hJ.passEnd q q' g' hμ)
        (B₁ : hJ.passArrow k hJ.passStart q q' g' hμ ⟶ hJ.siteArrow k q q' g₁ hW₀),
      IsStageMove (2 * (M'.point J).1) _ _ (hJ.update.towerAfter_siteTower q q' g₁ hWJ)
        (hJ.towerAfter_passTower hJ.passEnd hμ q q' g') S ∧
      IsStageMove (2 * (M'.point J).1) _ _ (hJ.towerAfter_passTower hJ.passStart hμ q q' g')
        (hJ.towerAfter_siteTower q q' g₁ hW₀) B₁ ∧
      fJ = S ≫ inv (hJ.wayFamily k q q' g' μ hμ) ≫ B₁ := by
    rintro _ rfl
    exact hfJ
  obtain ⟨S, B₁, hS, hB₁, rfl⟩ := hfJ' g₀ (by omega)
  obtain ⟨C₁, L, hC₁, hL, rfl⟩ := hf
  have tr : ∀ {N b pos : ℕ} {X X' Y : List TowerStage} (hX : towerAfter N X = b)
      (hX' : towerAfter N X' = b) (hY : towerAfter N Y = b) (f : towerArrow k N X hX ⟶
        towerArrow k N Y hY) (e : towerArrow k N X' hX' = towerArrow k N X hX), X' = X →
      IsStageMove pos X Y hX hY f → IsStageMove pos X' Y hX' hY
        (eqToHom e ≫ f : towerArrow k N X' hX' ⟶ towerArrow k N Y hY) := by
    intro N b pos X X' Y hX hX' hY f e eY hf
    subst eY
    simpa using hf
  have hS' := tr _ (h.towerAfter_siteTower q q' g₁ hW') _ S eX (hT g₁ W).symm hS
  have sB : EqUpToUnit k B B₁ := by
    obtain ⟨pre, post, X, X', hl, hlX, hlX', hpre, -, w, w', p, p', eh, eq, eS, eS'⟩ :=
      hJ.exists_cutPair hJ.passStart mJ (M'.reachedMultiplicity_start mJ J)
        (M'.startWord mJ J aJ PJ) q q' (hJ.startWin q q') (g := g₁) (g₁ := g₀) hW₀ hμ
    exact eqUpToUnit_localMoves hl hlX' hlX hpre ((wordAfter_stagesWord _ _).symm.trans p'.after)
      ((wordAfter_stagesWord _ _).symm.trans p.after) eS' eS p'.crossings p.crossings
      (w'.symm ▸ l₁) (w.symm ▸ l₀) eh.symm (δ := 1) (by omega) (by norm_num) hB hB₁
  have e₁ := (hJ.eqUpToUnit_merge_top h hlev hn hT (h.isNaturalPass_wayFamily k q q') hp hμD eD
    hD₁ hE hE₁ hD' hD'' hDp hDt hne hg hg₁ hV hR hEm hθ hC₁ hL hS').comp_right
      (inv (hJ.wayFamily k q q' g₀ μ hμ) ≫ B)
  have e₂ := sB.comp_left (C₁ ≫ inv (h.wayFamily k q q' g₁ β₁ hp.planar) ≫ L ≫ eqToHom eX ≫ S ≫
    inv (hJ.wayFamily k q q' g₀ μ hμ))
  simp only [Category.assoc] at e₁ e₂ ⊢
  exact e₁.trans e₂

end Top

end FoamCat.TangleMarking.IsBandSite

end
