/-
Saddles of the two bundles pass the rings born or closed at the mark.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteFingers
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteRings

/-!
# Rings past saddles

A saddle between two words of the two bundles passes a ring born or closed at the mark, where it
is a saddle between the ring words and between the words with two parallels more.  At the start of
the way a saddle and the birth of a circle are the birth and the saddle beside the circle, the way
is natural, and at the end two saddles in a row agree.

## Main results

* `FoamCat.comp_ne_zero_planarStages`: maps of windows through one without circles.
* `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_saddle_birth`,
  `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_death_saddle`: the start of the way.
* `FoamCat.TangleMarking.IsBandSite.IsRingBirth.eqUpToUnit_saddle`,
  `FoamCat.TangleMarking.IsBandSite.IsRingDeath.eqUpToUnit_saddle`: the squares.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram)

variable {k : Type} [Field k] {n c : ℕ}

/-- **Maps of windows that are not zero compose to one that is not zero** through a window
without circles, where the degrees leave no room for a dot. -/
theorem comp_ne_zero_planarStages {S S' S'' : List TowerStage} {D D' D'' : Diagram n c}
    {l l'' : ℕ} {H Q' : ℤ} (w' : IsPlainWindow k n c S' D' H Q')
    (pS : IsPlanarWord n c (stagesWord S)) (pS'' : IsPlanarWord n c (stagesWord S''))
    (hs : HasSmoothing k n (stagesWord S) D l) (hs'' : HasSmoothing k n (stagesWord S'') D'' l'')
    {hS : towerAfter n S = c} {hS'' : towerAfter n S'' = c}
    (eH : stagesHShift S = H) (eH'' : stagesHShift S'' = H)
    (h₁ : (l : ℤ) ≤ stagesQShift S - Q' + 1) (h₂ : (l'' : ℤ) ≤ Q' - stagesQShift S'' + 1)
    (h₃ : (l + l'' : ℤ) ≤ stagesQShift S - stagesQShift S'' + 1)
    {f : towerArrow k n S hS ⟶ towerArrow k n S' w'.after} (hf : f ≠ 0)
    {g : towerArrow k n S' w'.after ⟶ towerArrow k n S'' hS''} (hg : g ≠ 0) : f ≫ g ≠ 0 := by
  obtain ⟨i⟩ := exists_planarStagesIso (K := k) hS pS (.refl _ _) pS.crossings
  obtain ⟨i'⟩ := w'.exists_iso
  obtain ⟨i''⟩ := exists_planarStagesIso (K := k) hS'' pS'' (.refl _ _) pS''.crossings
  rw [eH] at i
  rw [eH''] at i''
  obtain ⟨ht, s, e⟩ := exists_smul_topClass_of_ne_zero (hx := pS) (hx' := w'.planar)
    (δ := i.inv ≫ f ≫ i'.hom) hs w'.smoothing (inv_comp_comp_hom_ne_zero i i' hf)
    (by push_cast; omega)
  obtain ⟨ht', s', e'⟩ := exists_smul_topClass_of_ne_zero (hx := w'.planar) (hx' := pS'')
    (δ := i'.inv ≫ g ≫ i''.hom) w'.smoothing hs'' (inv_comp_comp_hom_ne_zero i' i'' hg)
    (by push_cast; omega)
  obtain ⟨ht'', he⟩ := topClass_comp_of_loops_le H ht ht' hs w'.smoothing hs'' h₃
  intro h0
  have key : (i.inv ≫ f ≫ i'.hom) ≫ (i'.inv ≫ g ≫ i''.hom) = 0 := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% h0]
    simp
  rw [e, e', Linear.smul_comp, Linear.comp_smul, smul_smul, he] at key
  exact topClass_ne_zero H ht'' ((IsUnit.smul_eq_zero (s.isUnit.mul s'.isUnit)).1 key)

namespace TangleMarking.IsBandSite

open PlanarPiece (move)

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T} {m : Fin r → ℕ}
  {i : Fin r} {a P₀ : ℕ} (h : M.IsBandSite m i a P₀) {q q' : ℕ → ℤ}
  {hst : IsPassState (M.path i).length 0 true} {β β₁ β' β₁' : List PlanarPiece}
  {hβ : M.IsSiteWord m i P₀ β} {hβ₁ : M.IsSiteWord m i P₀ β₁}
  {E E₁ E' E₁' : Diagram (M.siteStrands m i) (M.siteStrands m i)}
  (hE : HasSmoothing k _ (β.map (move (M.siteOffset m i P₀))) E 0)
  (hE₁ : HasSmoothing k _ (β₁.map (move (M.siteOffset m i P₀))) E₁ 0)
  (hE' : HasSmoothing k _ ((M.startWord m i a P₀ β').map (move (M.siteOffset m i P₀))) E' 1)
  (hE₁' : HasSmoothing k _ ((M.startWord m i a P₀ β₁').map (move (M.siteOffset m i P₀))) E₁' 1)
  (hp : IsApartPair k h.siteWidth h.siteWidth' β' β₁' (-1))

include h hE hE₁ hE' hE₁' hp

/-- **A saddle and a birth at the start of the way** are the birth and the saddle beside the
circle, up to a unit. -/
theorem eqUpToUnit_saddle_birth {g₀ g g₁ : ℤ} (hg₀ : g₀ - g = -1) (hg : g - g₁ = -1)
    {V : siteStage k g hβ ⟶ siteStage k g₁ hβ₁}
    {R : h.siteArrow k q q' g hβ ⟶ h.siteArrow k q q' g₁ hβ₁}
    (hV : V ≠ 0) (hR : IsLift (2 * (M.point i).1 + 1) V R)
    {B : h.siteArrow k q q' g hβ ⟶ h.passArrow k hst q q' g₀ hp.planar}
    (hB : IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_siteTower q q' g hβ)
      (h.towerAfter_passTower hst hp.planar q q' g₀) B)
    {B₁ : h.siteArrow k q q' g₁ hβ₁ ⟶ h.passArrow k hst q q' g hp.planar₁}
    (hB₁ : IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_siteTower q q' g₁ hβ₁)
      (h.towerAfter_passTower hst hp.planar₁ q q' g) B₁)
    {U : h.middleArrow k hst g₀ hp.planar ⟶ h.middleArrow k hst g hp.planar₁}
    {F : h.passArrow k hst q q' g₀ hp.planar ⟶ h.passArrow k hst q q' g hp.planar₁}
    (hU : U ≠ 0) (hF : IsLift (2 * (M.point i).1 + 1) U F) :
    EqUpToUnit k (R ≫ B₁) (B ≫ F) := by
  obtain ⟨pre, post, hX, qX, hZ, qZ, wX, wZ, hl, hside, cuts⟩ :=
    h.exists_passCuts hst m (M.reachedMultiplicity_start m i) (M.startWord m i a P₀) q q'
      (fun X Z => X = [] ∨ Z = []) (h.startWin q q')
  obtain ⟨eS, -, -, -, -⟩ := cuts g β
  obtain ⟨eS₁, -, -, -, -⟩ := cuts g₁ β₁
  obtain ⟨-, e', em', ew', c'⟩ := cuts g₀ β'
  obtain ⟨-, e₁', em₁', ew₁', c₁'⟩ := cuts g β₁'
  obtain ⟨px, py, pz, hpre, -⟩ := c' hp.planar
  obtain ⟨-, py₁, -, -, -⟩ := c₁' hp.planar₁
  have pn : IsPlanarWord (M.siteStrands m i) (M.siteStrands m i) ([] : List PlanarPiece) :=
    ⟨trivial, rfl, rfl⟩
  have w₀ := IsPlainWindow.triple (k := k) (hx := hX) (qx := qX) (hy := 0) (g := g) (hz := hZ)
    (qz := qZ) pn hβ pn (D := E) (by simpa using hE) rfl rfl
  have w₁ := IsPlainWindow.triple (k := k) (hx := hX) (qx := qX) (hy := 0) (g := g₁) (hz := hZ)
    (qz := qZ) pn hβ₁ pn (D := E₁) (by simpa using hE₁) rfl rfl
  have ww₁ : stagesWord [(hX, qX, wX), ((0 : ℤ), g, β₁'.map (move (M.siteOffset m i P₀))),
      (hZ, qZ, wZ)] = (M.startWord m i a P₀ β₁').map (move (M.siteOffset m i P₀)) := by
    rw [← ew₁']; simp [stagesWord, TowerStage.word]
  obtain ⟨α, hα, hαL⟩ := hB.exists_window_lift eS e' hl rfl rfl w₀.after
    (towerAfter_planarWindow px py pz) hpre
  obtain ⟨α₁, hα₁, hαL₁⟩ := hB₁.exists_window_lift eS₁ e₁' hl rfl rfl w₁.after
    (towerAfter_planarWindow px py₁ pz) hpre
  obtain ⟨U', hU', hU'0⟩ := hF.exists_congr_window
    (D := [((0 : ℤ), g₀, β'.map (move (M.siteOffset m i P₀)))])
    (D' := [((0 : ℤ), g, β₁'.map (move (M.siteOffset m i P₀)))])
    (hD := py.after) (hD' := py₁.after) rfl rfl (by rw [em']) (by rw [em₁'])
  obtain ⟨A, hA⟩ := h.exists_passMiddle_smoothing (k := k) hst hp.planar hp.capsCups
  obtain ⟨A₁, hA₁⟩ := h.exists_passMiddle_smoothing (k := k) hst hp.planar₁ hp.capsCups₁
  rw [em'] at hA
  rw [em₁'] at hA₁
  have p₁' := ww₁.symm ▸ ew₁' ▸ (px.append py₁).append pz
  have hleft := comp_ne_zero_planarStages w₁ w₀.planar p₁' w₀.smoothing (ww₁.symm ▸ hE₁')
    (hS := w₀.after) (hS'' := towerAfter_planarWindow px py₁ pz) w₀.hShift_eq
    (by simp [stagesHShift, TowerStage.hShift])
    (by simp [stagesQShift, TowerStage.qShift]; omega)
    (by simp [stagesQShift, TowerStage.qShift]; omega)
    (by simp [stagesQShift, TowerStage.qShift])
    (extend_straight_ne_zero pn hβ hβ₁ pn hV) hα₁
  have hright := comp_middleSaddle_ne_zero px py py₁ pz w₀ hside hA hA₁ (ew' ▸ hE')
    (ew₁' ▸ hE₁') le_rfl (h := 0) (g := g₀) (g₁ := g) (hx := hX) (qx := qX) (hz := hZ)
    (qz := qZ) rfl (by omega) hg₀ hα (hU'0 hU)
  exact ((hR.to_window pn hβ hβ₁ pn eS hpre hl).comp hαL₁).eqUpToUnit
    (hαL.comp (hU'.to_window px py py₁ pz e' hpre hl))
    (eqUpToUnit_planarStages w₀.planar.crossings p₁'.crossings ⟨_, _, w₀.smoothing⟩
      ⟨_, _, ww₁.symm ▸ hE₁'⟩ (δ := 0)
      (w₀.hShift_eq.trans (by simp [stagesHShift, TowerStage.hShift]))
      (by simp [stagesQShift, TowerStage.qShift]) (by norm_num) hleft hright)

/-- **A death and a saddle at the start of the way** are the saddle beside the circle and the
death, up to a unit. -/
theorem eqUpToUnit_death_saddle {g g₁ g₂ : ℤ} (hg : g - g₁ = -1) (hg₂ : g₁ - g₂ = -1)
    {V : siteStage k g hβ ⟶ siteStage k g₁ hβ₁}
    {R : h.siteArrow k q q' g hβ ⟶ h.siteArrow k q q' g₁ hβ₁}
    (hV : V ≠ 0) (hR : IsLift (2 * (M.point i).1 + 1) V R)
    {D : h.passArrow k hst q q' g₁ hp.planar ⟶ h.siteArrow k q q' g hβ}
    (hD : IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_passTower hst hp.planar q q' g₁)
      (h.towerAfter_siteTower q q' g hβ) D)
    {D₁ : h.passArrow k hst q q' g₂ hp.planar₁ ⟶ h.siteArrow k q q' g₁ hβ₁}
    (hD₁ : IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_passTower hst hp.planar₁ q q' g₂)
      (h.towerAfter_siteTower q q' g₁ hβ₁) D₁)
    {U : h.middleArrow k hst g₁ hp.planar ⟶ h.middleArrow k hst g₂ hp.planar₁}
    {F : h.passArrow k hst q q' g₁ hp.planar ⟶ h.passArrow k hst q q' g₂ hp.planar₁}
    (hU : U ≠ 0) (hF : IsLift (2 * (M.point i).1 + 1) U F) :
    EqUpToUnit k (F ≫ D₁) (D ≫ R) := by
  obtain ⟨pre, post, hX, qX, hZ, qZ, wX, wZ, hl, hside, cuts⟩ :=
    h.exists_passCuts hst m (M.reachedMultiplicity_start m i) (M.startWord m i a P₀) q q'
      (fun X Z => X = [] ∨ Z = []) (h.startWin q q')
  obtain ⟨eS, -, -, -, -⟩ := cuts g β
  obtain ⟨eS₁, -, -, -, -⟩ := cuts g₁ β₁
  obtain ⟨-, e', em', ew', c'⟩ := cuts g₁ β'
  obtain ⟨-, e₁', em₁', ew₁', c₁'⟩ := cuts g₂ β₁'
  obtain ⟨px, py, pz, hpre, -⟩ := c' hp.planar
  obtain ⟨-, py₁, -, -, -⟩ := c₁' hp.planar₁
  have pn : IsPlanarWord (M.siteStrands m i) (M.siteStrands m i) ([] : List PlanarPiece) :=
    ⟨trivial, rfl, rfl⟩
  have w₀ := IsPlainWindow.triple (k := k) (hx := hX) (qx := qX) (hy := 0) (g := g) (hz := hZ)
    (qz := qZ) pn hβ pn (D := E) (by simpa using hE) rfl rfl
  have w₁ := IsPlainWindow.triple (k := k) (hx := hX) (qx := qX) (hy := 0) (g := g₁) (hz := hZ)
    (qz := qZ) pn hβ₁ pn (D := E₁) (by simpa using hE₁) rfl rfl
  have ww : stagesWord [(hX, qX, wX), ((0 : ℤ), g₁, β'.map (move (M.siteOffset m i P₀))),
      (hZ, qZ, wZ)] = (M.startWord m i a P₀ β').map (move (M.siteOffset m i P₀)) := by
    rw [← ew']; simp [stagesWord, TowerStage.word]
  obtain ⟨α, hα, hαL⟩ := hD.exists_window_lift e' eS hl rfl rfl
    (towerAfter_planarWindow px py pz) w₀.after hpre
  obtain ⟨α₁, hα₁, hαL₁⟩ := hD₁.exists_window_lift e₁' eS₁ hl rfl rfl
    (towerAfter_planarWindow px py₁ pz) w₁.after hpre
  obtain ⟨U', hU', hU'0⟩ := hF.exists_congr_window
    (D := [((0 : ℤ), g₁, β'.map (move (M.siteOffset m i P₀)))])
    (D' := [((0 : ℤ), g₂, β₁'.map (move (M.siteOffset m i P₀)))])
    (hD := py.after) (hD' := py₁.after) rfl rfl (by rw [em']) (by rw [em₁'])
  obtain ⟨A, hA⟩ := h.exists_passMiddle_smoothing (k := k) hst hp.planar hp.capsCups
  obtain ⟨A₁, hA₁⟩ := h.exists_passMiddle_smoothing (k := k) hst hp.planar₁ hp.capsCups₁
  rw [em'] at hA
  rw [em₁'] at hA₁
  have p' := ww.symm ▸ ew' ▸ (px.append py).append pz
  have hright := comp_ne_zero_planarStages w₀ p' w₁.planar (ww.symm ▸ hE') w₁.smoothing
    (hS := towerAfter_planarWindow px py pz) (hS'' := w₁.after)
    (by simp [stagesHShift, TowerStage.hShift]) w₁.hShift_eq
    (by simp [stagesQShift, TowerStage.qShift]; omega)
    (by simp [stagesQShift, TowerStage.qShift]; omega)
    (by simp [stagesQShift, TowerStage.qShift])
    hα (extend_straight_ne_zero pn hβ hβ₁ pn hV)
  have hleft := middleSaddle_comp_ne_zero px py₁ py pz w₁ hside hA₁ hA (ew₁' ▸ hE₁')
    (ew' ▸ hE') le_rfl (h := 0) (g := g₂) (g₁ := g₁) (hx := hX) (qx := qX) (hz := hZ)
    (qz := qZ) rfl (by omega) hg₂ hα₁ (hU'0 hU)
  exact ((hU'.to_window px py py₁ pz e' hpre hl).comp hαL₁).eqUpToUnit
    (hαL.comp (hR.to_window pn hβ hβ₁ pn eS hpre hl))
    (eqUpToUnit_planarStages p'.crossings w₁.planar.crossings ⟨_, _, ww.symm ▸ hE'⟩
      ⟨_, _, w₁.smoothing⟩ (δ := 0)
      ((by simp [stagesHShift, TowerStage.hShift] : _ = _).trans w₁.hShift_eq.symm)
      (by simp [stagesQShift, TowerStage.qShift]) (by norm_num) hleft hright)

variable {W W₁ : List PlanarPiece} {hW : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ W}
  {hW₁ : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ W₁}
  {D D' Dw Dw₁ : Diagram (M.siteStrands (Function.update m i (m i + 2)) i)
    (M.siteStrands (Function.update m i (m i + 2)) i)}
  (hD : HasSmoothing k _ ((M.endWord m i a P₀ β').map
    (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) D 0)
  (hD' : HasSmoothing k _ ((M.endWord m i a P₀ β₁').map
    (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) D' 0)
  (hDw : HasSmoothing k _
    (W.map (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) Dw 0)
  (hDw₁ : HasSmoothing k _
    (W₁.map (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) Dw₁ 0)
  {g g₁ : ℤ} (hg : g - g₁ = -1)
  {V : siteStage k g hβ ⟶ siteStage k g₁ hβ₁}
  {R : h.siteArrow k q q' g hβ ⟶ h.siteArrow k q q' g₁ hβ₁}
  (hV : V ≠ 0) (hR : IsLift (2 * (M.point i).1 + 1) V R)
  {V' : siteStage k g hW ⟶ siteStage k g₁ hW₁}
  {R' : h.update.siteArrow k q q' g hW ⟶ h.update.siteArrow k q q' g₁ hW₁}
  (hV' : V' ≠ 0) (hR' : IsLift (2 * (M.point i).1 + 1) V' R')

include hD hD' hDw hDw₁ hg hV hR hV' hR'

/-- **A saddle passes a ring born.** -/
theorem IsRingBirth.eqUpToUnit_saddle (hne : D ≠ Dw₁)
    {f : h.siteArrow k q q' g hβ ⟶ h.update.siteArrow k q q' g hW}
    {f₁ : h.siteArrow k q q' g₁ hβ₁ ⟶ h.update.siteArrow k q q' g₁ hW₁}
    (hf : h.IsRingBirth hβ hp.planar hW f) (hf₁ : h.IsRingBirth hβ₁ hp.planar₁ hW₁ f₁) :
    EqUpToUnit k (R ≫ f₁) (f ≫ R') := by
  obtain ⟨B, C, hB, hC, rfl⟩ := hf
  have hf₁' : ∀ g', g₁ - 1 = g' →
      ∃ (B₁ : h.siteArrow k q q' g₁ hβ₁ ⟶ h.passArrow k h.passStart q q' g' hp.planar₁)
        (C₁ : h.passArrow k h.passEnd q q' g' hp.planar₁ ⟶ h.update.siteArrow k q q' g₁ hW₁),
      IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_siteTower q q' g₁ hβ₁)
        (h.towerAfter_passTower h.passStart hp.planar₁ q q' g') B₁ ∧
      IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_passTower h.passEnd hp.planar₁ q q' g')
        (h.update.towerAfter_siteTower q q' g₁ hW₁) C₁ ∧
      f₁ = B₁ ≫ h.wayFamily k q q' g' β₁' hp.planar₁ ≫ C₁ := by
    rintro _ rfl
    exact hf₁
  obtain ⟨B₁, C₁, hB₁, hC₁, rfl⟩ := hf₁' g (by omega)
  obtain ⟨U, hU, -⟩ := h.exists_middleClass (k := k) h.passStart hp (g := g - 1) (g₁ := g)
    (by ring)
  obtain ⟨U', hU', -⟩ := h.exists_middleClass (k := k) h.passEnd hp (g := g - 1) (g₁ := g)
    (by ring)
  obtain ⟨F, hF⟩ := h.exists_passLift h.passStart q q' hp.planar hp.planar₁ U
  obtain ⟨F', hF'⟩ := h.exists_passLift h.passEnd q q' hp.planar hp.planar₁ U'
  have e₁ := (h.eqUpToUnit_saddle_birth hE hE₁ hE' hE₁' hp (by ring) hg hV hR hB hB₁ hU hF
    ).comp_right (h.wayFamily k q q' g β₁' hp.planar₁ ≫ C₁)
  have e₂ := (((h.isNaturalPass_wayFamily k q q') hp (by ring) hU hU' hF hF').symm.comp_right
    C₁).comp_left B
  have e₃ := (h.eqUpToUnit_saddle_in hD hD' hDw hDw₁ hp hne (by ring) hg hC hV' hR' hU' hF'
    hC₁).symm.comp_left (B ≫ h.wayFamily k q q' (g - 1) β' hp.planar)
  simp only [Category.assoc] at e₁ e₂ e₃ ⊢
  exact e₁.trans (e₂.trans e₃)

/-- **A saddle passes a ring closed.** -/
theorem IsRingDeath.eqUpToUnit_saddle (hne : Dw ≠ D')
    {f : h.update.siteArrow k q q' g hW ⟶ h.siteArrow k q q' g hβ}
    {f₁ : h.update.siteArrow k q q' g₁ hW₁ ⟶ h.siteArrow k q q' g₁ hβ₁}
    (hf : h.IsRingDeath hβ hp.planar hW f) (hf₁ : h.IsRingDeath hβ₁ hp.planar₁ hW₁ f₁) :
    EqUpToUnit k (f ≫ R) (R' ≫ f₁) := by
  have hf' : ∀ g', g + 1 = g' →
      ∃ (C : h.update.siteArrow k q q' g hW ⟶ h.passArrow k h.passEnd q q' g' hp.planar)
        (P : h.passArrow k h.passStart q q' g' hp.planar ⟶ h.siteArrow k q q' g hβ),
      IsStageMove (2 * (M.point i).1) _ _ (h.update.towerAfter_siteTower q q' g hW)
        (h.towerAfter_passTower h.passEnd hp.planar q q' g') C ∧
      IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_passTower h.passStart hp.planar q q' g')
        (h.towerAfter_siteTower q q' g hβ) P ∧
      f = C ≫ inv (h.wayFamily k q q' g' β' hp.planar) ≫ P := by
    rintro _ rfl
    exact hf
  obtain ⟨C, P, hC, hP, rfl⟩ := hf' g₁ (by omega)
  obtain ⟨C₁, P₁, hC₁, hP₁, rfl⟩ := hf₁
  obtain ⟨U, hU, -⟩ := h.exists_middleClass (k := k) h.passStart hp (g := g₁) (g₁ := g₁ + 1)
    (by ring)
  obtain ⟨U', hU', -⟩ := h.exists_middleClass (k := k) h.passEnd hp (g := g₁) (g₁ := g₁ + 1)
    (by ring)
  obtain ⟨F, hF⟩ := h.exists_passLift h.passStart q q' hp.planar hp.planar₁ U
  obtain ⟨F', hF'⟩ := h.exists_passLift h.passEnd q q' hp.planar hp.planar₁ U'
  have e₁ := (h.eqUpToUnit_saddle_out hD' hD hDw₁ hDw hp hne hg (by ring) hV' hR' hC₁ hC hU'
    hF').comp_right (inv (h.wayFamily k q q' (g₁ + 1) β₁' hp.planar₁) ≫ P₁)
  have n : EqUpToUnit k (F' ≫ inv (h.wayFamily k q q' (g₁ + 1) β₁' hp.planar₁))
      (inv (h.wayFamily k q q' g₁ β' hp.planar) ≫ F) := by
    have e := (((h.isNaturalPass_wayFamily k q q') hp (by ring) hU hU' hF hF').comp_left
      (inv (h.wayFamily k q q' g₁ β' hp.planar))).comp_right
        (inv (h.wayFamily k q q' (g₁ + 1) β₁' hp.planar₁))
    simpa using e
  have e₂ := (n.comp_right P₁).comp_left C
  have e₃ := (h.eqUpToUnit_death_saddle hE hE₁ hE' hE₁' hp hg (by ring) hV hR hP hP₁ hU hF
    ).comp_left (C ≫ inv (h.wayFamily k q q' g₁ β' hp.planar))
  simp only [Category.assoc] at e₁ e₂ e₃ ⊢
  exact (e₁.trans (e₂.trans e₃)).symm

end TangleMarking.IsBandSite

end FoamCat

end
