/-
Annuli born or closed at the mark beside a word of the two bundles.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteAnnuli
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteWindows
import Canon.Lemmas.FoamCategories.Kirby.Windows.BlockTop

/-!
# Rings at a site

A ring at a site is a turnback born at the mark beside a word of the two bundles, carried round
the component by one chosen natural family, and closed into a word of the bundles with two
parallels more.  Its reverse carries the turnback back by the inverse of the same family.  The
family is one through which annuli go, so beside the straight word the rings are the annuli.
Where the words close no circle but the one born, rings are unique up to units, and they exist
where the circle is born beside the same diagram and the end is a saddle.

## Main definitions

* `FoamCat.TangleMarking.IsBandSite.wayFamily`: the chosen family round the component.
* `FoamCat.TangleMarking.IsBandSite.IsRingBirth`, `FoamCat.TangleMarking.IsBandSite.IsRingDeath`:
  the rings.

## Main results

* `FoamCat.TangleMarking.IsBandSite.exists_ringBirth`,
  `FoamCat.TangleMarking.IsBandSite.exists_ringDeath`: rings exist.
* `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_ringBirth`,
  `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_ringDeath`: they are unique up to units.
* `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_annulusBirth`,
  `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_annulusDeath`: annuli are rings.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

/-- **A local move between planar windows** whose diagrams are apart by the difference of the
shifts. -/
theorem exists_localMove_planar {k : Type} [Field k] {N b n c pos l l' : ℕ} {δ : ℤ}
    {S S' pre post B B' : List TowerStage} {hS : towerAfter N S = b} {hS' : towerAfter N S' = b}
    (eS : S = pre ++ (B ++ post)) (eS' : S' = pre ++ (B' ++ post)) (hl : pre.length = pos)
    (hlB : B.length = 3) (hlB' : B'.length = 3) (hpre : towerAfter N pre = n)
    (hpost : towerAfter c post = b) (pB : IsPlanarWord n c (stagesWord B))
    (pB' : IsPlanarWord n c (stagesWord B')) {D D' : TemperleyLiebB.Diagram n c}
    (hs : HasSmoothing k n (stagesWord B) D l) (hs' : HasSmoothing k n (stagesWord B') D' l')
    (ha : IsApart δ D l D' l') (eh : stagesHShift B = stagesHShift B')
    (eq : stagesQShift B - stagesQShift B' = δ) :
    ∃ f : towerArrow k N S hS ⟶ towerArrow k N S' hS', IsStageMove pos S S' hS hS' f := by
  have hB : towerAfter n B = c := (wordAfter_stagesWord n B).symm.trans pB.after
  have hB' : towerAfter n B' = c := (wordAfter_stagesWord n B').symm.trans pB'.after
  obtain ⟨i⟩ := exists_planarStagesIso (K := k) hB pB (.refl _ _) pB.crossings
  obtain ⟨i'⟩ := exists_planarStagesIso (K := k) hB' pB' (.refl _ _) pB'.crossings
  rw [← eh] at i'
  have ht : IsTopPair (planarObj k pB (stagesQShift B)) (planarObj k pB' (stagesQShift B')) :=
    isTopPair_planarObj hs hs' ha eq
  have hG : i.hom ≫ topClass (stagesHShift B) ht ≫ i'.inv ≠ 0 := fun e =>
    topClass_ne_zero (stagesHShift B) ht
      ((cancel_mono i'.inv).1 ((cancel_epi i.hom).1 (e.trans (by simp))))
  obtain ⟨f, hf⟩ := exists_isLift (i.hom ≫ topClass (stagesHShift B) ht ≫ i'.inv) (hS := hS)
    (hS' := hS') eS eS' hpre hpost
  exact ⟨f, hl ▸ hf.isStageMove_of_length hlB hlB' hG⟩

namespace TangleMarking.IsBandSite

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T}
  {m : Fin r → ℕ} {i : Fin r} {a P₀ : ℕ} (h : M.IsBandSite m i a P₀)

/-- The state at the start of the way. -/
theorem passStart (_ : M.IsBandSite m i a P₀) : IsPassState (M.path i).length 0 true := by
  have := M.one_lt_length_path i
  simp [IsPassState]
  omega

/-- The state at the end of the way. -/
theorem passEnd (_ : M.IsBandSite m i a P₀) :
    IsPassState (M.path i).length (M.path i).length false := by
  have := M.one_lt_length_path i
  simp [IsPassState]
  omega

include h

variable (k : Type) [Field k] (q q' : ℕ → ℤ)

/-- **The chosen family round the component**, through which annuli go. -/
def wayFamily : h.PassFamily k h.passStart h.passEnd q q' :=
  (h.exists_annulusWay q q' rfl h.passStart h.passEnd).choose

/-- It consists of isomorphisms. -/
instance isIso_wayFamily (g : ℤ) (β : List PlanarPiece)
    (hβ : IsPlanarWord h.siteWidth h.siteWidth' β) : IsIso (h.wayFamily k q q' g β hβ) :=
  (h.exists_annulusWay (k := k) q q' rfl h.passStart h.passEnd).choose_spec.1 g β hβ

/-- It is natural. -/
theorem isNaturalPass_wayFamily : h.IsNaturalPass (h.wayFamily k q q') := by
  obtain ⟨-, e, -⟩ := (h.exists_annulusWay (k := k) q q' rfl h.passStart h.passEnd).choose_spec
  exact e

/-- It passes dots. -/
theorem isDotPass_wayFamily : h.IsDotPass (h.wayFamily k q q') := by
  obtain ⟨-, -, e, -⟩ := (h.exists_annulusWay (k := k) q q' rfl h.passStart h.passEnd).choose_spec
  exact e

/-- It is made of the steps of the way. -/
theorem isWayChain_wayFamily (g : ℤ) (β : List PlanarPiece)
    (hβ : IsPlanarWord h.siteWidth h.siteWidth' β) :
    h.IsWayChain q q' (g := g) hβ (M.path i).length (h.wayFamily k q q' g β hβ) := by
  obtain ⟨-, -, -, e, -⟩ :=
    (h.exists_annulusWay (k := k) q q' rfl h.passStart h.passEnd).choose_spec
  exact e g β hβ

variable {k q q'}

/-- **A turnback born at the mark**, carried round and closed: the middle word `β'` is the one of
the state after the birth, `W` the word with two parallels more. -/
def IsRingBirth {g : ℤ} {β β' W : List PlanarPiece} (hβ : M.IsSiteWord m i P₀ β)
    (hβ' : IsPlanarWord h.siteWidth h.siteWidth' β')
    (hW : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ W)
    (f : h.siteArrow k q q' g hβ ⟶
      h.update.siteArrow k q q' g hW) : Prop :=
  ∃ (B : h.siteArrow k q q' g hβ ⟶ h.passArrow k h.passStart q q' (g - 1) hβ')
    (C : h.passArrow k h.passEnd q q' (g - 1) hβ' ⟶
      h.update.siteArrow k q q' g hW),
    IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_siteTower q q' g hβ)
      (h.towerAfter_passTower h.passStart hβ' q q' (g - 1)) B ∧
    IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_passTower h.passEnd hβ' q q' (g - 1))
      (h.update.towerAfter_siteTower q q' g hW) C ∧
    f = B ≫ h.wayFamily k q q' (g - 1) β' hβ' ≫ C

/-- **A turnback opened, carried back and closed at the mark**: the reverse of a birth. -/
def IsRingDeath {g : ℤ} {β β' W : List PlanarPiece} (hβ : M.IsSiteWord m i P₀ β)
    (hβ' : IsPlanarWord h.siteWidth h.siteWidth' β')
    (hW : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ W)
    (f : h.update.siteArrow k q q' g hW ⟶
      h.siteArrow k q q' g hβ) : Prop :=
  ∃ (C : h.update.siteArrow k q q' g hW ⟶
      h.passArrow k h.passEnd q q' (g + 1) hβ')
    (D : h.passArrow k h.passStart q q' (g + 1) hβ' ⟶ h.siteArrow k q q' g hβ),
    IsStageMove (2 * (M.point i).1) _ _
      (h.update.towerAfter_siteTower q q' g hW)
      (h.towerAfter_passTower h.passEnd hβ' q q' (g + 1)) C ∧
    IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_passTower h.passStart hβ' q q' (g + 1))
      (h.towerAfter_siteTower q q' g hβ) D ∧
    f = C ≫ inv (h.wayFamily k q q' (g + 1) β' hβ') ≫ D

/-- A word of the site and one of a state in one window of three planar stages. -/
theorem exists_cutPair {x : ℕ} {e : Bool} (hst : IsPassState (M.path i).length x e)
    (m' : Fin r → ℕ) (hν : M.reachedMultiplicity m i x = segmentBase T.layers m')
    (W : List PlanarPiece → List PlanarPiece) (q q' : ℕ → ℤ)
    (win : ∀ (g g₁ : ℤ) (β β₀ : List PlanarPiece),
      ∃ (pre post : List TowerStage) (X Z X₀ Z₀ : TowerStage),
        pre.length = 2 * (M.point i).1 ∧ X₀.word = [] ∧ Z₀.word = [] ∧ X.hShift = X₀.hShift ∧
        Z.hShift = Z₀.hShift ∧ X.qShift = X₀.qShift ∧ Z.qShift = Z₀.qShift ∧
        (X.word = [] ∨ Z.word = []) ∧
        X.word ++ β.map (PlanarPiece.move (M.siteOffset m' i P₀)) ++ Z.word =
          (W β).map (PlanarPiece.move (M.siteOffset m' i P₀)) ∧
        M.passTower m i a P₀ x e q q' g β = pre ++
          ([X, (0, g, β.map (PlanarPiece.move (M.siteOffset m' i P₀))), Z] ++ post) ∧
        M.siteTower m' i P₀ q q' g₁ β₀ = pre ++
          ([X₀, (0, g₁, β₀.map (PlanarPiece.move (M.siteOffset m' i P₀))), Z₀] ++ post))
    {g g₁ : ℤ} {β β' : List PlanarPiece} (hβ : M.IsSiteWord m' i P₀ β)
    (hβ' : IsPlanarWord h.siteWidth h.siteWidth' β') :
    ∃ (pre post B B' : List TowerStage),
      pre.length = 2 * (M.point i).1 ∧ B.length = 3 ∧ B'.length = 3 ∧
      towerAfter u.length pre = M.siteStrands m' i ∧
      towerAfter (M.siteStrands m' i) post = v.length ∧
      stagesWord B = β.map (PlanarPiece.move (M.siteOffset m' i P₀)) ∧
      stagesWord B' = (W β').map (PlanarPiece.move (M.siteOffset m' i P₀)) ∧
      IsPlanarWord (M.siteStrands m' i) (M.siteStrands m' i) (stagesWord B) ∧
      IsPlanarWord (M.siteStrands m' i) (M.siteStrands m' i) (stagesWord B') ∧
      stagesHShift B = stagesHShift B' ∧ stagesQShift B - stagesQShift B' = g - g₁ ∧
      M.siteTower m' i P₀ q q' g β = pre ++ (B ++ post) ∧
      M.passTower m i a P₀ x e q q' g₁ β' = pre ++ (B' ++ post) := by
  obtain ⟨pre, post, hX, qX, hZ, qZ, wX, wZ, hl, -, cuts⟩ :=
    h.exists_passCuts hst m' hν W q q' (fun X Z => X = [] ∨ Z = []) win
  obtain ⟨eS, -, -, -, -⟩ := cuts g β
  obtain ⟨-, eS', -, ew, c⟩ := cuts g₁ β'
  obtain ⟨px, py, pz, hpre, hpost⟩ := c hβ'
  have w₀ : stagesWord [(hX, qX, ([] : List PlanarPiece)),
      (0, g, β.map (PlanarPiece.move (M.siteOffset m' i P₀))), (hZ, qZ, [])] =
      β.map (PlanarPiece.move (M.siteOffset m' i P₀)) := by
    simp [stagesWord, TowerStage.word]
  have w₁ : stagesWord [(hX, qX, wX),
      (0, g₁, β'.map (PlanarPiece.move (M.siteOffset m' i P₀))), (hZ, qZ, wZ)] =
      (W β').map (PlanarPiece.move (M.siteOffset m' i P₀)) := by
    rw [← ew]
    simp [stagesWord, TowerStage.word]
  exact ⟨pre, post, _, _, hl, rfl, rfl, hpre, hpost, w₀, w₁, w₀.symm ▸ hβ,
    w₁.symm ▸ ew ▸ (px.append py).append pz,
    by simp [stagesHShift, TowerStage.hShift],
    by simp [stagesQShift, TowerStage.qShift], eS, eS'⟩

variable {g : ℤ} {β β' W : List PlanarPiece} {hβ : M.IsSiteWord m i P₀ β}
  {hβ' : IsPlanarWord h.siteWidth h.siteWidth' β'}
  {hW : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ W}

/-- **Two births of rings differ by a unit**, where no word closes a circle but the one born. -/
theorem eqUpToUnit_ringBirth
    (lβ : HasLoops k (M.siteStrands m i) (β.map (PlanarPiece.move (M.siteOffset m i P₀))) 0)
    (lβ' : HasLoops k (M.siteStrands m i)
      ((M.startWord m i a P₀ β').map (PlanarPiece.move (M.siteOffset m i P₀))) 1)
    (lW : HasLoops k (M.siteStrands (Function.update m i (m i + 2)) i)
      (W.map (PlanarPiece.move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) 0)
    (lW' : HasLoops k (M.siteStrands (Function.update m i (m i + 2)) i)
      ((M.endWord m i a P₀ β').map
        (PlanarPiece.move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) 0)
    {f f' : h.siteArrow k q q' g hβ ⟶ h.update.siteArrow k q q' g hW}
    (hf : h.IsRingBirth hβ hβ' hW f) (hf' : h.IsRingBirth hβ hβ' hW f') :
    EqUpToUnit k f f' := by
  obtain ⟨B₁, C₁, hB₁, hC₁, rfl⟩ := hf
  obtain ⟨B₂, C₂, hB₂, hC₂, rfl⟩ := hf'
  obtain ⟨pre, post, B, B', hl, hlB, hlB', hpre, -, w, w', p, p', eh, eq, eS, eS'⟩ :=
    h.exists_cutPair h.passStart m (M.reachedMultiplicity_start m i) (M.startWord m i a P₀) q q'
      (h.startWin q q') (g := g) (g₁ := g - 1) hβ hβ'
  obtain ⟨pre₁, post₁, E, E', hl₁, hlE, hlE', hpre₁, -, v₁, v₁', p₁, p₁', eh₁, eq₁, eT, eT'⟩ :=
    h.exists_cutPair h.passEnd _ (M.reachedMultiplicity_end m i) (M.endWord m i a P₀) q q'
      (h.endWin q q') (g := g) (g₁ := g - 1) hW hβ'
  refine (eqUpToUnit_localMoves hl hlB hlB' hpre ((wordAfter_stagesWord _ _).symm.trans p.after)
    ((wordAfter_stagesWord _ _).symm.trans p'.after) eS eS' p.crossings p'.crossings
    (w.symm ▸ lβ) (w'.symm ▸ lβ') eh (δ := 1) (by omega) (by norm_num) hB₁ hB₂).comp
      ((eqUpToUnit_localMoves hl₁ hlE' hlE hpre₁ ((wordAfter_stagesWord _ _).symm.trans p₁'.after)
        ((wordAfter_stagesWord _ _).symm.trans p₁.after) eT' eT p₁'.crossings p₁.crossings
        (v₁'.symm ▸ lW') (v₁.symm ▸ lW) eh₁.symm (δ := -1) (by omega) (by norm_num) hC₁
        hC₂).comp_left _)

/-- **Two deaths of rings differ by a unit**, where no word closes a circle but the one born. -/
theorem eqUpToUnit_ringDeath
    (lβ : HasLoops k (M.siteStrands m i) (β.map (PlanarPiece.move (M.siteOffset m i P₀))) 0)
    (lβ' : HasLoops k (M.siteStrands m i)
      ((M.startWord m i a P₀ β').map (PlanarPiece.move (M.siteOffset m i P₀))) 1)
    (lW : HasLoops k (M.siteStrands (Function.update m i (m i + 2)) i)
      (W.map (PlanarPiece.move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) 0)
    (lW' : HasLoops k (M.siteStrands (Function.update m i (m i + 2)) i)
      ((M.endWord m i a P₀ β').map
        (PlanarPiece.move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) 0)
    {f f' : h.update.siteArrow k q q' g hW ⟶ h.siteArrow k q q' g hβ}
    (hf : h.IsRingDeath hβ hβ' hW f) (hf' : h.IsRingDeath hβ hβ' hW f') :
    EqUpToUnit k f f' := by
  obtain ⟨C₁, D₁, hC₁, hD₁, rfl⟩ := hf
  obtain ⟨C₂, D₂, hC₂, hD₂, rfl⟩ := hf'
  obtain ⟨pre, post, B, B', hl, hlB, hlB', hpre, -, w, w', p, p', eh, eq, eS, eS'⟩ :=
    h.exists_cutPair h.passStart m (M.reachedMultiplicity_start m i) (M.startWord m i a P₀) q q'
      (h.startWin q q') (g := g) (g₁ := g + 1) hβ hβ'
  obtain ⟨pre₁, post₁, E, E', hl₁, hlE, hlE', hpre₁, -, v₁, v₁', p₁, p₁', eh₁, eq₁, eT, eT'⟩ :=
    h.exists_cutPair h.passEnd _ (M.reachedMultiplicity_end m i) (M.endWord m i a P₀) q q'
      (h.endWin q q') (g := g) (g₁ := g + 1) hW hβ'
  refine (eqUpToUnit_localMoves hl₁ hlE hlE' hpre₁ ((wordAfter_stagesWord _ _).symm.trans p₁.after)
    ((wordAfter_stagesWord _ _).symm.trans p₁'.after) eT eT' p₁.crossings p₁'.crossings
    (v₁.symm ▸ lW) (v₁'.symm ▸ lW') eh₁ (δ := -1) (by omega) (by norm_num) hC₁ hC₂).comp
      ((eqUpToUnit_localMoves hl hlB' hlB hpre ((wordAfter_stagesWord _ _).symm.trans p'.after)
        ((wordAfter_stagesWord _ _).symm.trans p.after) eS' eS p'.crossings p.crossings
        (w'.symm ▸ lβ') (w.symm ▸ lβ) eh.symm (δ := 1) (by omega) (by norm_num) hD₁
        hD₂).comp_left _)

variable {E : TemperleyLiebB.Diagram (M.siteStrands m i) (M.siteStrands m i)}
  {D' Dw : TemperleyLiebB.Diagram (M.siteStrands (Function.update m i (m i + 2)) i)
    (M.siteStrands (Function.update m i (m i + 2)) i)}
  (hE : HasSmoothing k _ (β.map (PlanarPiece.move (M.siteOffset m i P₀))) E 0)
  (hE' : HasSmoothing k _
    ((M.startWord m i a P₀ β').map (PlanarPiece.move (M.siteOffset m i P₀))) E 1)
  (hDw : HasSmoothing k _
    (W.map (PlanarPiece.move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) Dw 0)
  (hD' : HasSmoothing k _ ((M.endWord m i a P₀ β').map
    (PlanarPiece.move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) D' 0)
  (ha : IsApart (-1) D' 0 Dw 0)

include hE hE' hDw hD' ha

/-- **Births of rings exist** where the circle is born beside the same diagram and the end is a
saddle. -/
theorem exists_ringBirth :
    ∃ f : h.siteArrow k q q' g hβ ⟶ h.update.siteArrow k q q' g hW,
      h.IsRingBirth hβ hβ' hW f := by
  obtain ⟨pre, post, B, B', hl, hlB, hlB', hpre, hpost, w, w', p, p', eh, eq, eS, eS'⟩ :=
    h.exists_cutPair h.passStart m (M.reachedMultiplicity_start m i) (M.startWord m i a P₀) q q'
      (h.startWin q q') (g := g) (g₁ := g - 1) hβ hβ'
  obtain ⟨pre₁, post₁, S, S', hl₁, hlS, hlS', hpre₁, hpost₁, v₁, v₁', p₁, p₁', eh₁, eq₁, eT,
    eT'⟩ :=
    h.exists_cutPair h.passEnd _ (M.reachedMultiplicity_end m i) (M.endWord m i a P₀) q q'
      (h.endWin q q') (g := g) (g₁ := g - 1) hW hβ'
  obtain ⟨F, hF⟩ := exists_localMove_planar (hS := h.towerAfter_siteTower q q' g hβ)
    (hS' := h.towerAfter_passTower h.passStart hβ' q q' (g - 1)) eS eS' hl hlB hlB' hpre hpost
    p p' (w.symm ▸ hE) (w'.symm ▸ hE') (isApart_birth E 0 1) eh (by push_cast; omega)
  obtain ⟨C, hC⟩ := exists_localMove_planar
    (hS := h.towerAfter_passTower h.passEnd hβ' q q' (g - 1))
    (hS' := h.update.towerAfter_siteTower q q' g hW) eT' eT hl₁ hlS' hlS hpre₁ hpost₁
    p₁' p₁ (v₁'.symm ▸ hD') (v₁.symm ▸ hDw) ha eh₁.symm (by omega)
  exact ⟨_, F, C, hF, hC, rfl⟩

/-- **Deaths of rings exist** likewise. -/
theorem exists_ringDeath :
    ∃ f : h.update.siteArrow k q q' g hW ⟶ h.siteArrow k q q' g hβ,
      h.IsRingDeath hβ hβ' hW f := by
  obtain ⟨pre, post, B, B', hl, hlB, hlB', hpre, hpost, w, w', p, p', eh, eq, eS, eS'⟩ :=
    h.exists_cutPair h.passStart m (M.reachedMultiplicity_start m i) (M.startWord m i a P₀) q q'
      (h.startWin q q') (g := g) (g₁ := g + 1) hβ hβ'
  obtain ⟨pre₁, post₁, S, S', hl₁, hlS, hlS', hpre₁, hpost₁, v₁, v₁', p₁, p₁', eh₁, eq₁, eT,
    eT'⟩ :=
    h.exists_cutPair h.passEnd _ (M.reachedMultiplicity_end m i) (M.endWord m i a P₀) q q'
      (h.endWin q q') (g := g) (g₁ := g + 1) hW hβ'
  obtain ⟨D, hD⟩ := exists_localMove_planar
    (hS := h.towerAfter_passTower h.passStart hβ' q q' (g + 1))
    (hS' := h.towerAfter_siteTower q q' g hβ) eS' eS hl hlB' hlB hpre hpost
    p' p (w'.symm ▸ hE') (w.symm ▸ hE) (isApart_birth E 1 0) eh.symm (by push_cast; omega)
  obtain ⟨C, hC⟩ := exists_localMove_planar
    (hS := h.update.towerAfter_siteTower q q' g hW)
    (hS' := h.towerAfter_passTower h.passEnd hβ' q q' (g + 1)) eT eT' hl₁ hlS hlS' hpre₁ hpost₁
    p₁ p₁' (v₁.symm ▸ hDw) (v₁'.symm ▸ hD') ha.symm eh₁ (by omega)
  exact ⟨_, C, D, hC, hD, rfl⟩

omit hE hE' hDw hD' ha

/-- **An annulus born is a ring** beside the straight word, with the colours read at the cut. -/
theorem eqUpToUnit_annulusBirth {t : Fin r → ℤ} (hs : M.IsCutShift i t q q' g)
    {hX : towerAfter u.length (M.colourTower t m) = v.length}
    {hY : towerAfter u.length
      (M.colourTower t (Function.update m i (m i + 2))) = v.length}
    {hn : M.IsSiteWord m i P₀ []} {hn' : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ []}
    {θ : towerArrow k u.length _ hX ⟶ h.siteArrow k q q' g hn}
    {θ' : towerArrow k u.length _ hY ⟶ h.update.siteArrow k q q' g hn'}
    (hθ : IsWindowIso (2 * (M.point i).1) 1 3 θ) (hθ' : IsWindowIso (2 * (M.point i).1) 1 3 θ')
    {f : towerArrow k u.length _ hX ⟶ towerArrow k u.length _ hY}
    (hf : IsBirthMovie M t t m (Function.update m i (m i + 2)) i a hX hY f)
    {R : h.siteArrow k q q' g hn ⟶ h.update.siteArrow k q q' g hn'}
    (hR : h.IsRingBirth hn h.planar_ringWord_nil hn' R) :
    EqUpToUnit k (f ≫ θ') (θ ≫ R) := by
  obtain ⟨B, C, hB, hC, rfl⟩ := hR
  exact (((h.exists_annulusWay (k := k) q q' rfl h.passStart h.passEnd).choose_spec.2.2.2.2 t g hs
    h.planar_ringWord_nil hθ hθ').1 hf hB hC)

/-- **An annulus dying is a ring** beside the straight word, with the colours read at the cut. -/
theorem eqUpToUnit_annulusDeath {t : Fin r → ℤ} (hs : M.IsCutShift i t q q' g)
    {hX : towerAfter u.length (M.colourTower t m) = v.length}
    {hY : towerAfter u.length
      (M.colourTower t (Function.update m i (m i + 2))) = v.length}
    {hn : M.IsSiteWord m i P₀ []} {hn' : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ []}
    {θ : towerArrow k u.length _ hX ⟶ h.siteArrow k q q' g hn}
    {θ' : towerArrow k u.length _ hY ⟶ h.update.siteArrow k q q' g hn'}
    (hθ : IsWindowIso (2 * (M.point i).1) 1 3 θ) (hθ' : IsWindowIso (2 * (M.point i).1) 1 3 θ')
    {f : towerArrow k u.length _ hY ⟶ towerArrow k u.length _ hX}
    (hf : IsDeathMovie M t t (Function.update m i (m i + 2)) m i a hY hX f)
    {R : h.update.siteArrow k q q' g hn' ⟶ h.siteArrow k q q' g hn}
    (hR : h.IsRingDeath hn h.planar_ringWord_nil hn' R) :
    EqUpToUnit k (f ≫ θ) (θ' ≫ R) := by
  obtain ⟨C, D, hC, hD, rfl⟩ := hR
  exact (((h.exists_annulusWay (k := k) q q' rfl h.passStart h.passEnd).choose_spec.2.2.2.2 t g hs
    h.planar_ringWord_nil hθ hθ').2 hf hC hD _
      (IsIso.hom_inv_id (h.wayFamily k q q' (g + 1) _ h.planar_ringWord_nil)))

end TangleMarking.IsBandSite

end FoamCat

end
