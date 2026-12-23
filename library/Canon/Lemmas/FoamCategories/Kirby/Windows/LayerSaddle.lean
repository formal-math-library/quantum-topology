/-
Saddles beside a layer.
-/
import Canon.Lemmas.FoamCategories.Kirby.Planar.StageBeside
import Canon.Lemmas.FoamCategories.Kirby.Windows.Exchange
import Canon.Lemmas.FoamCategories.Kirby.Windows.TurnMark

/-!
# Saddles beside a layer

The move of one level of a cable, seen in the three stages around a neighbouring layer with
straight strands at the other level, does not vanish: a cabled crossing is invertible, and nested
turnbacks close no circle with the words of the level.

## Main results

* `FoamCat.topClass_whiskerRight_balanced_ne_zero`,
  `FoamCat.whiskerLeft_balanced_topClass_ne_zero`: classes beside crossings or planar words.
* `FoamCat.IsTopMove.exists_window_below`, `FoamCat.IsTopMove.exists_window_above`: moves as
  maps of three stages.
* `FoamCat.IsTopMove.exists_layerWindow`: the move of a level of a cable beside a layer.
-/

open CategoryTheory Limits BarNatan Bicategory Diagram.Layered

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n m e c b pos : ℕ}

/-- Straight strands above change nothing about vanishing. -/
theorem whiskerRight_straight_above_ne_zero {P P' : (⟨n⟩ : TangleBicat k) ⟶ ⟨m⟩} {g : P ⟶ P'}
    {y : TowerStage} {h q : ℤ} (hy : towerAfter m [y] = c)
    (hyz : towerAfter m [y, (h, q, [])] = c) (hg : g ▷ towerArrow k m [y] hy ≠ 0) :
    g ▷ towerArrow k m [y, (h, q, [])] hyz ≠ 0 := by
  intro H
  replace H : g ▷ (towerArrow k m [y] hy ≫ towerArrow k c [(h, q, [])] rfl) = 0 := by
    rw [towerArrow_pair y (h, q, []) hy rfl hyz]
    exact H
  rw [whiskerRight_comp] at H
  simp only [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero] at H
  exact hg ((bijective_strands_whiskerRight (k := k) h q _ _).1
    (H.trans (TangleBicat.zero_whiskerRight _).symm))

/-- Straight strands below change nothing about vanishing. -/
theorem whiskerLeft_straight_below_ne_zero {P P' : (⟨m⟩ : TangleBicat k) ⟶ ⟨c⟩} {g : P ⟶ P'}
    {y : TowerStage} {h q : ℤ} (hy : towerAfter n [y] = m)
    (hxy : towerAfter n [(h, q, []), y] = m) (hg : towerArrow k n [y] hy ◁ g ≠ 0) :
    towerArrow k n [(h, q, []), y] hxy ◁ g ≠ 0 := by
  intro H
  rw [← towerArrow_pair (k := k) (h, q, []) y rfl hy hxy, comp_whiskerLeft] at H
  simp only [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero] at H
  exact hg ((bijective_strands_whiskerLeft (k := k) h q _ _).1
    (H.trans (TangleBicat.whiskerLeft_zero _).symm))

variable [Nontrivial k] {w w' Y : List PlanarPiece} {hh q q' : ℤ}

/-- **A class below crossings, or below a planar word without circles, is not zero.** -/
theorem topClass_whiskerRight_balanced_ne_zero {hw : IsPlanarWord n m w}
    {hw' : IsPlanarWord n m w'} (ht : IsTopPair (planarObj k hw q) (planarObj k hw' q'))
    (hy : towerAfter m [TowerStage.balanced Y] = c) (hq : -1 ≤ q - q')
    (hY : IsCrossingWord m Y ∨ IsPlanarWord m c Y ∧ IsCapsCups n (w ++ Y) ∧
      IsCapsCups n (w' ++ Y)) :
    topClass hh ht ▷ towerArrow k m [TowerStage.balanced Y] hy ≠ 0 := by
  intro H
  rcases hY with hC | ⟨hp, hs, hs'⟩
  · obtain rfl : m = c := hC.wordAfter_eq.symm.trans hy
    obtain ⟨C', ⟨e₁⟩, ⟨e₂⟩⟩ := exists_inverse_balancedStage (k := k) hC
    exact topClass_ne_zero hh ht ((bijective_whiskerRight _ C' e₂ e₁).1
      (H.trans (TangleBicat.zero_whiskerRight _).symm))
  · obtain ⟨c₁, D, hD⟩ := hs.exists_hasSmoothing k
    obtain ⟨c₂, D', hD'⟩ := hs'.exists_hasSmoothing k
    obtain rfl : c = c₁ := by rw [← hD.wordAfter_eq, wordAfter_append, hw.after, hp.after]
    obtain rfl : c = c₂ := by rw [← hD'.wordAfter_eq, wordAfter_append, hw'.after, hp.after]
    exact topClass_whiskerRight_ne_zero hp hh _ ht hD hD' hq H

/-- **A class above crossings, or above a planar word without circles, is not zero.** -/
theorem whiskerLeft_balanced_topClass_ne_zero {hw : IsPlanarWord m c w}
    {hw' : IsPlanarWord m c w'} (ht : IsTopPair (planarObj k hw q) (planarObj k hw' q'))
    (hy : towerAfter n [TowerStage.balanced Y] = m) (hq : -1 ≤ q - q')
    (hY : IsCrossingWord n Y ∨ IsPlanarWord n m Y ∧ IsCapsCups n (Y ++ w) ∧
      IsCapsCups n (Y ++ w')) :
    towerArrow k n [TowerStage.balanced Y] hy ◁ topClass hh ht ≠ 0 := by
  intro H
  rcases hY with hC | ⟨hp, hs, hs'⟩
  · obtain rfl : n = m := hC.wordAfter_eq.symm.trans hy
    obtain ⟨C', ⟨e₁⟩, ⟨e₂⟩⟩ := exists_inverse_balancedStage (k := k) hC
    exact topClass_ne_zero hh ht ((bijective_whiskerLeft _ C' e₁ e₂).1
      (H.trans (TangleBicat.whiskerLeft_zero _).symm))
  · obtain ⟨c₁, D, hD⟩ := hs.exists_hasSmoothing k
    obtain ⟨c₂, D', hD'⟩ := hs'.exists_hasSmoothing k
    obtain rfl : c = c₁ := by rw [← hD.wordAfter_eq, wordAfter_append, hp.after, hw.after]
    obtain rfl : c = c₂ := by rw [← hD'.wordAfter_eq, wordAfter_append, hp.after, hw'.after]
    exact whiskerLeft_topClass_ne_zero hp hh _ ht hD hD' hq H

variable {S S' pre post : List TowerStage} {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
  {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}

omit [Nontrivial k] in
/-- **A move seen with the two stages above it.** -/
theorem IsTopMove.exists_window_below {y z : TowerStage} (hf : IsTopMove pos f)
    (hl : pre.length = pos) (hm : towerAfter n pre = m) (hp : IsPlanarWord m e w)
    (hp' : IsPlanarWord m e w') (hyz : towerAfter e [y, z] = c)
    (eS : S = pre ++ ([(hh, q, w), y, z] ++ post))
    (eS' : S' = pre ++ ([(hh, q', w'), y, z] ++ post))
    (hpost : towerAfter c post = b)
    (hne : ∀ ht : IsTopPair (planarObj k hp q) (planarObj k hp' q'),
      topClass hh ht ▷ towerArrow k e [y, z] hyz ≠ 0) :
    ∃ (hB : towerAfter m [(hh, q, w), y, z] = c) (hB' : towerAfter m [(hh, q', w'), y, z] = c)
      (Γ : towerArrow k m _ hB ⟶ towerArrow k m _ hB'), Γ ≠ 0 ∧ IsLift pos Γ f := by
  obtain ⟨ht, hl'⟩ := hf.exists_isLift hl hm (post := [y, z] ++ post) (by simpa using eS)
    (post' := [y, z] ++ post) (by simpa using eS') hp hp'
  have hB : towerAfter m [(hh, q, w), y, z] = c :=
    towerAfter_window (B := [(hh, q, w)]) hp.after hyz
  have hB' : towerAfter m [(hh, q', w'), y, z] = c :=
    towerAfter_window (B := [(hh, q', w')]) hp'.after hyz
  let Γ : towerArrow k m _ hB ⟶ towerArrow k m _ hB' :=
    extendAbove (B := [(hh, q, w)]) (B' := [(hh, q', w')]) [y, z] hp.after hp'.after hyz hB hB'
      (topClass hh ht)
  refine ⟨hB, hB', Γ, fun H => hne ht ?_, ?_⟩
  · simp only [Γ, extendAbove, Preadditive.IsIso.comp_left_eq_zero,
      Preadditive.IsIso.comp_right_eq_zero] at H
    exact H
  · obtain ⟨f', hf'⟩ := FoamCat.exists_isLift (hS := hS) (hS' := hS') Γ eS eS' hm hpost
    have h₁ := (hl ▸ hf').of_extendAbove (B := [(hh, q, w)]) (B' := [(hh, q', w')])
      (hB := hp.after) (hB' := hp'.after) (g := topClass hh ht) hyz rfl rfl (by simp [Γ])
    rw [hl'.eq h₁]
    exact hl ▸ hf'

omit [Nontrivial k] in
/-- **A move seen with the two stages below it.** -/
theorem IsTopMove.exists_window_above {x y : TowerStage} (hf : IsTopMove (pos + 2) f)
    (hl : pre.length = pos) (hm : towerAfter n pre = m) (hxy : towerAfter m [x, y] = e)
    (hp : IsPlanarWord e c w) (hp' : IsPlanarWord e c w')
    (eS : S = pre ++ ([x, y, (hh, q, w)] ++ post))
    (eS' : S' = pre ++ ([x, y, (hh, q', w')] ++ post))
    (hpost : towerAfter c post = b)
    (hne : ∀ ht : IsTopPair (planarObj k hp q) (planarObj k hp' q'),
      towerArrow k m [x, y] hxy ◁ topClass hh ht ≠ 0) :
    ∃ (hB : towerAfter m [x, y, (hh, q, w)] = c) (hB' : towerAfter m [x, y, (hh, q', w')] = c)
      (Γ : towerArrow k m _ hB ⟶ towerArrow k m _ hB'), Γ ≠ 0 ∧ IsLift pos Γ f := by
  obtain ⟨ht, hl'⟩ := hf.exists_isLift (pre := pre ++ [x, y]) (by simp [hl])
    (towerAfter_window hm hxy) (post := post) (by simpa using eS) (post' := post)
    (by simpa using eS') hp hp'
  have hB : towerAfter m [x, y, (hh, q, w)] = c := towerAfter_window (B := [x, y]) hxy hp.after
  have hB' : towerAfter m [x, y, (hh, q', w')] = c :=
    towerAfter_window (B := [x, y]) hxy hp'.after
  let Γ : towerArrow k m _ hB ⟶ towerArrow k m _ hB' :=
    extendBelow (B := [(hh, q, w)]) (B' := [(hh, q', w')]) [x, y] hxy hp.after hp'.after hB hB'
      (topClass hh ht)
  refine ⟨hB, hB', Γ, fun H => hne ht ?_, ?_⟩
  · simp only [Γ, extendBelow, Preadditive.IsIso.comp_left_eq_zero,
      Preadditive.IsIso.comp_right_eq_zero] at H
    exact H
  · obtain ⟨f', hf'⟩ := FoamCat.exists_isLift (hS := hS) (hS' := hS') Γ eS eS' hm hpost
    have h₁ := (hl ▸ hf').of_extendBelow (P := [x, y]) hxy (B := [(hh, q, w)])
      (B' := [(hh, q', w')]) (hB := hp.after) (hB' := hp'.after) (g := topClass hh ht) rfl rfl
      (by simp [Γ])
    rw [hl'.eq h₁]
    exact hl ▸ hf'

variable {r j lev : ℕ} {u v : List Bool} {ls : List (TangleLayer r)} {l : TangleLayer r}

/-- Words side by side that are all empty give the empty word. -/
theorem sideWord_eq_nil_of_forall : ∀ {L : List (ℕ × List PlanarPiece)},
    (∀ p ∈ L, p.2 = []) → sideWord L = []
  | [], _ => rfl
  | (a, x) :: L, h => by
    obtain rfl : x = [] := h (a, x) List.mem_cons_self
    rw [sideWord, sideWord_eq_nil_of_forall fun p hp => h p (List.mem_cons_of_mem _ hp)]
    rfl

/-- A level without words is straight. -/
theorem sideWord_configPieces_eq_nil {base : Option (Fin r) → ℕ} {ν : ℕ × ℕ → ℕ}
    {W : ℕ × ℕ → List PlanarPiece} (hW : ∀ P, W (j, P) = []) :
    sideWord (configPieces u ls base ν W j) = [] := by
  refine sideWord_eq_nil_of_forall fun p hp => ?_
  obtain ⟨P, hP⟩ := List.mem_iff_getElem?.1 hp
  simp only [configPieces, getElem?_levelPieces, hW, Option.bind_eq_some_iff,
    Option.map_eq_some_iff] at hP
  obtain ⟨x, -, A, -, B, -, rfl⟩ := hP
  cases hx : x.2 <;> simp [pointPiece, turnWord]

variable {T : FramedTangle r u v} {ms : Fin r → ℕ} {W : ℕ × ℕ → List PlanarPiece}
  (h : IsConfig u T.layers (cableBase ms) (segmentBase T.layers ms) W)
  (hl : T.layers[j]? = some l)

include h hl

/-- The strands through a cabled layer between two levels. -/
theorem towerAfter_cableLayerStage :
    towerAfter (aboveMultiplicities u T.layers (cableBase ms) (segmentBase T.layers ms) j).sum
      [(layerStage (segmentBase T.layers ms)) l j] = (belowMultiplicities u T.layers (cableBase ms)
      (segmentBase T.layers ms) (j + 1)).sum := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hl
  have e := wordAfter_cableLayer (fun t => ((layerSegments T.layers[j] j)[t]?).elim [] fun σ =>
    parallelStrands (segmentBase T.layers ms (j, t)) σ.strand) T.layers[j]
  rw [map_length_layerParallels (map_bottomSlots _ j),
    map_length_layerParallels (map_topSlots _ j), ← (h.isState.layerSides hj).tops_eq,
    ← (h.isState.layerSides hj).bottoms_eq, h.isState.bottoms_eq (j + 1) hj,
    h.isState.tops_eq j hj.le] at e
  exact e

/-- **The layer of a cable beside levels without circles**: it is a word of crossings, or a
planar word with which the two levels close no circle. -/
theorem layerStage_crossing_or_planar
    (hfree : ∀ p ∈ layerThrough l ((configPieces u T.layers (cableBase ms) (segmentBase T.layers
      ms)) W j) ((configPieces u T.layers (cableBase ms) (segmentBase T.layers ms)) W (j + 1)),
      IsCapsCups p.1 p.2) :
    IsCrossingWord (aboveMultiplicities u T.layers (cableBase ms) (segmentBase T.layers ms) j).sum
      ((layerStage (segmentBase T.layers ms)) l j).word ∨
      IsPlanarWord (aboveMultiplicities u T.layers (cableBase ms) (segmentBase T.layers ms) j).sum
        (belowMultiplicities u T.layers (cableBase ms) (segmentBase T.layers ms) (j + 1)).sum
        ((layerStage (segmentBase T.layers ms)) l j).word ∧
      IsCapsCups (belowMultiplicities u T.layers (cableBase ms) (segmentBase T.layers ms) j).sum
        (sideWord ((configPieces u T.layers (cableBase ms) (segmentBase T.layers ms)) W j) ++
        ((layerStage (segmentBase T.layers ms)) l j).word ++
        sideWord ((configPieces u T.layers (cableBase ms) (segmentBase T.layers ms)) W (j + 1))) :=
          by
  have hy := towerAfter_cableLayerStage h hl
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hl
  have hsides := h.isState.layerSides hj
  have he : ∀ t < segmentCount T.layers[j], (((layerSegments T.layers[j] j)[t]?).elim [] fun σ =>
      parallelStrands (segmentBase T.layers ms (j, t)) σ.strand).length =
        segmentBase T.layers ms (j, t) := fun t ht =>
    length_layerParallels (μ := segmentBase T.layers ms) (segmentCount_eq T.layers[j] j ▸ ht)
  obtain ⟨hmv, hS, hN⟩ := wordMove_layerNormal hsides he
  obtain ⟨hcc, -⟩ := normalPieces_spec (l := T.layers[j]) (by simp [layerThrough]) hfree hS
  have hfit := (fits_sideWord (isSide_normalPieces (l := T.layers[j]) hS)).1
  rw [hN] at hcc
  rw [show (sideBottoms (normalPieces T.layers[j] _)).sum = _ from hN] at hfit
  rw [h.isState.bottoms_eq j hj.le] at hmv hcc hfit
  have hA := fits_sideWord (h.isState.fits j hj.le)
  rw [h.isState.bottoms_eq j hj.le, h.isState.tops_eq j hj.le] at hA
  have planar : wordCrossings ((layerStage (segmentBase T.layers ms)) T.layers[j] j).word = 0 →
      normalCrossings T.layers[j]
        (layerThrough T.layers[j] ((configPieces u T.layers (cableBase ms) (segmentBase T.layers
          ms)) W j) ((configPieces u T.layers (cableBase ms) (segmentBase T.layers ms)) W (j + 1)))
          = [] →
      IsPlanarWord _ _ ((layerStage (segmentBase T.layers ms)) T.layers[j] j).word ∧ IsCapsCups _ _
        := fun h0 hnil => by
    simp only [layerNormal, hnil, List.append_nil] at hmv
    have hcr : wordCrossings (sideWord ((configPieces u T.layers (cableBase ms) (segmentBase
      T.layers ms)) W j) ++
        ((layerStage (segmentBase T.layers ms)) T.layers[j] j).word ++ sideWord ((configPieces u
          T.layers (cableBase ms) (segmentBase T.layers ms)) W (j + 1))) = 0 := by
      simp [wordCrossings_sideWord hsides.planar_below, h0,
        wordCrossings_sideWord hsides.planar_above]
    have hf : Fits _ _ := hmv.fits_iff.2 hfit
    obtain ⟨-, hf₂⟩ := fits_append.1 (fits_append.1 hf).1
    rw [hA.2] at hf₂
    exact ⟨⟨hf₂, h0, hy⟩, hcc.of_move hmv hcr⟩
  rcases hlj : T.layers[j] with ⟨pw, (x | x | x | ⟨x, y, o⟩), qw⟩
  · exact x.elim
  · rw [hlj] at planar
    exact Or.inr (planar (by
      simp [layerStage, TowerStage.balanced, TowerStage.word, map_ofLayer_cableLayer_cap,
        wordCrossings_of_caps, nestedCaps_eq]) rfl)
  · rw [hlj] at planar
    exact Or.inr (planar (by
      simp [layerStage, TowerStage.balanced, TowerStage.word, map_ofLayer_cableLayer_cup,
        wordCrossings_of_cups, nestedCups_eq]) rfl)
  · refine Or.inl (isCrossingWord_layerStage (β := cableBase ms) rfl
      (fun t σ hσ => by simp [segmentBase, segmentAt, hl, hlj, hσ]) ?_)
    rw [← hlj, ← (levelWord_eq T.isPath).1 j _ hl, ← TangleMarking.aboveMultiplicities_colours ms]

variable {W' : ℕ × ℕ → List PlanarPiece}
  (h' : IsConfig u T.layers (cableBase ms) (segmentBase T.layers ms) W')

include h'

/-- **The move of a level of a cable beside a layer** is the lift of a map of the three stages
that is not zero, when the other level is straight and neither state closes a circle. -/
theorem IsTopMove.exists_layerWindow (hlev : lev = j ∨ lev = j + 1)
    (hW : ∀ Q : ℕ × ℕ, Q.1 ≠ lev → W Q = []) (hW' : ∀ Q : ℕ × ℕ, Q.1 ≠ lev → W' Q = [])
    (hfree : ∀ p ∈ layerThrough l ((configPieces u T.layers (cableBase ms) (segmentBase T.layers
      ms)) W j) ((configPieces u T.layers (cableBase ms) (segmentBase T.layers ms)) W (j + 1)),
      IsCapsCups p.1 p.2)
    (hfree' : ∀ p ∈ layerThrough l ((configPieces u T.layers (cableBase ms) (segmentBase T.layers
      ms)) W' j) ((configPieces u T.layers (cableBase ms) (segmentBase T.layers ms)) W' (j + 1)),
      IsCapsCups p.1 p.2)
    {qa qb : ℕ → ℤ} (hq : ∀ i, i ≠ lev → qa i = qb i) (hlow : -1 ≤ qa lev - qb lev)
    {h₁ : towerAfter u.length
      (stateTower T.layers (cableBase ms) (segmentBase T.layers ms) ((configPieces u T.layers
        (cableBase ms) (segmentBase T.layers ms)) W) qa) = b}
    {h₂ : towerAfter u.length
      (stateTower T.layers (cableBase ms) (segmentBase T.layers ms) ((configPieces u T.layers
        (cableBase ms) (segmentBase T.layers ms)) W') qb) = b}
    {F : towerArrow k u.length _ h₁ ⟶ towerArrow k u.length _ h₂}
    (hF : IsTopMove (2 * lev) F) :
    ∃ (d : ℕ) (hb : towerAfter (belowMultiplicities u T.layers (cableBase ms) (segmentBase T.layers
      ms) j).sum
        (configBlock u T.layers (cableBase ms) (segmentBase T.layers ms) W qa l j) = d)
      (hb' : towerAfter (belowMultiplicities u T.layers (cableBase ms) (segmentBase T.layers ms)
        j).sum
        (configBlock u T.layers (cableBase ms) (segmentBase T.layers ms) W' qb l j) = d)
      (Γ : towerArrow k _ _ hb ⟶ towerArrow k _ _ hb'), Γ ≠ 0 ∧ IsLift (2 * j) Γ F := by
  have hy := towerAfter_cableLayerStage h hl
  have c₁ := layerStage_crossing_or_planar h hl hfree
  have c₂ := layerStage_crossing_or_planar h' hl hfree'
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hl
  set μ := segmentBase T.layers ms
  set P := configPieces u T.layers (cableBase ms) μ W
  set P' := configPieces u T.layers (cableBase ms) μ W'
  obtain ⟨pre, post, hlen, hpre, eS, eS'⟩ := stateTower_surgery_layer (base := cableBase ms)
    (μ := μ) (μ' := μ) (P := P) (P' := P') (q := qa) (q' := qb) hj
    (fun i h₁ h₂ => configPieces_congr (fun p => by
      rw [hW (i, p) (by simp; omega), hW' (i, p) (by simp; omega)]) fun _ _ _ => rfl)
    (fun i h₁ h₂ => hq i (by omega)) fun _ _ _ => rfl
  have hm : towerAfter u.length pre = (belowMultiplicities u T.layers (cableBase ms) (segmentBase
    T.layers ms) j).sum := by
    rw [hpre, towerAfter_stateLevels h.isState rfl hj.le, h.isState.bottoms_eq j hj.le]
  have plan : ∀ {V : ℕ × ℕ → List PlanarPiece}, IsConfig u T.layers (cableBase ms) μ V →
      ∀ i ≤ T.layers.length,
        IsPlanarWord (belowMultiplicities u T.layers (cableBase ms) (segmentBase T.layers ms) i).sum
          (aboveMultiplicities u T.layers (cableBase ms) (segmentBase T.layers ms) i).sum (sideWord
          ((configPieces u T.layers (cableBase ms) (segmentBase T.layers ms)) V i)) := by
    intro V hV i hi
    obtain ⟨s, s₁, s₂, cr⟩ := (hV i hi).spec
    obtain ⟨f, f'⟩ := fits_sideWord s
    rw [s₁, s₂] at f'
    rw [s₁] at f
    exact ⟨f, wordCrossings_sideWord cr, f'⟩
  let flat : ℕ → TowerStage := fun i => (junctionBalance T.layers (cableBase ms) i,
    junctionBalance T.layers (cableBase ms) i + qa i, [])
  have straight : ∀ {V : ℕ × ℕ → List PlanarPiece} (s : ℕ → ℤ),
      (∀ Q : ℕ × ℕ, Q.1 ≠ lev → V Q = []) → ∀ i, i ≠ lev → s i = qa i →
      stateStage T.layers (cableBase ms) ((configPieces u T.layers (cableBase ms) (segmentBase
        T.layers ms)) V) s i = flat i := by
    intro V s hV i hi hs
    simp only [flat, stateStage, sideWord_configPieces_eq_nil fun p => hV (i, p) hi, hs]
  have e1 : ∀ i, i ≠ lev → qb i = qa i := fun i hi => (hq i hi).symm
  rcases hlev with el | el <;> subst lev
  · -- the level below the layer
    rw [straight qa hW (j + 1) (by omega) rfl] at eS
    rw [straight qb hW' (j + 1) (by omega) (e1 _ (by omega))] at eS'
    have hz := (plan h (j + 1) hj).after
    rw [sideWord_configPieces_eq_nil fun p => hW (j + 1, p) (by simp)] at hz c₁
    rw [sideWord_configPieces_eq_nil fun p => hW' (j + 1, p) (by simp)] at c₂
    simp only [List.append_nil] at c₁ c₂
    have hyz := towerAfter_window (B := [layerStage μ T.layers[j] j]) hy
      (post := [flat (j + 1)]) hz
    have hpost : towerAfter (aboveMultiplicities u T.layers (cableBase ms) (segmentBase T.layers ms)
      (j + 1)).sum post = b := by
      rw [eS, towerAfter_append, hm] at h₁
      rw [← towerAfter_window (B := [stateStage T.layers (cableBase ms) P qa j])
        (plan h j hj.le).after hyz]
      exact (towerAfter_append _ _ _).symm.trans h₁
    obtain ⟨hB, hB', Γ, hΓ, hlift⟩ := hF.exists_window_below hlen hm (plan h j hj.le)
      (plan h' j hj.le) hyz eS eS' hpost fun ht =>
        whiskerRight_straight_above_ne_zero (hz ▸ hy) hyz
          (topClass_whiskerRight_balanced_ne_zero ht (hz ▸ hy) (by omega) (by
            rw [← hz]
            rcases c₁ with hc | ⟨hc, hs⟩
            · exact Or.inl hc
            · rcases c₂ with hc' | ⟨-, hs'⟩
              · exact Or.inl hc'
              · exact Or.inr ⟨hc, hs, hs'⟩))
    refine ⟨(aboveMultiplicities u T.layers (cableBase ms) (segmentBase T.layers ms) (j + 1)).sum,
      ?_⟩
    have eb : ∀ {V : ℕ × ℕ → List PlanarPiece} (s : ℕ → ℤ),
        (∀ Q : ℕ × ℕ, Q.1 ≠ j → V Q = []) → s (j + 1) = qa (j + 1) →
        configBlock u T.layers (cableBase ms) μ V s T.layers[j] j =
          [stateStage T.layers (cableBase ms) ((configPieces u T.layers (cableBase ms) (segmentBase
            T.layers ms)) V) s j, layerStage μ T.layers[j] j,
            flat (j + 1)] := fun s hV hs => by
      rw [configBlock, straight s hV (j + 1) (by omega) hs]
    rw [eb qa hW rfl, eb qb hW' (e1 _ (by omega))]
    exact ⟨hB, hB', Γ, hΓ, hlift⟩
  · -- the level above the layer
    rw [straight qa hW j (by omega) rfl] at eS
    rw [straight qb hW' j (by omega) (e1 _ (by omega))] at eS'
    have hxj := (plan h j hj.le).after
    rw [sideWord_configPieces_eq_nil fun p => hW (j, p) (by simp)] at hxj c₁
    rw [sideWord_configPieces_eq_nil fun p => hW' (j, p) (by simp)] at c₂
    simp only [List.nil_append] at c₁ c₂
    simp only [wordAfter] at hxj
    have hxy := towerAfter_window (B := [flat j]) hxj (post := [layerStage μ T.layers[j] j]) hy
    have hpost : towerAfter (aboveMultiplicities u T.layers (cableBase ms) (segmentBase T.layers ms)
      (j + 1)).sum post = b := by
      rw [eS, towerAfter_append, hm] at h₁
      rw [← towerAfter_window (post := [stateStage T.layers (cableBase ms) P qa (j + 1)]) hxy
        (plan h (j + 1) hj).after]
      exact (towerAfter_append _ _ _).symm.trans h₁
    have hy₀ : towerAfter (belowMultiplicities u T.layers (cableBase ms) (segmentBase T.layers ms)
      j).sum [layerStage μ T.layers[j] j] = (belowMultiplicities u T.layers (cableBase ms)
      (segmentBase T.layers ms) (j + 1)).sum := by
      rw [hxj]
      exact hy
    rw [Nat.mul_succ] at hF
    obtain ⟨hB, hB', Γ, hΓ, hlift⟩ := hF.exists_window_above hlen hm hxy (plan h (j + 1) hj)
      (plan h' (j + 1) hj) eS eS' hpost fun ht =>
        whiskerLeft_straight_below_ne_zero hy₀ hxy
          (whiskerLeft_balanced_topClass_ne_zero ht hy₀ (by omega) (by
            rw [← hxj] at c₁ c₂
            rcases c₁ with hc | ⟨hc, hs⟩
            · exact Or.inl hc
            · rcases c₂ with hc' | ⟨-, hs'⟩
              · exact Or.inl hc'
              · exact Or.inr ⟨hc, hs, hs'⟩))
    refine ⟨(aboveMultiplicities u T.layers (cableBase ms) (segmentBase T.layers ms) (j + 1)).sum,
      ?_⟩
    have eb : ∀ {V : ℕ × ℕ → List PlanarPiece} (s : ℕ → ℤ),
        (∀ Q : ℕ × ℕ, Q.1 ≠ j + 1 → V Q = []) → s j = qa j →
        configBlock u T.layers (cableBase ms) μ V s T.layers[j] j =
          [flat j, layerStage μ T.layers[j] j,
            stateStage T.layers (cableBase ms) ((configPieces u T.layers (cableBase ms) (segmentBase
              T.layers ms)) V) s (j + 1)] := fun s hV hs => by
      rw [configBlock, straight s hV j (by omega) hs]
    rw [eb qa hW rfl, eb qb hW' (e1 _ (by omega))]
    exact ⟨hB, hB', Γ, hΓ, hlift⟩

end FoamCat

end
