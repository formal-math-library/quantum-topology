/-
The last slide and the saddle when a mark is moved.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkShift
import Canon.Lemmas.FoamCategories.Kirby.Windows.PairTurns
import Canon.Lemmas.FoamCategories.Kirby.Windows.SoloMovie
import Canon.Lemmas.FoamCategories.Kirby.Windows.TopStep

/-!
# The end of a turn at a moved mark

The last slide of a turn followed by the saddle at its mark lies in the window of the last
segment, where the maps in this degree are spanned by this composite.  So whatever else lies in
that window, as the saddle at the old mark between isomorphisms, is a multiple of it.

## Main definitions

* `FoamCat.IsWindowMap`: lifts of maps of windows of three stages.

## Main results

* `FoamCat.IsWindowChange.exists_smul_topMove`: a local move and a saddle span their window.
* `FoamCat.TangleMarking.IsMarkTurn.exists_smul_up`,
  `FoamCat.TangleMarking.IsMarkTurn.exists_smul_down`: the two marks.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

section WindowMaps

variable {k : Type} [CommRing k] {n b pos : ℕ} {S S' S'' : List TowerStage}
  {hS : towerAfter n S = b} {hS' : towerAfter n S' = b} {hS'' : towerAfter n S'' = b}
  {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}

/-- The map lifts a map of the three stages from the place `pos` on. -/
def IsWindowMap (pos : ℕ) (f : towerArrow k n S hS ⟶ towerArrow k n S' hS') : Prop :=
  ∃ (m c : ℕ) (B B' : List TowerStage) (hB : towerAfter m B = c) (hB' : towerAfter m B' = c)
    (G : towerArrow k m B hB ⟶ towerArrow k m B' hB'),
    B.length = 3 ∧ B'.length = 3 ∧ IsLift pos G f

/-- An isomorphism of a window is a map of it. -/
theorem IsWindowIso.isWindowMap (h : IsWindowIso pos 3 3 f) : IsWindowMap pos f := by
  obtain ⟨m, c, B, B', hB, hB', G, l₁, l₂, -, hG⟩ := h
  exact ⟨m, c, B, B', hB, hB', G, l₁, l₂, hG⟩

/-- **Maps of one window compose.** -/
theorem IsWindowMap.comp (h : IsWindowMap pos f)
    {f' : towerArrow k n S' hS' ⟶ towerArrow k n S'' hS''} (h' : IsWindowMap pos f') :
    IsWindowMap pos (f ≫ f') := by
  obtain ⟨m, c, B, B', hB, hB', G, l₁, l₂, hG⟩ := h
  obtain ⟨m', c', D, D', hD, hD', G', l₁', l₂', hG'⟩ := h'
  have a := hG
  have a' := hG'
  obtain ⟨pre, post, hpre, -, -, e, hl, -⟩ := a
  obtain ⟨pre', post', hpre', -, e', -, hl', -⟩ := a'
  obtain ⟨rfl, i⟩ := List.append_inj (e.symm.trans e') (hl.trans hl'.symm)
  obtain ⟨rfl, rfl⟩ := List.append_inj i (l₂.trans l₁'.symm)
  obtain rfl := hpre.symm.trans hpre'
  obtain rfl := hB'.symm.trans hD
  exact ⟨m, c, B, D', hB, hD', G ≫ G', l₁, l₂', hG.comp hG'⟩

/-- A map of a window between given blocks. -/
theorem IsWindowMap.exists_blockLift (h : IsWindowMap pos f) {m c : ℕ}
    {B B' pre post : List TowerStage} (hl : pre.length = pos) (hn : towerAfter n pre = m)
    (hB : towerAfter m B = c) (hB' : towerAfter m B' = c) (hlen : B.length = 3)
    (hlen' : B'.length = 3) (eS : S = pre ++ (B ++ post)) (eS' : S' = pre ++ (B' ++ post)) :
    ∃ G : towerArrow k m B hB ⟶ towerArrow k m B' hB', IsLift pos G f := by
  obtain ⟨m₀, c₀, D, D', hD, hD', G, l₁, l₂, hG⟩ := h
  have a := hG
  obtain ⟨pre₀, post₀, hpre₀, -, e, e', hl₀, -⟩ := a
  obtain ⟨rfl, e₂⟩ := List.append_inj (eS.symm.trans e) (hl.trans hl₀.symm)
  obtain ⟨rfl, rfl⟩ := List.append_inj e₂ (hlen.trans l₁.symm)
  obtain ⟨-, e₃⟩ := List.append_inj (eS'.symm.trans e') rfl
  obtain ⟨rfl, -⟩ := List.append_inj e₃ (hlen'.trans l₂.symm)
  obtain rfl := hn.symm.trans hpre₀
  obtain rfl := hB.symm.trans hD
  exact ⟨G, hG⟩

/-- **The move of a stage with the two stages above it.** -/
theorem IsTopMove.isWindowMap_below (hf : IsTopMove pos f) (hlong : pos + 3 ≤ S.length) :
    IsWindowMap pos f := by
  obtain ⟨m, c, h, q, q', w, w', hp, hp', ht, hl⟩ := hf
  have a := hl
  obtain ⟨pre, post, hpre, hpost, eS, eS', hlen, -⟩ := a
  rcases post with - | ⟨y, - | ⟨z, rest⟩⟩
  · simp [eS] at hlong; omega
  · simp [eS] at hlong; omega
  rw [show y :: z :: rest = [y, z] ++ rest from rfl, towerAfter_append] at hpost
  let e := towerAfter c [y, z]
  have hB : towerAfter m [(h, q, w), y, z] = e :=
    towerAfter_window (B := [(h, q, w)]) hp.after rfl
  have hB' : towerAfter m [(h, q', w'), y, z] = e :=
    towerAfter_window (B := [(h, q', w')]) hp'.after rfl
  let G : towerArrow k m _ hB ⟶ towerArrow k m _ hB' :=
    extendAbove (B := [(h, q, w)]) (B' := [(h, q', w')]) [y, z] hp.after hp'.after
      (rfl : towerAfter c [y, z] = e) hB hB' (topClass h ht)
  obtain ⟨F, hF⟩ := FoamCat.exists_isLift (hS := hS) (hS' := hS') G (post := rest)
    (by rw [eS]; rfl) (by rw [eS']; rfl) hpre hpost
  have hF' := (hlen ▸ hF).of_extendAbove (B := [(h, q, w)]) (B' := [(h, q', w')])
    (hB := hp.after) (hB' := hp'.after) (g := topClass h ht) (rfl : towerAfter c [y, z] = e)
    rfl rfl (by simp [G])
  rw [hl.eq hF']
  exact ⟨_, _, _, _, hB, hB', G, rfl, rfl, hlen ▸ hF⟩

/-- **The move of a stage with the two stages below it.** -/
theorem IsTopMove.isWindowMap_above (hf : IsTopMove (pos + 2) f) : IsWindowMap pos f := by
  obtain ⟨m, c, h, q, q', w, w', hp, hp', ht, hl⟩ := hf
  have a := hl
  obtain ⟨pre, post, hpre, hpost, eS, eS', hlen, -⟩ := a
  obtain ⟨p₀, x, y, rfl, hp₀⟩ : ∃ p₀ x y, pre = p₀ ++ [x, y] ∧ p₀.length = pos := by
    have hd : (pre.drop pos).length = 2 := by simp [hlen]
    obtain ⟨x, y, e⟩ := List.length_eq_two.1 hd
    exact ⟨pre.take pos, x, y, by rw [← e, List.take_append_drop], by simp [hlen]⟩
  rw [towerAfter_append] at hpre
  let m₀ := towerAfter n p₀
  have hB : towerAfter m₀ [x, y, (h, q, w)] = c :=
    towerAfter_window (B := [x, y]) hpre hp.after
  have hB' : towerAfter m₀ [x, y, (h, q', w')] = c :=
    towerAfter_window (B := [x, y]) hpre hp'.after
  let G : towerArrow k m₀ _ hB ⟶ towerArrow k m₀ _ hB' :=
    extendBelow (B := [(h, q, w)]) (B' := [(h, q', w')]) [x, y] hpre hp.after hp'.after hB hB'
      (topClass h ht)
  obtain ⟨F, hF⟩ := FoamCat.exists_isLift (hS := hS) (hS' := hS') G (post := post)
    (by rw [eS, List.append_assoc]; rfl) (by rw [eS', List.append_assoc]; rfl) rfl hpost
  have hF' : IsLift (pos + 2) (topClass h ht) F :=
    (hp₀ ▸ hF).of_extendBelow (B := [(h, q, w)]) (B' := [(h, q', w')])
      (hB := hp.after) (hB' := hp'.after) (g := topClass h ht) hpre rfl rfl (by simp [G])
  rw [hl.eq hF']
  exact ⟨_, _, _, _, hB, hB', G, rfl, rfl, hp₀ ▸ hF⟩

end WindowMaps

variable {k : Type} [Field k] {r : ℕ} {u : List Bool} {ls : List (TangleLayer r)}
  {base : Option (Fin r) → ℕ}

/-- **A block of a configuration that closes no circle** moves to a smoothing without circles
below the crossings of its normal form. -/
theorem IsConfig.hasBlockNormal {ν : ℕ × ℕ → ℕ} {W : ℕ × ℕ → List PlanarPiece}
    (h : IsConfig u ls base ν W) {j m c : ℕ} {l : TangleLayer r} (hl : ls[j]? = some l)
    (hm : (belowMultiplicities u ls base ν j).sum = m) {q : ℕ → ℤ}
    (hb : towerAfter m (configBlock u ls base ν W q l j) = c)
    (hfree : ∀ p ∈ layerThrough l (configPieces u ls base ν W j)
      (configPieces u ls base ν W (j + 1)), IsCapsCups p.1 p.2) :
    HasBlockNormal k u ls base ν W l j m c 0 := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hl
  have hm' := (sum_sideBottoms_config h hj).trans hm
  obtain ⟨he, n₁, -⟩ := stateBlock_normal (q := q) (q' := q) (ls := ls) (base := base)
    (h.isState.layerSides hj) (h.isState.layerSides hj) hm' hm'
  obtain ⟨-, hS, hN⟩ := wordMove_layerNormal (h.isState.layerSides hj) he
  rw [hm'] at hN
  obtain ⟨c₁, hv⟩ := normalPieces_spec (l := ls[j]) (by simp [layerThrough]) hfree hS
  rw [hN] at c₁ hv
  obtain ⟨b, D, hD⟩ := c₁.exists_hasSmoothing k
  rw [hD.wordAfter_eq] at hv
  obtain rfl : b = c := by
    rw [← hb, configBlock, towerAfter_three]
    have e := n₁.wordAfter_eq
    rw [layerNormal, wordAfter_append _ (sideWord _), hD.wordAfter_eq, hv.wordAfter_eq] at e
    exact e
  exact ⟨_, D, hv, n₁, hD⟩

variable {j t L b : ℕ} {l : TangleLayer r} {σ : Segment r} {νX ν : ℕ × ℕ → ℕ}
  {WX W W₁ : ℕ × ℕ → List PlanarPiece} {qX q q₁ : ℕ → ℤ}

/-- **A local move followed or preceded by the move of a level beside its layer spans the maps
of its window** in its degree. -/
theorem IsWindowChange.exists_smul_topMove (hbase : base none = 1)
    (hA : IsWindowChange u ls base (j, t) σ νX ν WX W qX q)
    (hB : IsWindowChange u ls base (j, t) σ νX ν WX W₁ qX q₁) (hl : ls[j]? = some l)
    (hcaps : ∀ V : ℕ × ℕ → List PlanarPiece, V = W ∨ V = W₁ → ∀ Q, ∃ a b, V Q = a ++ b ∧
      (∀ p ∈ a, ∃ i, p = PlanarPiece.cap i) ∧ ∀ p ∈ b, ∃ i, p = PlanarPiece.cup i)
    (hL : L = j ∨ L = j + 1) (hoff : ∀ R, R.1 ≠ L → W R = W₁ R)
    (hq : ∀ i, i ≠ L → q i = q₁ i) (hqL : q₁ L = q L + 1)
    (hnormal : ∀ m c, (belowMultiplicities u ls base νX j).sum = m →
      towerAfter m (configBlock u ls base νX WX qX l j) = c →
        HasBlockNormal k u ls base νX WX l j m c 0 ∧ HasBlockNormal k u ls base ν W l j m c 0 ∧
          HasBlockNormal k u ls base ν W₁ l j m c 0)
    {hX : towerAfter u.length (stateTower ls base νX (configPieces u ls base νX WX) qX) = b}
    {hY : towerAfter u.length (stateTower ls base ν (configPieces u ls base ν W) q) = b}
    {hZ : towerAfter u.length (stateTower ls base ν (configPieces u ls base ν W₁) q₁) = b}
    {s : towerArrow k u.length _ hY ⟶ towerArrow k u.length _ hZ} (hs : IsTopMove (2 * L) s) :
    (qX j + qX (j + 1) = q j + q (j + 1) →
      ∀ (g : towerArrow k u.length _ hX ⟶ towerArrow k u.length _ hY)
        (f : towerArrow k u.length _ hX ⟶ towerArrow k u.length _ hZ),
        IsStageMove (2 * j) _ _ hX hY g → IsWindowMap (2 * j) f →
          ∃ x : k, f = x • (g ≫ s)) ∧
    (qX j + qX (j + 1) = q₁ j + q₁ (j + 1) →
      ∀ (g : towerArrow k u.length _ hZ ⟶ towerArrow k u.length _ hX)
        (f : towerArrow k u.length _ hY ⟶ towerArrow k u.length _ hX),
        IsStageMove (2 * j) _ _ hZ hX g → IsWindowMap (2 * j) f →
          ∃ x : k, f = x • (s ≫ g)) := by
  obtain ⟨pre, post, hlen, t₀, t₁, hn, bX, bY⟩ := hA.exists_window hbase hl
  obtain ⟨pre₁, post₁, hlen₁, u₀, u₁, hn₁, bX', bZ⟩ := hB.exists_window hbase hl
  simp only at hn hn₁ bX bY bX' bZ t₀ t₁ u₀ u₁
  obtain ⟨rfl, i⟩ := List.append_inj (t₀.symm.trans u₀) (hlen.trans hlen₁.symm)
  obtain ⟨-, rfl⟩ := List.append_inj i (by simp [configBlock])
  obtain ⟨m, hm⟩ : ∃ m, (belowMultiplicities u ls base νX j).sum = m := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, (aboveMultiplicities u ls base νX (j + 1)).sum = c := ⟨_, rfl⟩
  simp only [hm, hc] at hn bX bY bZ
  obtain ⟨nX, nY, nZ⟩ := hnormal _ _ hm bX
  obtain ⟨e₁, e₂⟩ := hA.outside_eq
  simp only at e₁ e₂
  obtain ⟨S, lS, kS⟩ := hs.exists_windowMove hbase hl hA.config' hB.config' hA.config
    (hcaps _ (by simp)) (hcaps _ (by simp)) ((congrArg List.sum e₁.symm).trans hm) e₂ hm
    hL hoff hq hqL nX nY nZ bY bZ
  have hsum : q₁ j + q₁ (j + 1) = q j + q (j + 1) + 1 := by
    rcases hL with rfl | rfl
    · have := hq (L + 1) (by omega)
      omega
    · have := hq j (by omega)
      omega
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hl
  obtain ⟨U, D, hC, mX, sX⟩ := nX
  have parts : ∀ {V : ℕ × ℕ → List PlanarPiece} (hV : IsConfig u ls base ν V)
      (n : HasBlockNormal k u ls base ν V ls[j] j m c 0),
      ∃ (U' : List PlanarPiece) (D' : TemperleyLiebB.Diagram m c), IsPlanarWord m c U' ∧
      WordMove m (sideWord (configPieces u ls base ν V j) ++ layerWord ν ls[j] j ++
        sideWord (configPieces u ls base ν V (j + 1))) (U' ++ normalCrossings ls[j]
          (layerThrough ls[j] (configPieces u ls base νX WX j)
            (configPieces u ls base νX WX (j + 1)))) ∧
      HasSmoothing k m U' D' 0 := by
    intro V hV n
    obtain ⟨U', D', hC', m', s'⟩ := n
    have eC := normalCrossings_eq_of_tops (hV.isState.layerSides hj)
      (hA.config.isState.layerSides hj)
      (by rw [hV.isState.tops_eq _ hj, hA.config.isState.tops_eq _ hj, e₂])
    rw [eC] at hC' m'
    obtain ⟨-, pU', -, -, -, -⟩ := hV.isState.exists_lowerParts hl
      (((sum_sideBottoms_config hV hj).trans (congrArg List.sum e₁.symm)).trans hm) hC' eC.symm
      s' m'
    exact ⟨U', D', pU', m', s'⟩
  obtain ⟨-, pU, -, -, -, -⟩ := hA.config.isState.exists_lowerParts hl
    ((sum_sideBottoms_config hA.config hj).trans hm) hC rfl sX mX
  obtain ⟨a₁, a₂⟩ := hA.config.shift_configBlock hl qX
  refine ⟨fun hd g f hg hf => ?_, fun hd g f hg hf => ?_⟩
  · obtain ⟨G, hG, lG⟩ := hg.exists_blockLift hlen hn bX bY rfl rfl t₀ t₁
    have hne : G ≫ S ≠ 0 := (kS qX bX).1 (by omega) (by omega) G hG
    obtain ⟨F, lF⟩ := hf.exists_blockLift hlen hn bX bZ rfl rfl t₀ u₁
    by_cases h0 : F = 0
    · refine ⟨0, lF.eq ?_⟩
      rw [zero_smul, h0, ← zero_smul k (G ≫ S), ← zero_smul k (g ≫ s)]
      exact (lG.comp lS).smul 0
    obtain ⟨U', D', pU', mZ, sZ⟩ := parts hB.config' nZ
    obtain ⟨c₁, c₂⟩ := hB.config'.shift_configBlock hl q₁
    obtain ⟨x, hx⟩ := eqUpToUnit_of_crossingWords pU pU' hC
      (by simpa [stagesWord, configBlock, stateStage, TowerStage.word] using mX)
      (by simpa [stagesWord, configBlock, stateStage, TowerStage.word] using mZ) sX sZ
      (a₁.trans c₁.symm) (by rw [a₂, c₂]; omega) h0 hne
    exact ⟨x, (lF.eq (hx ▸ (lG.comp lS).smul (x : k)))⟩
  · obtain ⟨G, hG, lG⟩ := hg.exists_blockLift hlen hn bZ bX rfl rfl u₁ t₀
    have hne : S ≫ G ≠ 0 := (kS qX bX).2 (by omega) (by omega) G hG
    obtain ⟨F, lF⟩ := hf.exists_blockLift hlen hn bY bX rfl rfl t₁ t₀
    by_cases h0 : F = 0
    · refine ⟨0, lF.eq ?_⟩
      rw [zero_smul, h0, ← zero_smul k (S ≫ G), ← zero_smul k (s ≫ g)]
      exact (lS.comp lG).smul 0
    obtain ⟨U', D', pU', mY, sY⟩ := parts hA.config' nY
    obtain ⟨c₁, c₂⟩ := hA.config'.shift_configBlock hl q
    obtain ⟨x, hx⟩ := eqUpToUnit_of_crossingWords pU' pU hC
      (by simpa [stagesWord, configBlock, stateStage, TowerStage.word] using mY)
      (by simpa [stagesWord, configBlock, stateStage, TowerStage.word] using mX) sY sX
      (c₁.trans a₁.symm) (by rw [a₂, c₂]; omega) h0 hne
    exact ⟨x, (lF.eq (hx ▸ (lS.comp lG).smul (x : k)))⟩

namespace TangleMarking

variable {v : List Bool} {T : FramedTangle r u v} {m : Fin r → ℕ} {c : Fin r} {a : ℕ}

/-- The last slide of a turn followed or preceded by the saddle at its mark spans the maps of the
window of the last segment in its degree. -/
theorem exists_smul_lastSlide (M : TangleMarking T) (ha : a ≤ m c) {n : ℕ}
    (hn : n + 1 = (M.path c).length) (hn₀ : n ≠ 0) (τ : Fin r → ℤ) :
    (∀ (g : M.turnObj k (M.isTurnOn_soloPairs ha ha n).1 (M.isTurnOn_soloPairs ha ha n).2 τ ⟶
          M.turnObj k (M.isTurnOn_soloPairs ha ha (n + 1)).1
            (M.isTurnOn_soloPairs ha ha (n + 1)).2 τ)
      (s : M.turnObj k (M.isTurnOn_soloPairs ha ha (n + 1)).1
          (M.isTurnOn_soloPairs ha ha (n + 1)).2 τ ⟶
        M.colourArrow k (τ - Pi.single c 1) (addTwo m c))
      (f : M.turnObj k (M.isTurnOn_soloPairs ha ha n).1 (M.isTurnOn_soloPairs ha ha n).2 τ ⟶
        M.colourArrow k (τ - Pi.single c 1) (addTwo m c)),
      IsStageMove (2 * M.stepLevel c n) _ _
        (M.towerAfter_turnTower (M.isTurnOn_soloPairs ha ha n).1
          (M.isTurnOn_soloPairs ha ha n).2 τ)
        (M.towerAfter_turnTower (M.isTurnOn_soloPairs ha ha (n + 1)).1
          (M.isTurnOn_soloPairs ha ha (n + 1)).2 τ) g →
      IsTopMove (2 * (M.point c).1) s → IsWindowMap (2 * M.stepLevel c n) f →
        ∃ x : k, f = x • (g ≫ s)) ∧
    ∀ (g : M.turnObj k (M.isTurnOn_soloPairs ha ha (n + 1)).1
          (M.isTurnOn_soloPairs ha ha (n + 1)).2 τ ⟶
        M.turnObj k (M.isTurnOn_soloPairs ha ha n).1 (M.isTurnOn_soloPairs ha ha n).2 τ)
      (s : M.colourArrow k (τ + Pi.single c 1) (addTwo m c) ⟶
        M.turnObj k (M.isTurnOn_soloPairs ha ha (n + 1)).1
          (M.isTurnOn_soloPairs ha ha (n + 1)).2 τ)
      (f : M.colourArrow k (τ + Pi.single c 1) (addTwo m c) ⟶
        M.turnObj k (M.isTurnOn_soloPairs ha ha n).1 (M.isTurnOn_soloPairs ha ha n).2 τ),
      IsStageMove (2 * M.stepLevel c n) _ _
        (M.towerAfter_turnTower (M.isTurnOn_soloPairs ha ha (n + 1)).1
          (M.isTurnOn_soloPairs ha ha (n + 1)).2 τ)
        (M.towerAfter_turnTower (M.isTurnOn_soloPairs ha ha n).1
          (M.isTurnOn_soloPairs ha ha n).2 τ) g →
      IsTopMove (2 * (M.point c).1) s → IsWindowMap (2 * M.stepLevel c n) f →
        ∃ x : k, f = x • (s ≫ g) := by
  have hlt : n < (M.path c).length := by omega
  rw [M.stepLevel_eq hlt]
  have hP := M.isTurnOn_soloPairs (m := m) (i := c) ha ha
  have hstep := M.isTurnStepData_left (m := m) ha ha (M.isTurnOn_absentTurn c m)
    (fun _ => ⟨ha, ha⟩) hlt fun _ => rfl
  obtain ⟨σ, hch, -⟩ := id hstep
  obtain ⟨l, hl, -⟩ := segmentAt_eq_some.1 (hch 0 0 fun _ _ _ => rfl).segment
  have hfree : ∀ t, t = (M.soloPairs m c a a n).1 ∨ t = (M.soloPairs m c a a n).2 →
      t.comp = c ∧ t.reach = n ∨ t.reach = 0 ∨ t.reach = (M.path t.comp).length := fun t ht => by
    rcases ht with rfl | rfl
    exacts [Or.inl ⟨rfl, min_eq_left hlt.le⟩, Or.inr (Or.inl rfl)]
  set j := ((M.path c)[n]).1
  set m' := addTwo m c with hm'
  set L := (M.point c).1
  have hQ : M.IsTurnOn m' (absentTurn c m') := M.isTurnOn_absentTurn c m'
  have hfull : (M.soloPairs m c a a (n + 1)).1.reach =
      (M.path (M.soloPairs m c a a (n + 1)).1.comp).length := by
    simp [leftPairs, runTurn, hn]
  obtain ⟨-, hoff, -⟩ := M.turnTower_full_left (m := m) (hP (n + 1)).2.reach_le hfull 0
  have hν : M.turnMultiplicity m (M.soloPairs m c a a (n + 1)).1 (M.soloPairs m c a a (n + 1)).2 =
      M.turnMultiplicity m' (absentTurn c m') (absentTurn c m') := by
    funext s
    simp [turnMultiplicity, turnExtra, hfull, hm', addTwo,
      ← M.segmentBase_full (m := m) c s]
    simp [leftPairs, runTurn, hn]
  have hcol : M.turnWords (absentTurn c m') (absentTurn c m') = fun _ => [] := by
    funext Q
    simp [turnWords, turnCap, turnCup]
  have hoff' : ∀ Q, Q ≠ M.point c →
      M.turnWords (M.soloPairs m c a a (n + 1)).1 (M.soloPairs m c a a (n + 1)).2 Q = [] :=
    fun Q hQ => (hoff Q hQ).trans (by simp [turnWords, turnCap, turnCup, leftPairs])
  have hhead : σ.head = M.point c := by
    obtain ⟨σ', hσ', -, -, hh⟩ := M.exists_pathSegment c hlt
    obtain rfl : σ = σ' :=
      Option.some_injective _ ((hch 0 0 fun _ _ _ => rfl).segment.symm.trans hσ')
    rw [hh, hn, M.pathPoint_length, M.pathPoint_zero]
  have hL : L = j ∨ L = j + 1 := by
    have := segment_levels (List.mem_of_getElem?
      (segmentAt_eq_some.1 (hch 0 0 fun _ _ _ => rfl).segment).choose_spec.2)
    rw [hhead] at this
    exact this.2
  let q : (Fin r → ℤ) → ℕ → ℤ := fun τ => M.levelShift fun i => -τ i
  let WX := M.turnWords (M.soloPairs m c a a n).1 (M.soloPairs m c a a n).2
  let νX := M.turnMultiplicity m (M.soloPairs m c a a n).1 (M.soloPairs m c a a n).2
  let W := M.turnWords (M.soloPairs m c a a (n + 1)).1 (M.soloPairs m c a a (n + 1)).2
  let ν := M.turnMultiplicity m' (absentTurn c m') (absentTurn c m')
  have hA : ∀ q₀ q₁ : ℕ → ℤ, (∀ i, i ≠ j → i ≠ j + 1 → q₀ i = q₁ i) →
      IsWindowChange u T.layers (cableBase m') (((M.path c)[n])) σ νX ν WX W q₀ q₁ :=
    fun q₀ q₁ h => by
      have := (hch q₀ q₁ h).congr_base T.isPath (base' := cableBase m') rfl
      simp only [leftPairs] at hν this
      rw [hν] at this
      exact this
  have hB : ∀ q₀ q₁ : ℕ → ℤ, (∀ i, i ≠ j → i ≠ j + 1 → q₀ i = q₁ i) →
      IsWindowChange u T.layers (cableBase m') (((M.path c)[n])) σ νX ν WX
        (M.turnWords (absentTurn c m') (absentTurn c m')) q₀ q₁ := fun q₀ q₁ h => by
    obtain ⟨c₀, -, hseg, hw, hm, -⟩ := hA q₀ q₁ h
    refine ⟨c₀, M.isConfig_turns hQ hQ, hseg, fun R h₁ h₂ => (hw R h₁ h₂).trans ?_, hm, h⟩
    rw [hcol]
    exact hoff' R fun e => h₂ (e.trans hhead.symm)
  have hnorm : ∀ (q₀ q₁ : ℕ → ℤ) p b, (∀ i, i ≠ j → i ≠ j + 1 → q₀ i = q₁ i) →
      (belowMultiplicities u T.layers (cableBase m') νX j).sum = p →
      towerAfter p (configBlock u T.layers (cableBase m') νX WX q₀ l j) = b →
        HasBlockNormal k u T.layers (cableBase m') νX WX l j p b 0 ∧
        HasBlockNormal k u T.layers (cableBase m') ν W l j p b 0 ∧
        HasBlockNormal k u T.layers (cableBase m') ν
          (M.turnWords (absentTurn c m') (absentTurn c m')) l j p b 0 := fun q₀ q₁ p b h hp hb => by
    obtain ⟨n₀, n₁⟩ := M.hasBlockNormal_step (k := k) (hP n) hlt hl hstep hfree
      (base' := cableBase m') rfl hp hb
    rw [hν, if_neg hn₀] at n₁
    have hb' := hB q₀ q₁ h
    obtain ⟨-, -, -, -, -, hp', hb₀, hb₁⟩ := hb'.exists_window rfl hl
    obtain rfl : _ = b := hb₀.symm.trans (hp ▸ hb)
    exact ⟨n₀, n₁, (hb'.config').hasBlockNormal hl
      ((congrArg List.sum hb'.outside_eq.1.symm).trans hp) (hp ▸ hb₁)
      (M.isCapsCups_step hQ hQ hlt hl fun t ht => by
        rcases ht with rfl | rfl <;> exact Or.inr (Or.inl rfl))⟩
  have hpar : ∀ x, Odd (cableBase m x) ↔ Odd (cableBase m' x) := odd_cableBase_update c
  have hqs : ∀ τ₀ : Fin r → ℤ, ∀ i, q (τ₀ - Pi.single c 1) i = q τ₀ i + if L = i then 1 else 0 :=
    fun τ₀ i => M.levelShift_sub_single (i := c) τ₀ i
  let V := M.turnWords (absentTurn c m') (absentTurn c m')
  have key : ∀ {S S₀ S₁ S₂ : List TowerStage}
      (_ : S = stateTower T.layers (cableBase m') νX (configPieces u T.layers (cableBase m') νX WX)
        (q τ))
      (_ : S₀ = stateTower T.layers (cableBase m') ν (configPieces u T.layers (cableBase m') ν W)
        (q τ))
      (_ : S₁ = stateTower T.layers (cableBase m') ν (configPieces u T.layers (cableBase m') ν V)
        (q (τ - Pi.single c 1)))
      (_ : S₂ = stateTower T.layers (cableBase m') ν (configPieces u T.layers (cableBase m') ν V)
        (q (τ + Pi.single c 1)))
      {hS : towerAfter u.length S = v.length} {h₀ : towerAfter u.length S₀ = v.length}
      {h₁ : towerAfter u.length S₁ = v.length} {h₂ : towerAfter u.length S₂ = v.length},
      (∀ (g : towerArrow k u.length S hS ⟶ towerArrow k u.length S₀ h₀)
        (s : towerArrow k u.length S₀ h₀ ⟶ towerArrow k u.length S₁ h₁)
        (f : towerArrow k u.length S hS ⟶ towerArrow k u.length S₁ h₁),
        IsStageMove (2 * j) _ _ hS h₀ g → IsTopMove (2 * L) s → IsWindowMap (2 * j) f →
          ∃ x : k, f = x • (g ≫ s)) ∧
      ∀ (g : towerArrow k u.length S₀ h₀ ⟶ towerArrow k u.length S hS)
        (s : towerArrow k u.length S₂ h₂ ⟶ towerArrow k u.length S₀ h₀)
        (f : towerArrow k u.length S₂ h₂ ⟶ towerArrow k u.length S hS),
        IsStageMove (2 * j) _ _ h₀ hS g → IsTopMove (2 * L) s → IsWindowMap (2 * j) f →
          ∃ x : k, f = x • (s ≫ g) := by
    rintro S S₀ S₁ S₂ rfl rfl rfl rfl hS h₀ h₁ h₂
    have hdown : ∀ i, q τ i = q (τ + Pi.single c 1) i + if L = i then 1 else 0 := fun i => by
      rw [← hqs, add_sub_cancel_right]
    have h1 : ∀ i, i ≠ j → i ≠ j + 1 → q τ i = q (τ - Pi.single c 1) i := fun i e₁ e₂ => by
      rw [hqs, if_neg (by omega), add_zero]
    have h2 : ∀ i, i ≠ j → i ≠ j + 1 → q τ i = q (τ + Pi.single c 1) i := fun i e₁ e₂ => by
      rw [hdown, if_neg (by omega), add_zero]
    have hWV : ∀ R : ℕ × ℕ, R.1 ≠ L → W R = V R := fun R hR => by
      rw [show V = fun _ => [] from hcol]
      exact hoff' R fun e => hR (congrArg Prod.fst e)
    refine ⟨fun g s f hg hs hf => ((hA (q τ) (q τ) fun _ _ _ => rfl).exists_smul_topMove rfl
        (hB _ _ h1) hl ?_ hL hWV (fun i hi => by rw [hqs, if_neg (Ne.symm hi), add_zero])
        (by rw [hqs, if_pos rfl]) (fun p b => hnorm _ _ p b h1) hs).1 rfl g f hg hf,
      fun g s f hg hs hf => ((hB _ _ h2).exists_smul_topMove rfl
        (hA (q τ) (q τ) fun _ _ _ => rfl) hl ?_ hL (fun R hR => (hWV R hR).symm)
        (fun i hi => by rw [hdown, if_neg (Ne.symm hi), add_zero])
        (by rw [hdown, if_pos rfl]) (fun p b hp hb => ?_) hs).2 rfl g f hg hf⟩
    · rintro V (rfl | rfl) <;> exact M.exists_caps_cups_turnWords _ _
    · rintro V (rfl | rfl) <;> exact M.exists_caps_cups_turnWords _ _
    · obtain ⟨a, b, c⟩ := hnorm _ _ p b h2 hp hb
      exact ⟨a, c, b⟩
  have eX : ∀ σ₀, M.turnTower (M.soloPairs m c a a n).1 (M.soloPairs m c a a n).2 m σ₀ =
      stateTower T.layers (cableBase m') νX (configPieces u T.layers (cableBase m') νX WX)
        (q σ₀) := fun σ₀ => stateTower_configPieces_congr T.isPath rfl hpar
  have eY : M.turnTower (M.soloPairs m c a a (n + 1)).1 (M.soloPairs m c a a (n + 1)).2 m τ =
      stateTower T.layers (cableBase m') ν (configPieces u T.layers (cableBase m') ν W) (q τ) := by
    rw [turnTower, hν]
    exact stateTower_configPieces_congr T.isPath rfl hpar
  have eZ : ∀ σ₀, M.colourTower σ₀ m' =
      stateTower T.layers (cableBase m') ν (configPieces u T.layers (cableBase m') ν V) (q σ₀) :=
    fun σ₀ => (M.turnTower_colour rfl rfl σ₀).symm
  exact key (eX τ) eY (eZ _) (eZ _)

namespace IsMarkTurn

variable {M M' : TangleMarking T} (h : IsMarkTurn M M' c) {ha : a ≤ m c}
  (S : M.SoloMoves k m c a ha) (S' : M'.SoloMoves k m c a ha) {n : ℕ}

include h

/-- The last step of the turned way is at the segment of the step. -/
theorem lastStep_window (hn : n + 2 = (M.path c).length) :
    n + 1 + 1 = (M'.path c).length ∧ M'.stepLevel c (n + 1) = M.stepLevel c 0 := by
  refine ⟨by rw [h.length_path]; omega, ?_⟩
  simp only [stepLevel, h.getD_path (show n + 1 < (M.path c).length by omega), ← hn, Nat.mod_self]

/-- A move at the old mark as a map of the window of the step. -/
theorem isWindowMap_topMove {α β : Turn r} {m₀ : Fin r → ℕ} {t : Fin r → ℤ}
    {S₀ S₁ : List TowerStage} (e₀ : S₀ = M.turnTower α β m₀ t)
    {h₀ : towerAfter u.length S₀ = v.length} {h₁ : towerAfter u.length S₁ = v.length}
    {f : towerArrow k u.length S₀ h₀ ⟶ towerArrow k u.length S₁ h₁}
    (hf : IsTopMove (2 * (M.point c).1) f) : IsWindowMap (2 * M.stepLevel c 0) f := by
  obtain ⟨_, _, l, hl, -, -, -, -, -, hlev, -⟩ := h.exists_segment
  rcases hlev with e | e <;> rw [e] at hf
  · refine hf.isWindowMap_below ?_
    have := (List.getElem?_eq_some_iff.1 hl).1
    rw [e₀, turnTower, stateTower, List.range_succ, List.flatMap_append, List.length_append,
      length_flatMap_stateLevel le_rfl]
    simp [stateLevel]
    omega
  · exact hf.isWindowMap_above

/-- **The saddle of a cup at the old mark**, between isomorphisms of the window of the step, is a
multiple of the last slide and the saddle at the new mark. -/
theorem exists_smul_up (hn : n + 2 = (M.path c).length) (τ : Fin r → ℤ)
    {V : M'.turnObj k (M'.isTurnOn_soloPairs ha ha (n + 1)).1
        (M'.isTurnOn_soloPairs ha ha (n + 1)).2 τ ⟶ M.fullObj k ha τ}
    (hV : IsWindowIso (2 * M.stepLevel c 0) 3 3 V)
    {e : M.colourArrow k (τ - Pi.single c 1) (addTwo m c) ⟶
      M'.colourArrow k (τ - Pi.single c 1) (addTwo m c)}
    (he : IsWindowIso (2 * M.stepLevel c 0) 3 3 e) :
    ∃ x : k, V ≫ S.up τ ≫ e = x • (S'.run.slide n τ ≫
      eqToHom (congrArg (fun y => M'.turnObj k (M'.isTurnOn_soloPairs ha ha y).1
        (M'.isTurnOn_soloPairs ha ha y).2 τ)
          (show n + 2 = M'.lastStep c by rw [M'.lastStep_eq, h.length_path, hn])) ≫ S'.up τ) := by
  obtain ⟨hL, hj⟩ := h.lastStep_window hn
  refine (M'.exists_smul_lastSlide (k := k) ha hL (by omega) τ).1 (S'.run.slide n τ) _ _
    (S'.isRun.slide_move n τ (by omega)) ?_ ?_
  · exact (S'.isTopMove_up τ).eqToHom_comp
      (U := fun y => M'.turnTower (M'.soloPairs m c a a y).1 (M'.soloPairs m c a a y).2 m τ)
      (hU := fun y => M'.towerAfter_turnTower (M'.isTurnOn_soloPairs ha ha y).1
        (M'.isTurnOn_soloPairs ha ha y).2 τ)
      (show n + 2 = M'.lastStep c by rw [M'.lastStep_eq, h.length_path, hn])
  · rw [hj]
    exact hV.isWindowMap.comp ((h.isWindowMap_topMove rfl (S.isTopMove_up τ)).comp he.isWindowMap)

/-- **The saddle of a cap at the old mark**, between isomorphisms of the window of the step, is a
multiple of the saddle at the new mark and the inverse of the last slide. -/
theorem exists_smul_down (hn : n + 2 = (M.path c).length) (τ : Fin r → ℤ)
    {V : M.fullObj k ha τ ⟶ M'.turnObj k (M'.isTurnOn_soloPairs ha ha (n + 1)).1
        (M'.isTurnOn_soloPairs ha ha (n + 1)).2 τ}
    (hV : IsWindowIso (2 * M.stepLevel c 0) 3 3 V)
    {e : M'.colourArrow k (τ + Pi.single c 1) (addTwo m c) ⟶
      M.colourArrow k (τ + Pi.single c 1) (addTwo m c)}
    (he : IsWindowIso (2 * M.stepLevel c 0) 3 3 e) [IsIso (S'.run.slide n τ)] :
    ∃ x : k, e ≫ S.down τ ≫ V = x • (S'.down τ ≫
      eqToHom (congrArg (fun y => M'.turnObj k (M'.isTurnOn_soloPairs ha ha y).1
        (M'.isTurnOn_soloPairs ha ha y).2 τ)
          (show M'.lastStep c = n + 2 by rw [M'.lastStep_eq, h.length_path, hn])) ≫
        inv (S'.run.slide n τ)) := by
  obtain ⟨hL, hj⟩ := h.lastStep_window hn
  rw [← Category.assoc (S'.down τ)]
  refine (M'.exists_smul_lastSlide (k := k) ha hL (by omega) τ).2 _ _ _
    (S'.slide_inv_move τ (by omega)) ?_ ?_
  · exact (S'.isTopMove_down τ).comp_eqToHom
      (U := fun y => M'.turnTower (M'.soloPairs m c a a y).1 (M'.soloPairs m c a a y).2 m τ)
      (hU := fun y => M'.towerAfter_turnTower (M'.isTurnOn_soloPairs ha ha y).1
        (M'.isTurnOn_soloPairs ha ha y).2 τ)
      (show M'.lastStep c = n + 2 by rw [M'.lastStep_eq, h.length_path, hn])
  · rw [hj]
    exact he.isWindowMap.comp ((h.isWindowMap_topMove
      (M.turnTower_colour (α := absentTurn c m) (β := absentTurn c m) rfl rfl _).symm
      (S.isTopMove_down τ)).comp hV.isWindowMap)

end IsMarkTurn

end TangleMarking

end FoamCat

end
