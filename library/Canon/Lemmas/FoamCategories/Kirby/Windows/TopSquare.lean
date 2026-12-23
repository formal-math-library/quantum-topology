/-
Changes of a window pass moves of the levels beside it.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.FreeWindow
import Canon.Lemmas.FoamCategories.Kirby.Windows.LevelMove
import Canon.Lemmas.FoamCategories.Kirby.Windows.Squares

/-!
# Changes and moves of levels

A slide or birth in the window of a layer and the move of a level beside the layer commute up to
a unit: the composites are maps of the window in the degree of its circles and neither vanishes.

## Main results

* `FoamCat.IsStageMove.exists_blockLift`: a local move as a map of given blocks.
* `FoamCat.IsWindowChange.topMove_square`: changes pass moves of the levels beside them.
* `FoamCat.IsWindowChange.topMove_far`: they pass moves of the levels further away.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece (cap cup)

/-- **A local move as a map of the blocks at its place.** -/
theorem IsStageMove.exists_blockLift {k : Type} [CommRing k] {n m c b pos : ℕ}
    {S S' : List TowerStage} {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'} (h : IsStageMove pos S S' hS hS' f)
    {pre post B B' : List TowerStage} (hl : pre.length = pos) (hn : towerAfter n pre = m)
    (hB : towerAfter m B = c) (hB' : towerAfter m B' = c) (hlen : B.length = 3)
    (hlen' : B'.length = 3) (eS : S = pre ++ (B ++ post)) (eS' : S' = pre ++ (B' ++ post)) :
    ∃ g : towerArrow k m B hB ⟶ towerArrow k m B' hB', g ≠ 0 ∧ IsLift pos g f := by
  obtain ⟨x, y, z, x', y', z', m₀, c₀, h₀, h₀', g, hg, lg⟩ := h.exists_isLift
  have a := lg
  obtain ⟨pre₀, post₀, hpre₀, -, e, e', hl₀, -⟩ := a
  obtain ⟨rfl, e₂⟩ := List.append_inj (eS.symm.trans e) (hl.trans hl₀.symm)
  obtain ⟨rfl, rfl⟩ := List.append_inj e₂ (by simp [hlen])
  obtain ⟨-, e₃⟩ := List.append_inj (eS'.symm.trans e') rfl
  obtain ⟨rfl, -⟩ := List.append_inj e₃ (by simp [hlen'])
  obtain rfl : m = m₀ := hn.symm.trans hpre₀
  obtain rfl : c = c₀ := hB.symm.trans h₀
  exact ⟨g, hg, lg⟩

variable {K : Type} [Field K] {r : ℕ} {u v : List Bool} {ls : List (TangleLayer r)}
  {base : Option (Fin r) → ℕ} {ν ν' : ℕ × ℕ → ℕ} {W W' W₁ W₁' : ℕ × ℕ → List PlanarPiece}
  {q q' q₁ q₁' : ℕ → ℤ} {j t t₁ L b d : ℕ} {l : TangleLayer r} {σ σ₁ : Segment r}

/-- **A change of a window and the moves of levels beside it commute** up to a unit, also where
the level moves inside the window, and their composite is a local move of the window. -/
theorem IsWindowChange.topMove_square {L' : ℕ} (hbase : base none = 1)
    (h : IsWindowChange u ls base (j, t) σ ν ν' W W' q q')
    (h₁ : IsWindowChange u ls base (j, t₁) σ₁ ν ν' W₁ W₁' q₁ q₁') (hl : ls[j]? = some l)
    (hcaps : ∀ V : ℕ × ℕ → List PlanarPiece, V = W ∨ V = W' ∨ V = W₁ ∨ V = W₁' →
      ∀ Q, ∃ a b, V Q = a ++ b ∧ (∀ p ∈ a, ∃ i, p = cap i) ∧ ∀ p ∈ b, ∃ i, p = cup i)
    (hL : L = j ∨ L = j + 1) (hL' : L' = j ∨ L' = j + 1) (hoff : ∀ R, R.1 ≠ L → W R = W₁ R)
    (hoff' : ∀ R, R.1 ≠ L' → W' R = W₁' R) (hq : ∀ i, i ≠ L → q i = q₁ i)
    (hq' : ∀ i, i ≠ L' → q' i = q₁' i) (hqL : q₁ L = q L + 1) (hqL' : q₁' L' = q' L' + 1)
    (hdeg : q j + q (j + 1) = q' j + q' (j + 1) + d)
    (hnormal : ∀ m c, (belowMultiplicities u ls base ν j).sum = m →
      (towerAfter m (configBlock u ls base ν W q l j) = c →
        HasBlockNormal K u ls base ν W l j m c 0 ∧ HasBlockNormal K u ls base ν' W' l j m c d) ∧
      (towerAfter m (configBlock u ls base ν W₁ q₁ l j) = c →
        HasBlockNormal K u ls base ν W₁ l j m c 0 ∧ HasBlockNormal K u ls base ν' W₁' l j m c d))
    {hX : towerAfter u.length (stateTower ls base ν (configPieces u ls base ν W) q) = b}
    {hY : towerAfter u.length (stateTower ls base ν' (configPieces u ls base ν' W') q') = b}
    {hS : towerAfter u.length (stateTower ls base ν (configPieces u ls base ν W₁) q₁) = b}
    {hT : towerAfter u.length (stateTower ls base ν' (configPieces u ls base ν' W₁') q₁') = b}
    {g : towerArrow K u.length _ hX ⟶ towerArrow K u.length _ hY}
    {g₁ : towerArrow K u.length _ hS ⟶ towerArrow K u.length _ hT}
    {s : towerArrow K u.length _ hX ⟶ towerArrow K u.length _ hS}
    {s' : towerArrow K u.length _ hY ⟶ towerArrow K u.length _ hT}
    (hg : IsStageMove (2 * j) _ _ hX hY g) (hg₁ : IsStageMove (2 * j) _ _ hS hT g₁)
    (hs : IsTopMove (2 * L) s) (hs' : IsTopMove (2 * L') s') :
    EqUpToUnit K (g ≫ s') (s ≫ g₁) ∧ IsStageMove (2 * j) _ _ hX hT (g ≫ s') := by
  obtain ⟨pre, post, hlen, t₀, t₁', hn, bX, bY⟩ := h.exists_window hbase hl
  obtain ⟨pre₁, post₁, hlen₁, u₀, u₁, hn₁, bS, bT⟩ := h₁.exists_window hbase hl
  simp only at hn hn₁ bX bY bS bT
  obtain ⟨G, hG, lG⟩ := hg.exists_blockLift hlen hn bX bY rfl rfl t₀ t₁'
  obtain ⟨G₁, hG₁, lG₁⟩ := hg₁.exists_blockLift hlen₁ hn₁ bS bT rfl rfl u₀ u₁
  obtain ⟨nX, nY⟩ := (hnormal _ _ rfl).1 bX
  obtain ⟨nS, nT⟩ := (hnormal _ _ rfl).2 bS
  obtain ⟨e₁, e₂⟩ := h.outside_eq
  simp only at e₁ e₂
  obtain ⟨S, lS, kS⟩ := hs.exists_windowMove hbase hl h.config h₁.config h₁.config'
    (hcaps _ (by simp)) (hcaps _ (by simp)) rfl e₂.symm (congrArg List.sum e₁.symm) hL hoff hq hqL
    nT nX nS bX bS
  obtain ⟨S', lS', kS'⟩ := hs'.exists_windowMove hbase hl h.config' h₁.config' h.config
    (hcaps _ (by simp)) (hcaps _ (by simp)) (congrArg List.sum e₁.symm) e₂ rfl hL' hoff' hq' hqL'
    nX nY nT bY bT
  have hdeg₁ : q₁ j + q₁ (j + 1) = q j + q (j + 1) + 1 ∧
      q₁' j + q₁' (j + 1) = q' j + q' (j + 1) + 1 := by
    constructor
    · rcases hL with rfl | rfl
      · have := hq (L + 1) (by omega)
        omega
      · have := hq j (by omega)
        omega
    · rcases hL' with rfl | rfl
      · have := hq' (L' + 1) (by omega)
        omega
      · have := hq' j (by omega)
        omega
  have n₁ : G ≫ S' ≠ 0 := (kS' q bX).1 (by omega) (by omega) G hG
  have n₂ : S ≫ G₁ ≠ 0 := (kS q₁' bT).2 (by omega) (by omega) G₁ hG₁
  refine ⟨(lG.comp lS').eqUpToUnit (lS.comp lG₁) ?_, (lG.comp lS').isStageMove n₁⟩
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hl
  obtain ⟨U, D, hC, mX, sX⟩ := nX
  obtain ⟨U', D', hC', mT, sT⟩ := nT
  have eC : normalCrossings ls[j] (layerThrough ls[j] (configPieces u ls base ν' W₁' j)
        (configPieces u ls base ν' W₁' (j + 1))) =
      normalCrossings ls[j] (layerThrough ls[j] (configPieces u ls base ν W j)
        (configPieces u ls base ν W (j + 1))) :=
    normalCrossings_eq_of_tops (h₁.config'.isState.layerSides hj) (h.config.isState.layerSides hj)
      (by rw [h₁.config'.isState.tops_eq _ hj, h.config.isState.tops_eq _ hj, e₂])
  rw [eC] at hC' mT
  obtain ⟨-, pU, -, -, -, -⟩ := h.config.isState.exists_lowerParts hl
    (sum_sideBottoms_config h.config hj) hC rfl sX mX
  obtain ⟨-, pU', -, -, -, -⟩ := h₁.config'.isState.exists_lowerParts hl
    ((sum_sideBottoms_config h₁.config' hj).trans (congrArg List.sum e₁.symm)) hC' eC.symm sT mT
  obtain ⟨a₁, a₂⟩ := h.config.shift_configBlock hl q
  obtain ⟨c₁, c₂⟩ := h₁.config'.shift_configBlock hl q₁'
  exact eqUpToUnit_of_crossingWords pU pU' hC
    (by simpa [stagesWord, configBlock, stateStage, TowerStage.word] using mX)
    (by simpa [stagesWord, configBlock, stateStage, TowerStage.word] using mT) sX sT
    (a₁.trans c₁.symm) (by rw [a₂, c₂]; omega) n₁ n₂

/-- **A change of a window and the move of a level away from it commute** up to a unit. -/
theorem IsWindowChange.topMove_far (hbase : base none = 1)
    (h : IsWindowChange u ls base (j, t) σ ν ν' W W' q q')
    (h₁ : IsWindowChange u ls base (j, t₁) σ₁ ν ν' W₁ W₁' q₁ q₁') (hl : ls[j]? = some l)
    (hL : L ≠ j ∧ L ≠ j + 1) (hLle : L ≤ ls.length) (hoff : ∀ R, R.1 ≠ L → W R = W₁ R)
    (hoff' : ∀ R, R.1 ≠ L → W' R = W₁' R) (hq : ∀ i, i ≠ L → q i = q₁ i)
    (hq' : ∀ i, i ≠ L → q' i = q₁' i)
    (hdeg : q j + q (j + 1) = q' j + q' (j + 1) + d)
    (hnormal : ∀ m c, (belowMultiplicities u ls base ν j).sum = m →
      towerAfter m (configBlock u ls base ν W q l j) = c →
        HasBlockNormal K u ls base ν W l j m c 0 ∧ HasBlockNormal K u ls base ν' W' l j m c d)
    {hX : towerAfter u.length (stateTower ls base ν (configPieces u ls base ν W) q) = b}
    {hY : towerAfter u.length (stateTower ls base ν' (configPieces u ls base ν' W') q') = b}
    {hS : towerAfter u.length (stateTower ls base ν (configPieces u ls base ν W₁) q₁) = b}
    {hT : towerAfter u.length (stateTower ls base ν' (configPieces u ls base ν' W₁') q₁') = b}
    {g : towerArrow K u.length _ hX ⟶ towerArrow K u.length _ hY}
    {g₁ : towerArrow K u.length _ hS ⟶ towerArrow K u.length _ hT}
    {s : towerArrow K u.length _ hX ⟶ towerArrow K u.length _ hS}
    {s' : towerArrow K u.length _ hY ⟶ towerArrow K u.length _ hT}
    (hg : IsStageMove (2 * j) _ _ hX hY g) (hg₁ : IsStageMove (2 * j) _ _ hS hT g₁)
    (hs : IsTopMove (2 * L) s) (hs' : IsTopMove (2 * L) s') :
    EqUpToUnit K (g ≫ s') (s ≫ g₁) := by
  obtain ⟨pre, post, hlen, t₀, t₁', hn, bX, bY⟩ := h.exists_window hbase hl
  obtain ⟨pre₁, post₁, hlen₁, u₀, u₁, hn₁, bS, bT⟩ := h₁.exists_window hbase hl
  simp only at hn hn₁ bX bY bS bT
  -- the window is the same on both sides
  have piece : ∀ {μ : ℕ × ℕ → ℕ} {V V' : ℕ × ℕ → List PlanarPiece},
      (∀ R, R.1 ≠ L → V R = V' R) → ∀ i, i ≠ L →
        configPieces u ls base μ V i = configPieces u ls base μ V' i :=
    fun hV i hi => configPieces_congr (fun P => hV (i, P) hi) fun _ _ _ => rfl
  have eX : configBlock u ls base ν W₁ q₁ l j = configBlock u ls base ν W q l j := by
    simp only [configBlock, stateStage, piece hoff j hL.1.symm, piece hoff (j + 1) hL.2.symm,
      hq j hL.1.symm, hq (j + 1) hL.2.symm]
  have eY : configBlock u ls base ν' W₁' q₁' l j = configBlock u ls base ν' W' q' l j := by
    simp only [configBlock, stateStage, piece hoff' j hL.1.symm, piece hoff' (j + 1) hL.2.symm,
      hq' j hL.1.symm, hq' (j + 1) hL.2.symm]
  obtain ⟨G, hG, lG⟩ := hg.exists_blockLift hlen hn bX bY rfl rfl t₀ t₁'
  obtain ⟨G₁, hG₁, lG₁⟩ := hg₁.exists_blockLift hlen₁ hn₁ bX bY rfl rfl (eX ▸ u₀) (eY ▸ u₁)
  obtain ⟨nX, nY⟩ := hnormal _ _ rfl bX
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hl
  obtain ⟨U, D, hC, mX, sX⟩ := nX
  obtain ⟨U', D', hC', mY, sY⟩ := nY
  obtain ⟨e₁, e₂⟩ := h.outside_eq
  simp only at e₁ e₂
  have eC : normalCrossings ls[j] (layerThrough ls[j] (configPieces u ls base ν' W' j)
        (configPieces u ls base ν' W' (j + 1))) =
      normalCrossings ls[j] (layerThrough ls[j] (configPieces u ls base ν W j)
        (configPieces u ls base ν W (j + 1))) :=
    normalCrossings_eq_of_tops (h.config'.isState.layerSides hj) (h.config.isState.layerSides hj)
      (by rw [h.config'.isState.tops_eq _ hj, h.config.isState.tops_eq _ hj, e₂])
  rw [eC] at hC' mY
  obtain ⟨-, pU, -, -, -, -⟩ := h.config.isState.exists_lowerParts hl
    (sum_sideBottoms_config h.config hj) hC rfl sX mX
  obtain ⟨-, pU', -, -, -, -⟩ := h.config'.isState.exists_lowerParts hl
    ((sum_sideBottoms_config h.config' hj).trans (congrArg List.sum e₁.symm)) hC' eC.symm sY mY
  obtain ⟨a₁, a₂⟩ := h.config.shift_configBlock hl q
  obtain ⟨c₁, c₂⟩ := h.config'.shift_configBlock hl q'
  have hGG : EqUpToUnit K G G₁ := eqUpToUnit_of_crossingWords pU pU' hC
    (by simpa [stagesWord, configBlock, stateStage, TowerStage.word] using mX)
    (by simpa [stagesWord, configBlock, stateStage, TowerStage.word] using mY) sX sY
    (a₁.trans c₁.symm) (by rw [a₂, c₂]; omega) hG hG₁
  -- the level is the same on both sides
  have eP : configPieces u ls base ν' W' L = configPieces u ls base ν W L := by
    obtain ⟨l', hl', hσ⟩ := segmentAt_eq_some.1 h.segment
    have hend := (isEnd_layerSegments hσ).1
    refine configPieces_congr (fun P => (h.words_eq _ (fun e => ?_) fun e => ?_).symm)
      fun i s hi => (h.mult_eq _ fun e => ?_).symm
    · rcases (hend σ.tail).1 (Or.inl rfl) with ⟨e', -⟩ | ⟨e', -⟩ <;>
        · have := congrArg Prod.fst e
          simp only at this e'
          omega
    · rcases (hend σ.head).1 (Or.inr rfl) with ⟨e', -⟩ | ⟨e', -⟩ <;>
        · have := congrArg Prod.fst e
          simp only at this e'
          omega
    · have := congrArg Prod.fst e
      simp only at this
      omega
  have eP₁ : configPieces u ls base ν' W₁' L = configPieces u ls base ν W₁ L := by
    obtain ⟨l', hl', hσ⟩ := segmentAt_eq_some.1 h₁.segment
    have hend := (isEnd_layerSegments hσ).1
    refine configPieces_congr (fun P => (h₁.words_eq _ (fun e => ?_) fun e => ?_).symm)
      fun i s hi => (h₁.mult_eq _ fun e => ?_).symm
    · rcases (hend σ₁.tail).1 (Or.inl rfl) with ⟨e', -⟩ | ⟨e', -⟩ <;>
        · have := congrArg Prod.fst e
          simp only at this e'
          omega
    · rcases (hend σ₁.head).1 (Or.inr rfl) with ⟨e', -⟩ | ⟨e', -⟩ <;>
        · have := congrArg Prod.fst e
          simp only at this e'
          omega
    · have := congrArg Prod.fst e
      simp only at this
      omega
  have qL : q' L = q L ∧ q₁' L = q₁ L :=
    ⟨(h.shift_eq L hL.1 hL.2).symm, (h₁.shift_eq L hL.1 hL.2).symm⟩
  obtain ⟨A, R, hA, -, sA, sR⟩ := stateTower_surgery_junction (base := base) (μ := ν)
    (P := configPieces u ls base ν W) (P' := configPieces u ls base ν W₁) hLle (piece hoff) hq
  obtain ⟨A', R', hA', -, sA', sR'⟩ := stateTower_surgery_junction (base := base) (μ := ν')
    (P := configPieces u ls base ν' W') (P' := configPieces u ls base ν' W₁') hLle (piece hoff') hq'
  obtain ⟨p, c₀, h₀, q₀, q₀', w, w', hp, hp', ht, lt⟩ := hs
  have a := lt
  obtain ⟨B, B', hB, -, eB, eB', hlB, -⟩ := a
  obtain ⟨rfl, k, rfl⟩ := cut_stage (eB.symm.trans sA) (hlB.trans hA.symm)
  obtain ⟨-, k', -⟩ := cut_stage (eB'.symm.trans sR) rfl
  simp only [stateStage, Prod.mk.injEq] at k k'
  obtain ⟨rfl, rfl, rfl⟩ := k
  obtain ⟨-, rfl, rfl⟩ := k'
  have hp₂ : towerAfter u.length A' = p := by
    rcases Nat.lt_or_gt_of_ne hL.1 with hlt | hlt
    · exact ((stage_outside (t₀.symm.trans sA) (t₁'.symm.trans sA') rfl
        (hA.trans hA'.symm) (Or.inl (by omega)) hn bX bY).2.symm.trans hB)
    · exact ((stage_outside (t₀.symm.trans sA) (t₁'.symm.trans sA') rfl
        (hA.trans hA'.symm) (Or.inr (by simp [configBlock]; omega)) hn bX bY).2.symm.trans hB)
  obtain ⟨ht', lt'⟩ := hs'.exists_isLift (pre := A') (post := R') (post' := R') hA' hp₂
    (h := junctionBalance ls base L) (q := junctionBalance ls base L + q L)
    (q' := junctionBalance ls base L + q₁ L)
    (w := sideWord (configPieces u ls base ν W L))
    (w' := sideWord (configPieces u ls base ν W₁ L))
    (sA'.trans (by simp [stateStage, eP, qL.1])) (sR'.trans (by simp [stateStage, eP₁, qL.2]))
    hp hp'
  rcases Nat.lt_or_gt_of_ne hL.1 with hlt | hlt
  · exact (IsLift.eqUpToUnit_far (g₁ := topClass (junctionBalance ls base L) ht)
      (g₂ := topClass (junctionBalance ls base L) ht) (.refl _) hGG lt lG₁ lG lt' rfl
      (by simp; omega)).symm
  · exact IsLift.eqUpToUnit_far (u₁ := topClass (junctionBalance ls base L) ht)
      (u₂ := topClass (junctionBalance ls base L) ht) hGG (.refl _) lG lt' lt lG₁ rfl
      (by simp [configBlock]; omega)

end FoamCat

end
