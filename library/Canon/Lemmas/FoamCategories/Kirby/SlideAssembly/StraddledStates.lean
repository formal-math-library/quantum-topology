/-
The states of a turnback on its way with the cup of the turn kept at the mark.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PassSteps
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteJunctions

/-!
# States with the cup at the mark

In a band sum the further layers stand in the middle stage and the turnback that is born at a
mark has its cup in the junction next to them, on the side where the component leaves.  So the
coarse form of such a state is the cut tower in which the cup of the turn at the mark is not in
the middle word but in that junction.  The junction moves to the junction of the state of the way
followed, or preceded, by the cup, and the cup joins the middle word.

## Main definitions

* `FoamCat.TangleMarking.straddleLower`, `FoamCat.TangleMarking.straddleUpper`: the junctions.
* `FoamCat.TangleMarking.straddledTower`: the towers.
* `FoamCat.TangleMarking.markStage`: the stage of the cup alone.

## Main results

* `FoamCat.TangleMarking.IsBandSite.straddle_stack`: the junctions at the cut in two parts.
* `FoamCat.TangleMarking.IsBandSite.towerAfter_straddledTower`: the towers fit.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ}

/-- A level without words. -/
theorem straightLevel {w : List (TangleStrand r)} {A : List ℕ} (j : ℕ)
    (hA : A.length = w.length) :
    IsLevel w A A (fun _ => []) j ∧ sideWord (levelPieces w A A (fun _ => []) j) = [] := by
  refine ⟨⟨hA, hA, fun P x p q _ hp hq => ?_⟩, ?_⟩
  · obtain rfl := Option.some_injective _ (hp.symm.trans hq)
    simp [IsPointWord, wordAfter, Fits]
  · have e : levelPieces w A A (fun _ => []) j = A.map fun n => (n, []) := by
      refine List.ext_getElem? fun P => ?_
      rw [getElem?_levelPieces, List.getElem?_map]
      rcases hP : w[P]? with _ | x
      · rw [List.getElem?_eq_none_iff] at hP
        simp [List.getElem?_eq_none (show A.length ≤ P by omega)]
      · cases hx : A[P]? <;> simp [pointPiece, turnWord]
    rw [e, sideWord_straight]

/-- Pieces at the points of a level see the words at these points. -/
theorem levelPieces_congr_words {w : List (TangleStrand r)} {A B : List ℕ}
    {W W' : ℕ × ℕ → List PlanarPiece} {j : ℕ}
    (h : ∀ P x, w[P]? = some x → W (j, P) = W' (j, P)) :
    levelPieces w A B W j = levelPieces w A B W' j := by
  refine List.ext_getElem? fun P => ?_
  rw [getElem?_levelPieces, getElem?_levelPieces]
  rcases hx : w[P]? with _ | x
  · rfl
  · simp [h P x hx]

namespace TangleMarking

variable {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T) (m : Fin r → ℕ)
  (i : Fin r) (a P₀ x : ℕ) (e : Bool)

/-- The cup of the turn at the mark, where it lies above the cut (`b`) or below it. -/
def markCup (b : Bool) (Q : ℕ × ℕ) : List PlanarPiece :=
  if Q = M.point i ∧ M.runsUp Q = b then [.cup a] else []

/-- The words below the cut with the cup at the mark. -/
def straddleBelow (Q : ℕ × ℕ) : List PlanarPiece :=
  splitPointWord (M.runsUp Q) (M.turnBelow i a x e Q) (M.markCup i a false Q)

/-- The words above the cut with the cup at the mark. -/
def straddleAbove (Q : ℕ × ℕ) : List PlanarPiece :=
  splitPointWord (M.runsUp Q) (M.markCup i a true Q) (M.turnAbove i a x e Q)

/-- The multiplicities on both sides of the middle stage. -/
def straddleMid : List ℕ :=
  bif M.runsUp (M.point i) then M.midBelow m i x e else M.midAbove m i x e

/-- The junctions below the cut. -/
def straddleLower : ℕ → List (ℕ × List PlanarPiece) :=
  lowerPieces u T.layers (cableBase m) (M.reachedMultiplicity m i x) (M.straddleBelow i a x e)
    (M.straddleMid m i x e) (M.point i).1

/-- The junctions above the cut. -/
def straddleUpper : ℕ → List (ℕ × List PlanarPiece) :=
  upperPieces u T.layers (cableBase m) (M.reachedMultiplicity m i x) (M.straddleAbove i a x e)
    (M.straddleMid m i x e) (M.point i).1

/-- **The tower of a state with the cup at the mark**, `β` on the two bundles. -/
def straddledTower (q q' : ℕ → ℤ) (g : ℤ) (β : List PlanarPiece) : List TowerStage :=
  middleTower T.layers (cableBase m) (M.reachedMultiplicity m i x) (M.straddleLower m i a x e) q
    (0, g, (M.passRows m i a P₀ x e).middle β) (M.straddleUpper m i a x e) q' (M.point i).1

/-- The stage of the cup alone, above the middle stage (`b`) or below it. -/
def markStage (b : Bool) : TowerStage :=
  (0, 0, if M.runsUp (M.point i) = b then (M.passRows m i a P₀ x e).middle
    (M.ringWord m i a P₀ []) else [])

variable {M m i a P₀ x e}

/-- Off the level of the mark the junctions are those of the way. -/
theorem straddle_off {l : ℕ} (hl : l ≠ (M.point i).1) :
    M.straddleLower m i a x e l = M.passLower m i a x e l ∧
      M.straddleUpper m i a x e l = M.passUpper m i a x e l := by
  have hne : ∀ R, (l, R) ≠ M.point i := fun R e' => hl (congrArg Prod.fst e')
  constructor
  · simp only [straddleLower, passLower, lowerPieces, if_neg hl]
    exact levelPieces_congr_words fun P _ _ => by
      simp [straddleBelow, markCup, hne P, splitPointWord]
  · simp only [straddleUpper, passUpper, upperPieces, if_neg hl]
    exact levelPieces_congr_words fun P _ _ => by
      simp [straddleAbove, markCup, hne P, splitPointWord]

/-- The word on the bundles with the cup is the word between the stages of the cup. -/
theorem middle_ringWord_split (β : List PlanarPiece) :
    (M.passRows m i a P₀ x e).middle (M.ringWord m i a P₀ β) =
      (M.markStage m i a P₀ x e false).word ++ (M.passRows m i a P₀ x e).middle β ++
        (M.markStage m i a P₀ x e true).word := by
  simp only [markStage, TowerStage.word, ringWord, PassRows.middle]
  cases M.runsUp (M.point i) <;> simp

variable (h : M.IsBandSite m i a P₀) (hst : IsPassState (M.path i).length x e)

include h hst

/-- **The levels of the cup alone.** -/
theorem IsBandSite.markLevels :
    let w := levelWord u T.layers (M.point i).1
    IsLevel w (M.midBelow m i x e) (M.straddleMid m i x e) (M.markCup i a false) (M.point i).1 ∧
    IsLevel w (M.straddleMid m i x e) (M.midAbove m i x e) (M.markCup i a true) (M.point i).1 ∧
    sideWord (levelPieces w (M.midBelow m i x e) (M.straddleMid m i x e) (M.markCup i a false)
      (M.point i).1) = (M.markStage m i a P₀ x e false).word ∧
    sideWord (levelPieces w (M.straddleMid m i x e) (M.midAbove m i x e) (M.markCup i a true)
      (M.point i).1) = (M.markStage m i a P₀ x e true).word := by
  intro w
  obtain ⟨hl, el⟩ := h.middle_ringWord hst rfl
  cases hu : M.runsUp (M.point i) with
  | false =>
    have e₀ : M.markCup i a false = fun Q => if Q = M.point i then [PlanarPiece.cup a] else [] := by
      funext Q
      by_cases hQ : Q = M.point i <;> simp [markCup, hQ, hu]
    have e₁ : M.markCup i a true = fun _ => [] := by
      funext Q
      by_cases hQ : Q = M.point i <;> simp [markCup, hQ, hu]
    obtain ⟨hs, es⟩ := straightLevel (M.point i).1
      (show (M.midAbove m i x e).length = w.length by simp [midAbove, w])
    simp only [straddleMid, hu, cond_false, e₀, e₁, markStage, TowerStage.word]
    exact ⟨hl, hs, el.symm, by simpa using es⟩
  | true =>
    have e₀ : M.markCup i a true = fun Q => if Q = M.point i then [PlanarPiece.cup a] else [] := by
      funext Q
      by_cases hQ : Q = M.point i <;> simp [markCup, hQ, hu]
    have e₁ : M.markCup i a false = fun _ => [] := by
      funext Q
      by_cases hQ : Q = M.point i <;> simp [markCup, hQ, hu]
    obtain ⟨hs, es⟩ := straightLevel (M.point i).1
      (show (M.midBelow m i x e).length = w.length by simp [midBelow, w])
    simp only [straddleMid, hu, cond_true, e₀, e₁, markStage, TowerStage.word]
    exact ⟨hs, hl, by simpa using es, el.symm⟩

/-- **The junctions at the cut are those of the way stacked with the levels of the cup.** -/
theorem IsBandSite.straddle_stack :
    let j := (M.point i).1
    let w := levelWord u T.layers j
    let A := belowMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i x) j
    let B := aboveMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i x) j
    (IsLevel w A (M.straddleMid m i x e) (M.straddleBelow i a x e) j ∧
      IsLevel w (M.straddleMid m i x e) B (M.straddleAbove i a x e) j) ∧
    M.straddleLower m i a x e j = stackPieces (M.passLower m i a x e j)
      (levelPieces w (M.midBelow m i x e) (M.straddleMid m i x e) (M.markCup i a false) j) ∧
    M.straddleUpper m i a x e j = stackPieces
      (levelPieces w (M.straddleMid m i x e) (M.midAbove m i x e) (M.markCup i a true) j)
      (M.passUpper m i a x e j) ∧
    WordMove A.sum (sideWord (M.straddleLower m i a x e j))
      (sideWord (M.passLower m i a x e j) ++ (M.markStage m i a P₀ x e false).word) ∧
    WordMove (M.straddleMid m i x e).sum (sideWord (M.straddleUpper m i a x e j))
      ((M.markStage m i a P₀ x e true).word ++ sideWord (M.passUpper m i a x e j)) := by
  intro j w A B
  obtain ⟨l₀, l₁, e₀, e₁⟩ := h.markLevels hst
  have hlo := (h.isCutConfig hst).lower _ le_rfl
  have hhi := (h.isCutConfig hst).upper _ le_rfl h.lt.le
  simp only [if_true] at hlo hhi
  obtain ⟨s₀, t₀⟩ := levelPieces_stack hlo l₀
  obtain ⟨s₁, t₁⟩ := levelPieces_stack l₁ hhi
  have hu : ∀ P z, w[P]? = some z → M.runsUp (j, P) = z.2 := fun P z hz => by
    simp [runsUp, show (levelWord u T.layers j)[P]? = _ from hz]
  have c₀ : M.straddleLower m i a x e j = levelPieces w A (M.straddleMid m i x e)
      (fun Q => (w[Q.2]?).elim [] fun z =>
        splitPointWord z.2 (M.turnBelow i a x e Q) (M.markCup i a false Q)) j := by
    simp only [straddleLower, lowerPieces, if_true, j]
    exact levelPieces_congr_words fun P z hz => by
      simp [straddleBelow, hu P z hz, show w[P]? = _ from hz, j]
  have c₁ : M.straddleUpper m i a x e j = levelPieces w (M.straddleMid m i x e) B
      (fun Q => (w[Q.2]?).elim [] fun z =>
        splitPointWord z.2 (M.markCup i a true Q) (M.turnAbove i a x e Q)) j := by
    simp only [straddleUpper, upperPieces, if_true, j]
    exact levelPieces_congr_words fun P z hz => by
      simp [straddleAbove, hu P z hz, show w[P]? = _ from hz, j]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨s₀.1, s₀.2.1, fun P z p q hz hp hq => ?_⟩
    have := s₀.2.2 P z p q hz hp hq
    simp only [show (levelWord u T.layers (M.point i).1)[P]? = some z from hz,
      Option.elim_some] at this
    simpa [straddleBelow, hu P z hz] using this
  · refine ⟨s₁.1, s₁.2.1, fun P z p q hz hp hq => ?_⟩
    have := s₁.2.2 P z p q hz hp hq
    simp only [show (levelWord u T.layers (M.point i).1)[P]? = some z from hz,
      Option.elim_some] at this
    simpa [straddleAbove, hu P z hz] using this
  · rw [c₀, t₀]
    simp [passLower, lowerPieces, w, j]
  · rw [c₁, t₁]
    simp [passUpper, upperPieces, w, j]
  · rw [c₀, ← e₀]
    simpa [passLower, lowerPieces, w, j] using wordMove_splitLevel hlo l₀
  · rw [c₁, ← e₁]
    simpa [passUpper, upperPieces, w, j] using wordMove_splitLevel l₁ hhi

/-- **The states are cut configurations.** -/
theorem IsBandSite.isCutConfig_straddle :
    IsCutConfig u T.layers (cableBase m) (M.reachedMultiplicity m i x)
      (M.straddleBelow i a x e) (M.straddleAbove i a x e) (M.straddleMid m i x e)
      (M.straddleMid m i x e) (M.point i).1 := by
  obtain ⟨⟨hlo, hhi⟩, -⟩ := h.straddle_stack hst
  have hc := h.isCutConfig hst
  refine ⟨hc.pos, hc.lt, fun l hl => ?_, fun l hl hl' => ?_⟩ <;>
    rcases eq_or_ne l (M.point i).1 with rfl | hne
  · simpa using hlo
  · obtain ⟨d₁, d₂, d₃⟩ := hc.lower l hl
    rw [if_neg hne] at d₂ d₃ ⊢
    refine ⟨d₁, d₂, fun P y p q hy hp hq => ?_⟩
    have : (l, P) ≠ M.point i := fun e' => hne (congrArg Prod.fst e')
    simpa [straddleBelow, markCup, this, splitPointWord] using d₃ P y p q hy hp hq
  · simpa using hhi
  · obtain ⟨d₁, d₂, d₃⟩ := hc.upper l hl hl'
    rw [if_neg hne] at d₁ d₃ ⊢
    refine ⟨d₁, d₂, fun P y p q hy hp hq => ?_⟩
    have : (l, P) ≠ M.point i := fun e' => hne (congrArg Prod.fst e')
    simpa [straddleAbove, markCup, this, splitPointWord] using d₃ P y p q hy hp hq

/-- The strands of the two bundles in the middle stage. -/
theorem IsBandSite.planar_straddleMiddle {β : List PlanarPiece}
    (hβ : IsPlanarWord (M.siteOffset m i (P₀ + 2) - M.siteOffset m i P₀)
      (M.siteOffset m i (P₀ + 2) - M.siteOffset m i P₀) β) :
    IsPlanarWord (M.straddleMid m i x e).sum (M.straddleMid m i x e).sum
      ((M.passRows m i a P₀ x e).middle β) := by
  obtain ⟨n, e₁, e₂, -, en⟩ := h.exists_siteWidth
  rw [← en] at hβ
  obtain ⟨el, -⟩ := h.midBelow_eq_midAbove (x := x) (e := e)
  have eo : (sideTops (M.passRows m i a P₀ x e).lowLeft).sum =
      ((M.straddleMid m i x e).take P₀).sum := by
    rw [show (sideTops (M.passRows m i a P₀ x e).lowLeft).sum =
      ((M.midBelow m i x e).take P₀).sum by
        rw [← h.tops_passLower hst]
        simp [passRows, List.map_take]]
    cases hu : M.runsUp (M.point i) <;> simp [straddleMid, hu, el]
  have s : (M.straddleMid m i x e).sum = ((M.straddleMid m i x e).take P₀).sum +
      (n + ((M.straddleMid m i x e).drop (P₀ + 2)).sum) := by
    have s₁ := congrArg List.sum (eq_take_pair_drop (h.getElem?_midBelow hst (Or.inl rfl))
      (h.getElem?_midBelow hst (Or.inr rfl)))
    have s₂ := congrArg List.sum (eq_take_pair_drop (h.getElem?_midAbove hst (Or.inl rfl))
      (h.getElem?_midAbove hst (Or.inr rfl)))
    simp only [List.sum_append, List.sum_cons, IsBandSite.siteWidth, IsBandSite.siteWidth']
      at s₁ s₂ e₁ e₂
    cases hu : M.runsUp (M.point i) <;>
      simp only [hu, Bool.false_eq_true, if_false, if_true, Nat.add_zero] at e₁ e₂ <;>
      simp only [straddleMid, hu, cond_false, cond_true] <;> omega
  have f := hβ.fits.pad ((M.straddleMid m i x e).drop (P₀ + 2)).sum
  rw [PassRows.middle, eo, s]
  refine ⟨f.move _, by rw [wordCrossings_move, hβ.crossings], ?_⟩
  rw [f.wordAfter_move, hβ.fits.wordAfter_pad, hβ.after]

/-- **The towers fit.** -/
theorem IsBandSite.towerAfter_straddledTower {β : List PlanarPiece}
    (hβ : IsPlanarWord (M.siteOffset m i (P₀ + 2) - M.siteOffset m i P₀)
      (M.siteOffset m i (P₀ + 2) - M.siteOffset m i P₀) β) (q q' : ℕ → ℤ) (g : ℤ) :
    towerAfter u.length (M.straddledTower m i a P₀ x e q q' g β) = v.length :=
  ((h.isCutConfig_straddle hst).isMiddle rfl T.isPath
    (γ := (0, g, (M.passRows m i a P₀ x e).middle β))
    (h.planar_straddleMiddle hst hβ).after).towerAfter_eq

end TangleMarking

end FoamCat

end
