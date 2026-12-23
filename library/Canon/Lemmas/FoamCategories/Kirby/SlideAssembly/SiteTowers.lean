/-
The towers of two bundles at a level without a turnback, and the ends of the way.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PassStates
import Canon.Lemmas.FoamCategories.Kirby.Windows.RunDots
import Canon.Lemmas.FoamCategories.Kirby.Windows.TurnEnds

/-!
# Two bundles without a turnback

A cable with a word on the bundles of a site in the middle stage of the level is a tower of three
planar stages between cables.  So are the two ends of the way of a turnback: at the start the
turnback stands at the mark on the side of the first segment, at the end on the other side, with
two parallels more all round.  Each differs from the tower without turnback in these stages only,
and there its junctions are straight but for the one piece at the mark.

## Main definitions

* `FoamCat.TangleMarking.siteTower`: a word on two bundles in a cable cut at their level.
* `FoamCat.TangleMarking.siteOffset`: the strands to the left of a place of the level.

## Main results

* `FoamCat.sideWord_levelPieces_single`: a junction with one piece.
* `FoamCat.TangleMarking.IsBandSite.exists_siteWindow`: the window of the tower.
* `FoamCat.TangleMarking.IsBandSite.exists_startWindow`,
  `FoamCat.TangleMarking.IsBandSite.exists_endWindow`: the windows at the two ends of the way.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

/-- **A level with one piece**: the word is that piece, moved past the strands on its left. -/
theorem sideWord_levelPieces_single {r : ℕ} {w : List (TangleStrand r)} {A B : List ℕ}
    {W : ℕ × ℕ → List PlanarPiece} {j p : ℕ} (h : IsLevel w A B W j) (hp : p < w.length)
    (hW : ∀ P, P < w.length → P ≠ p → W (j, P) = []) :
    ∃ x a b, w[p]? = some x ∧ A[p]? = some a ∧ B[p]? = some b ∧ IsPointWord x.2 a b (W (j, p)) ∧
      sideWord (levelPieces w A B W j) =
        (pointPiece x.2 a b (W (j, p))).2.map (PlanarPiece.move (A.take p).sum) := by
  obtain ⟨x, a, b, hx, ha, hb, e, hw⟩ := h.getElem hp
  refine ⟨x, a, b, hx, ha, hb, hw, ?_⟩
  have straight : ∀ P, P ≠ p → ∀ q, (levelPieces w A B W j)[P]? = some q → q.2 = [] := by
    intro P hP q hq
    have hlt : P < w.length := by
      rw [← h.length_levelPieces]
      exact (List.getElem?_eq_some_iff.1 hq).1
    obtain ⟨y, a', b', -, -, -, e', -⟩ := h.getElem hlt
    rw [hW P hlt hP] at e'
    obtain rfl := Option.some_injective _ (hq.symm.trans e')
    cases y.2 <;> simp [pointPiece, turnWord]
  set L := levelPieces w A B W j
  obtain ⟨hlt, ep⟩ := List.getElem?_eq_some_iff.1 e
  have hL : L = ((L.take p).map Prod.fst).map (fun n => (n, [])) ++
      (a, (pointPiece x.2 a b (W (j, p))).2) :: ((L.drop (p + 1)).map Prod.fst).map
        fun n => (n, []) := by
    have key : ∀ l : List (ℕ × List PlanarPiece), (∀ q ∈ l, q.2 = []) →
        (l.map Prod.fst).map (fun n => (n, ([] : List PlanarPiece))) = l := fun l hl => by
      rw [List.map_map]
      exact (List.map_congr_left fun q hq => Prod.ext (by rfl) (hl q hq).symm).trans (List.map_id l)
    rw [key _ fun q hq => ?_, key _ fun q hq => ?_]
    · conv_lhs => rw [← List.take_append_drop p L, List.drop_eq_getElem_cons hlt, ep]
      rfl
    · obtain ⟨P, hP⟩ := List.mem_iff_getElem?.1 hq
      rw [List.getElem?_drop] at hP
      exact straight _ (by omega) q hP
    · obtain ⟨P, hP⟩ := List.mem_iff_getElem?.1 hq
      rw [List.getElem?_take] at hP
      split at hP
      exacts [straight _ (by omega) q hP, by simp at hP]
  rw [hL, sideWord_padded]
  congr 2
  rw [List.map_take, show L.map Prod.fst = A from h.spec.2.1]

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T) (m : Fin r → ℕ)
  (i : Fin r) (P₀ : ℕ)

/-- The strands to the left of a place of the level of the mark, in the cable. -/
def siteOffset (P : ℕ) : ℕ :=
  (((levelWord u T.layers (M.point i).1).take P).map fun y => cableBase m y.1).sum

/-- The parallels of the points of the level of the mark, in the cable. -/
def siteLevel : List ℕ := (levelWord u T.layers (M.point i).1).map fun y => cableBase m y.1

/-- **A word on two bundles in the cable**, cut at the level of the mark. -/
def siteTower (q q' : ℕ → ℤ) (g : ℤ) (β : List PlanarPiece) : List TowerStage :=
  middleTower T.layers (cableBase m) (segmentBase T.layers m)
    (lowerPieces u T.layers (cableBase m) (segmentBase T.layers m) (fun _ => []) (M.siteLevel m i)
      (M.point i).1) q
    (0, g, β.map (PlanarPiece.move (M.siteOffset m i P₀)))
    (upperPieces u T.layers (cableBase m) (segmentBase T.layers m) (fun _ => []) (M.siteLevel m i)
      (M.point i).1) q' (M.point i).1

variable {M m i P₀}

/-- Without turns the cable is a configuration with straight junctions. -/
theorem isConfig_straight (M : TangleMarking T) (m : Fin r → ℕ) (i : Fin r) :
    IsConfig u T.layers (cableBase m) (segmentBase T.layers m) fun _ => [] := by
  have h := M.isConfig_turns (m := m) (α := ⟨i, 0, 0, 0⟩) (β := ⟨i, 0, 0, 0⟩)
    ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩ ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  have e : M.turnWords (⟨i, 0, 0, 0⟩ : Turn r) ⟨i, 0, 0, 0⟩ = fun _ => [] := by
    funext Q
    simp [turnWords, turnCap, turnCup]
  have e' : M.turnMultiplicity m (⟨i, 0, 0, 0⟩ : Turn r) ⟨i, 0, 0, 0⟩ =
      segmentBase T.layers m := by
    funext s
    simp [turnMultiplicity, turnExtra]
  rwa [e, e'] at h

/-- Both sides of the level of the mark carry the parallels of the cable. -/
theorem multiplicities_siteLevel (hpos : 0 < (M.point i).1)
    (hlt : (M.point i).1 < T.layers.length) :
    belowMultiplicities u T.layers (cableBase m) (segmentBase T.layers m) (M.point i).1 =
        M.siteLevel m i ∧
      aboveMultiplicities u T.layers (cableBase m) (segmentBase T.layers m) (M.point i).1 =
        M.siteLevel m i := by
  set j := (M.point i).1 with hj
  obtain ⟨j', hj'⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have h := M.isConfig_straight m i j hlt.le
  constructor <;> refine List.ext_getElem? fun P => ?_ <;>
    rcases hy : (levelWord u T.layers j)[P]? with _ | y
  · rw [List.getElem?_eq_none_iff] at hy
    rw [List.getElem?_eq_none (by rw [h.1]; exact hy),
      List.getElem?_eq_none (by simpa [siteLevel, ← hj] using hy)]
  · rw [hj'] at hlt hy ⊢
    obtain ⟨t, t', σ, σ', g, g', c₁, c₂, -, -, -, -, hν⟩ := exists_pointSegments T.isPath hlt hy
    rw [(hν _ _).1]
    simp [siteLevel, ← hj, hj', hy, segmentBase, g, c₁]
  · rw [List.getElem?_eq_none_iff] at hy
    rw [List.getElem?_eq_none (by rw [h.2.1]; exact hy),
      List.getElem?_eq_none (by simpa [siteLevel, ← hj] using hy)]
  · rw [hj'] at hlt hy ⊢
    obtain ⟨t, t', σ, σ', g, g', c₁, c₂, -, -, -, -, hν⟩ := exists_pointSegments T.isPath hlt hy
    rw [(hν _ _).2]
    simp [siteLevel, ← hj, hj', hy, segmentBase, g', c₂]

/-- The cable is a cut configuration. -/
theorem isCutConfig_straight (hpos : 0 < (M.point i).1) (hlt : (M.point i).1 < T.layers.length) :
    IsCutConfig u T.layers (cableBase m) (segmentBase T.layers m) (fun _ => []) (fun _ => [])
      (M.siteLevel m i) (M.siteLevel m i) (M.point i).1 := by
  obtain ⟨e₁, e₂⟩ := M.multiplicities_siteLevel (m := m) hpos hlt
  have h := M.isConfig_straight m i
  have hj := h _ hlt.le
  rw [e₁, e₂] at hj
  exact h.isCutConfig hpos hlt (fun _ _ => rfl) (fun _ _ => rfl) (e₁ ▸ hj) (e₂ ▸ hj)

/-- The piece of the turnback at the mark. -/
theorem exists_markStrand (M : TangleMarking T) (i : Fin r) :
    ∃ y, (levelWord u T.layers (M.point i).1)[(M.point i).2]? = some y ∧ y.1 = some i ∧
      M.runsUp (M.point i) = y.2 := by
  have hL := M.one_lt_length_path i
  obtain ⟨σ, hσ, hc, ht, -⟩ := M.exists_pathSegment i (x := 0) (by omega)
  have hs := strand_of_end T.isPath hσ (Q := M.point i)
    (Or.inl (ht.trans (M.pathPoint_zero i)))
  exact ⟨_, hs, hc, by simp [runsUp, hs]⟩

/-- The towers of the cable with two parallels more on the component may be taken over the
colours of the cable. -/
theorem siteTower_update (M : TangleMarking T) (m : Fin r → ℕ) (i : Fin r) (P₀ : ℕ)
    (q q' : ℕ → ℤ) (g : ℤ) (β : List PlanarPiece) :
    let m' := Function.update m i (m i + 2)
    M.siteTower m' i P₀ q q' g β =
      middleTower T.layers (cableBase m) (segmentBase T.layers m')
        (lowerPieces u T.layers (cableBase m) (segmentBase T.layers m') (fun _ => [])
          (M.siteLevel m' i) (M.point i).1) q
        (0, g, β.map (PlanarPiece.move (M.siteOffset m' i P₀)))
        (upperPieces u T.layers (cableBase m) (segmentBase T.layers m') (fun _ => [])
          (M.siteLevel m' i) (M.point i).1) q' (M.point i).1 := by
  intro m'
  have side : ∀ l, belowMultiplicities u T.layers (cableBase m') (segmentBase T.layers m') l =
      belowMultiplicities u T.layers (cableBase m) (segmentBase T.layers m') l ∧
      aboveMultiplicities u T.layers (cableBase m') (segmentBase T.layers m') l =
      aboveMultiplicities u T.layers (cableBase m) (segmentBase T.layers m') l := fun l => by
    rcases le_or_gt l T.layers.length with hl | hl
    · exact sideMultiplicities_base _ hl
    · obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      constructor
      · rfl
      · simp [aboveMultiplicities, levelWord, List.getElem?_eq_none (show T.layers.length ≤ l by
          omega), List.getElem?_eq_none (show T.layers.length ≤ l + 1 by omega)]
  have stage : ∀ P q, stateTower T.layers (cableBase m') (segmentBase T.layers m') P q =
      stateTower T.layers (cableBase m) (segmentBase T.layers m') P q := fun P q =>
    List.flatMap_congr fun l _ => by
      simp [stateLevel, stateStage, junctionBalance,
        oddCrossings_congr (ls := T.layers) fun c => (odd_cableBase_update (m := m) i c).symm, m']
  have low : lowerPieces u T.layers (cableBase m') (segmentBase T.layers m') (fun _ => [])
      (M.siteLevel m' i) (M.point i).1 = lowerPieces u T.layers (cableBase m)
        (segmentBase T.layers m') (fun _ => []) (M.siteLevel m' i) (M.point i).1 := by
    funext l
    simp only [lowerPieces, (side l).1, (side l).2]
  have up : upperPieces u T.layers (cableBase m') (segmentBase T.layers m') (fun _ => [])
      (M.siteLevel m' i) (M.point i).1 = upperPieces u T.layers (cableBase m)
        (segmentBase T.layers m') (fun _ => []) (M.siteLevel m' i) (M.point i).1 := by
    funext l
    simp only [upperPieces, (side l).1, (side l).2]
  simp only [siteTower, middleTower, stage, low, up]

variable {a : ℕ} (h : M.IsBandSite m i a P₀)

include h

/-- The parallels of the site are those of the cable, two more at the mark. -/
theorem IsBandSite.siteBelow_eq {P : ℕ} (hP : P = P₀ ∨ P = P₀ + 1) :
    ∃ y, (levelWord u T.layers (M.point i).1)[P]? = some y ∧
      M.siteBelow m i P = cableBase m y.1 + (if P = (M.point i).2 ∧ y.2 = false then 2 else 0) ∧
      M.siteAbove m i P = cableBase m y.1 + if P = (M.point i).2 ∧ y.2 = true then 2 else 0 := by
  have hlt : P < (levelWord u T.layers (M.point i).1).length := by
    have := h.inRange
    omega
  refine ⟨_, List.getElem?_eq_getElem hlt, ?_, ?_⟩ <;>
    simp [siteBelow, siteAbove, midBelow, midAbove, List.getD, hlt, midMultiplicity]

/-- The middle word of an end of the way sits where the middle word of the cable does. -/
theorem IsBandSite.middle_offset {x : ℕ} {e : Bool} {m' : Fin r → ℕ}
    (hst : IsPassState (M.path i).length x e)
    (hmid : ∀ P, P < P₀ → (M.midBelow m i x e)[P]? = (M.siteLevel m' i)[P]?)
    (β : List PlanarPiece) :
    (M.passRows m i a P₀ x e).middle β = β.map (PlanarPiece.move (M.siteOffset m' i P₀)) := by
  have e₀ : (sideTops (M.passRows m i a P₀ x e).lowLeft).sum =
      ((M.midBelow m i x e).take P₀).sum := by
    rw [← h.tops_passLower hst]
    simp [passRows, List.map_take]
  rw [PassRows.middle, e₀, siteOffset, List.map_take]
  congr 3
  refine List.ext_getElem? fun P => ?_
  rw [List.getElem?_take, List.getElem?_take]
  split
  · next hP => exact hmid P hP
  · rfl

/-- **The tower without turnback** and its window at the cut. -/
theorem IsBandSite.exists_siteWindow (q q' : ℕ → ℤ) (g : ℤ) (β : List PlanarPiece) :
    ∃ (pre post : List TowerStage) (X Z : TowerStage),
      pre.length = 2 * (M.point i).1 ∧ X.word = [] ∧ Z.word = [] ∧
      X.hShift = 0 ∧ Z.hShift = 0 ∧ X.qShift = q (M.point i).1 ∧ Z.qShift = q' (M.point i).1 ∧
      M.siteTower m i P₀ q q' g β = pre ++
        ([X, (0, g, β.map (PlanarPiece.move (M.siteOffset m i P₀))), Z] ++ post) := by
  obtain ⟨pre, post, hl, -, e, -⟩ := middleTower_surgery_middle
    (γ := (0, g, β.map (PlanarPiece.move (M.siteOffset m i P₀))))
    (γ₁ := (0, g, β.map (PlanarPiece.move (M.siteOffset m i P₀))))
    (μ := segmentBase T.layers m) (base := cableBase m)
    (P := lowerPieces u T.layers (cableBase m) (segmentBase T.layers m) (fun _ => [])
      (M.siteLevel m i) (M.point i).1)
    (Q := lowerPieces u T.layers (cableBase m) (segmentBase T.layers m) (fun _ => [])
      (M.siteLevel m i) (M.point i).1) (q := q) (s := q)
    (P' := upperPieces u T.layers (cableBase m) (segmentBase T.layers m) (fun _ => [])
      (M.siteLevel m i) (M.point i).1)
    (Q' := upperPieces u T.layers (cableBase m) (segmentBase T.layers m) (fun _ => [])
      (M.siteLevel m i) (M.point i).1) (q' := q') (s' := q') h.lt
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  have hc := M.isCutConfig_straight (m := m) h.pos h.lt
  have hp : (M.point i).2 < (levelWord u T.layers (M.point i).1).length := by
    have := h.inRange
    rcases h.mark with e | e <;> omega
  have hj : (M.point i).1 ≠ 0 := h.pos.ne'
  refine ⟨pre, post, _, _, hl, ?_, ?_, ?_, ?_, ?_, ?_, e⟩
  · obtain ⟨x, _, _, -, -, -, -, e⟩ :=
      sideWord_levelPieces_single (hc.lower _ le_rfl) hp fun _ _ _ => rfl
    refine e.trans ?_
    cases x.2 <;> simp [pointPiece, turnWord]
  · obtain ⟨x, _, _, -, -, -, -, e⟩ :=
      sideWord_levelPieces_single (hc.upper _ le_rfl h.lt.le) hp fun _ _ _ => rfl
    refine e.trans ?_
    cases x.2 <;> simp [pointPiece, turnWord]
  all_goals simp [stateStage, TowerStage.hShift, TowerStage.qShift, junctionBalance, hj]

/-- **The start of the way**: the cable with the turnback at the mark on the side of the first
segment. -/
theorem IsBandSite.exists_startWindow (q q' : ℕ → ℤ) (g g₁ : ℤ) (β β₀ : List PlanarPiece) :
    ∃ (pre post : List TowerStage) (X Z X₀ Z₀ : TowerStage) (up : Bool),
      pre.length = 2 * (M.point i).1 ∧ M.runsUp (M.point i) = up ∧
      X₀.word = [] ∧ Z₀.word = [] ∧ X.hShift = X₀.hShift ∧ Z.hShift = Z₀.hShift ∧
      X.qShift = X₀.qShift ∧ Z.qShift = Z₀.qShift ∧
      X.word = (if up then [] else
        (pointPiece false (m i) (m i + 2) [PlanarPiece.cap a]).2.map
          (PlanarPiece.move (M.siteOffset m i (M.point i).2))) ∧
      Z.word = (if up then
        [PlanarPiece.cap a].map (PlanarPiece.move (M.siteOffset m i (M.point i).2)) else []) ∧
      M.passTower m i a P₀ 0 true q q' g β = pre ++
        ([X, (0, g, β.map (PlanarPiece.move (M.siteOffset m i P₀))), Z] ++ post) ∧
      M.siteTower m i P₀ q q' g₁ β₀ = pre ++
        ([X₀, (0, g₁, β₀.map (PlanarPiece.move (M.siteOffset m i P₀))), Z₀] ++ post) := by
  have hst : IsPassState (M.path i).length 0 true := by
    have := M.one_lt_length_path i
    simp [IsPassState]
    omega
  obtain ⟨y, hy, hyi, hup⟩ := M.exists_markStrand i
  set j := (M.point i).1 with hj
  have hν : M.reachedMultiplicity m i 0 = segmentBase T.layers m := by
    funext s
    simp [reachedMultiplicity]
  have hW : ∀ Q, Q ≠ M.point i → M.turnBelow i a 0 true Q = [] ∧ M.turnAbove i a 0 true Q = [] :=
    fun Q hQ => by simp [turnBelow, turnAbove, M.pathPoint_zero i, hQ]
  have hne : ∀ {l} R, l ≠ j → (l, R) ≠ M.point i := fun R hl e => hl (by rw [hj, ← e])
  have hmid : ∀ P, P ≠ (M.point i).2 → (M.midBelow m i 0 true)[P]? = (M.siteLevel m i)[P]? ∧
      (M.midAbove m i 0 true)[P]? = (M.siteLevel m i)[P]? := fun P hP => by
    simp [midBelow, midAbove, siteLevel, midMultiplicity, hP]
  have hmiddle : (M.passRows m i a P₀ 0 true).middle β =
      β.map (PlanarPiece.move (M.siteOffset m i P₀)) :=
    h.middle_offset hst (fun P hP => (hmid P (by rcases h.mark with e | e <;> omega)).1) β
  obtain ⟨pre, post, hl, -, e₁, e₂⟩ := middleTower_surgery_middle
    (γ := (0, g, β.map (PlanarPiece.move (M.siteOffset m i P₀))))
    (γ₁ := (0, g₁, β₀.map (PlanarPiece.move (M.siteOffset m i P₀))))
    (μ := segmentBase T.layers m) (base := cableBase m)
    (P := M.passLower m i a 0 true)
    (Q := lowerPieces u T.layers (cableBase m) (segmentBase T.layers m) (fun _ => [])
      (M.siteLevel m i) j) (q := q) (s := q)
    (P' := M.passUpper m i a 0 true)
    (Q' := upperPieces u T.layers (cableBase m) (segmentBase T.layers m) (fun _ => [])
      (M.siteLevel m i) j) (q' := q') (s' := q') h.lt
    (fun l hl => by
      simp only [passLower, lowerPieces, levelPieces, if_neg hl.ne, hν,
        (hW _ (hne _ hl.ne)).1]
      simp [if_neg hl.ne, j])
    (fun _ _ => rfl)
    (fun l hl => by
      simp only [passUpper, upperPieces, levelPieces, if_neg hl.ne', hν,
        (hW _ (hne _ hl.ne')).2]
      simp [if_neg hl.ne', j]) fun _ _ => rfl
  obtain ⟨pre', post', X₀, Z₀, hl', hX₀, hZ₀, -, -, -, -, e₀⟩ := h.exists_siteWindow q q' g₁ β₀
  obtain ⟨rfl, hh⟩ := List.append_inj (e₂.symm.trans e₀) (hl.trans hl'.symm)
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hh
  obtain ⟨eX, -, eZ, -⟩ := hh
  subst eX eZ
  have hc := h.isCutConfig hst
  have hp : (M.point i).2 < (levelWord u T.layers j).length := (List.getElem?_eq_some_iff.1 hy).1
  obtain ⟨y₁, A, C, hy₁, hA, hC, -, eX⟩ := sideWord_levelPieces_single (hc.lower _ le_rfl) hp
    fun P _ hP => (hW _ fun e => hP (by rw [← e])).1
  obtain ⟨y₂, C', B, hy₂, hC', hB, -, eZ⟩ := sideWord_levelPieces_single
    (hc.upper _ le_rfl h.lt.le) hp fun P _ hP => (hW _ fun e => hP (by rw [← e])).2
  obtain rfl := Option.some_injective _ (hy.symm.trans hy₁)
  obtain rfl := Option.some_injective _ (hy.symm.trans hy₂)
  obtain ⟨b₁, b₂⟩ := M.multiplicities_siteLevel (m := m) h.pos h.lt
  simp only [if_true] at hC hC' eX eZ
  rw [hν, b₁] at hA
  rw [hν, b₂] at hB
  simp only [siteLevel, ← hj, List.getElem?_map, hy, Option.map_some, Option.some.injEq] at hA hB
  simp only [midBelow, midAbove, ← hj, List.getElem?_mapIdx, hy, Option.map_some,
    Option.some.injEq] at hC hC'
  have off : ((M.midAbove m i 0 true).take (M.point i).2).sum =
      M.siteOffset m i (M.point i).2 := by
    rw [siteOffset, List.map_take]
    congr 1
    refine List.ext_getElem? fun P => ?_
    rw [List.getElem?_take, List.getElem?_take]
    split
    · next hP =>
      rw [(hmid P hP.ne).2]
      rfl
    · rfl
  refine ⟨pre, post, stateStage T.layers (cableBase m) (M.passLower m i a 0 true) q j,
    stateStage T.layers (cableBase m) (M.passUpper m i a 0 true) q' j, _, _, y.2, hl, hup, hX₀,
    hZ₀, rfl, rfl, rfl, rfl, ?_, ?_, ?_, e₂⟩
  · simp only [stateStage, TowerStage.word, passLower, lowerPieces, if_true, j]
    refine eX.trans ?_
    simp only [turnBelow, M.pathPoint_zero i, Prod.mk.eta, true_and, hup, hν, b₁, forall_const]
    rw [show ((M.siteLevel m i).take (M.point i).2).sum = M.siteOffset m i (M.point i).2 from
      by rw [siteOffset, siteLevel, List.map_take]]
    have hm : M.midMultiplicity m i 0 true (j, (M.point i).2) y.1 = m i := by
      simp [midMultiplicity, hyi, cableBase]
    rw [hm] at hC
    rw [hyi] at hA
    cases hy2 : y.2
    · simp [hy2, ← hA, ← hC, cableBase, pointPiece]
    · simp [pointPiece]
  · simp only [stateStage, TowerStage.word, passUpper, upperPieces, if_true, j]
    refine eZ.trans ?_
    simp only [turnAbove, M.pathPoint_zero i, Prod.mk.eta, true_and, hup, off]
    cases hy2 : y.2 <;> simp [pointPiece, turnWord]
  · rw [passTower, hν, hmiddle]
    exact e₁

/-- **The end of the way**: the cable with two parallels more on the component and the turnback at
the mark on the side of the last segment. -/
theorem IsBandSite.exists_endWindow (q q' : ℕ → ℤ) (g g₁ : ℤ) (β β₀ : List PlanarPiece) :
    let m' := Function.update m i (m i + 2)
    ∃ (pre post : List TowerStage) (X Z X₀ Z₀ : TowerStage) (up : Bool),
      pre.length = 2 * (M.point i).1 ∧ M.runsUp (M.point i) = up ∧
      X₀.word = [] ∧ Z₀.word = [] ∧ X.hShift = X₀.hShift ∧ Z.hShift = Z₀.hShift ∧
      X.qShift = X₀.qShift ∧ Z.qShift = Z₀.qShift ∧
      X.word = (if up then
        [PlanarPiece.cap a].map (PlanarPiece.move (M.siteOffset m' i (M.point i).2)) else []) ∧
      Z.word = (if up then [] else
        (pointPiece false (m i) (m i + 2) [PlanarPiece.cap a]).2.map
          (PlanarPiece.move (M.siteOffset m' i (M.point i).2))) ∧
      M.passTower m i a P₀ (M.path i).length false q q' g β = pre ++
        ([X, (0, g, β.map (PlanarPiece.move (M.siteOffset m' i P₀))), Z] ++ post) ∧
      M.siteTower m' i P₀ q q' g₁ β₀ = pre ++
        ([X₀, (0, g₁, β₀.map (PlanarPiece.move (M.siteOffset m' i P₀))), Z₀] ++ post) := by
  intro m'
  have h1 := M.one_lt_length_path i
  set L := (M.path i).length with hL
  have hst : IsPassState L L false := by
    simp [IsPassState]
    omega
  have h' : M.IsBandSite m' i a P₀ :=
    ⟨h.place_le.trans (by simp [m']), h.pos, h.lt, h.inRange, h.mark, h.off⟩
  obtain ⟨y, hy, hyi, hup⟩ := M.exists_markStrand i
  set j := (M.point i).1 with hj
  have hν : M.reachedMultiplicity m i L = segmentBase T.layers m' := by
    funext s
    simp [reachedMultiplicity, hL, m', ← M.segmentBase_full (m := m) i s]
  have end_ : M.pathPoint i L = M.point i := by
    rw [hL, M.pathPoint_length i, M.pathPoint_zero i]
  have hW : ∀ Q, Q ≠ M.point i →
      M.turnBelow i a L false Q = [] ∧ M.turnAbove i a L false Q = [] :=
    fun Q hQ => by simp [turnBelow, turnAbove, end_, hQ]
  have hne : ∀ {l} R, l ≠ j → (l, R) ≠ M.point i := fun R hl e => hl (by rw [hj, ← e])
  have hmid : ∀ P, P ≠ (M.point i).2 →
      (M.midBelow m i L false)[P]? = (M.siteLevel m' i)[P]? ∧
      (M.midAbove m i L false)[P]? = (M.siteLevel m' i)[P]? := fun P hP => by
    rcases hw : (levelWord u T.layers j)[P]? with _ | z
    · simp [midBelow, midAbove, siteLevel, ← hj, hw]
    · have e : M.midMultiplicity m i L false (j, P) z.1 = cableBase m' z.1 := by
        rw [midMultiplicity]
        simp only [Bool.false_eq_true, if_false]
        by_cases hz : z.1 = some i
        · obtain ⟨σ, hσ⟩ : ∃ y, y < L ∧ M.pathPoint i y = (j, P) := by
            obtain ⟨j', hj'⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by have := h.pos; omega⟩
            have hlt := h.lt
            rw [← hj, hj'] at hlt
            rw [hj'] at hw ⊢
            obtain ⟨t, t', σ, σ', g, g', c₁, c₂, hend, -⟩ :=
              exists_pointSegments T.isPath hlt hw
            obtain ⟨p, hp, ep⟩ := List.getElem_of_mem ((M.isCircuit i).2 _ σ g (c₁.trans hz))
            obtain ⟨τ, hτ, -, tτ, dτ⟩ := M.exists_pathSegment i hp
            rw [ep, g] at hτ
            obtain rfl := Option.some.inj hτ
            rcases hend with he | he
            · exact ⟨p, hp, tτ.symm.trans he⟩
            · rcases Nat.lt_or_ge (p + 1) L with hlt' | hge
              · exact ⟨p + 1, hlt', dτ.symm.trans he⟩
              · refine ⟨0, by omega, ?_⟩
                rw [← M.pathPoint_length i, ← dτ.symm.trans he]
                congr 1
                omega
          have hσ0 : σ ≠ 0 := fun e0 => by
            obtain rfl := e0
            exact hP (congrArg Prod.snd ((M.pathPoint_zero i).symm.trans hσ.2)).symm
          rw [if_pos (List.mem_map.2 ⟨σ, List.mem_range'_1.2 ⟨by omega, by omega⟩, hσ.2⟩)]
          simp [hz, cableBase, m']
        · rw [if_neg]
          · rcases hc : z.1 with _ | c
            · rfl
            · have : c ≠ i := fun e => hz (hc.trans (by rw [e]))
              simp [cableBase, m', this]
          · intro hm
            obtain ⟨x, hx, ex⟩ := List.mem_map.1 hm
            rw [List.mem_range'_1] at hx
            obtain ⟨τ, hτ, cτ, tτ, -⟩ := M.exists_pathSegment i (x := x) (by omega)
            have hs := strand_of_end T.isPath hτ (Q := (j, P)) (Or.inl (tτ.trans ex))
            obtain rfl := Option.some.inj (hw.symm.trans hs)
            exact hz cτ
      simp [midBelow, midAbove, siteLevel, ← hj, hw, hP, e]
  have hmiddle : (M.passRows m i a P₀ L false).middle β =
      β.map (PlanarPiece.move (M.siteOffset m' i P₀)) :=
    h.middle_offset hst (fun P hP => (hmid P (by rcases h.mark with e | e <;> omega)).1) β
  obtain ⟨pre, post, hl, -, e₁, e₂⟩ := middleTower_surgery_middle
    (γ := (0, g, β.map (PlanarPiece.move (M.siteOffset m' i P₀))))
    (γ₁ := (0, g₁, β₀.map (PlanarPiece.move (M.siteOffset m' i P₀))))
    (μ := segmentBase T.layers m') (base := cableBase m)
    (P := M.passLower m i a L false)
    (Q := lowerPieces u T.layers (cableBase m) (segmentBase T.layers m') (fun _ => [])
      (M.siteLevel m' i) j) (q := q) (s := q)
    (P' := M.passUpper m i a L false)
    (Q' := upperPieces u T.layers (cableBase m) (segmentBase T.layers m') (fun _ => [])
      (M.siteLevel m' i) j) (q' := q') (s' := q') h.lt
    (fun l hl => by
      simp only [passLower, lowerPieces, levelPieces, if_neg hl.ne, hν,
        (hW _ (hne _ hl.ne)).1]
      simp [if_neg hl.ne, j])
    (fun _ _ => rfl)
    (fun l hl => by
      simp only [passUpper, upperPieces, levelPieces, if_neg hl.ne', hν,
        (hW _ (hne _ hl.ne')).2]
      simp [if_neg hl.ne', j]) fun _ _ => rfl
  obtain ⟨pre', post', X₀, Z₀, hl', hX₀, hZ₀, hXh, hZh, hXq, hZq, e₀⟩ :=
    h'.exists_siteWindow q q' g₁ β₀
  rw [M.siteTower_update m i P₀] at e₀
  obtain ⟨rfl, hh⟩ := List.append_inj (e₂.symm.trans e₀) (hl.trans hl'.symm)
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hh
  obtain ⟨eX, -, eZ, -⟩ := hh
  subst eX eZ
  have hc := h.isCutConfig hst
  have hp : (M.point i).2 < (levelWord u T.layers j).length := (List.getElem?_eq_some_iff.1 hy).1
  obtain ⟨y₁, A, C, hy₁, hA, hC, -, eX⟩ := sideWord_levelPieces_single (hc.lower _ le_rfl) hp
    fun P _ hP => (hW _ fun e => hP (by rw [← e])).1
  obtain ⟨y₂, C', B, hy₂, hC', hB, -, eZ⟩ := sideWord_levelPieces_single
    (hc.upper _ le_rfl h.lt.le) hp fun P _ hP => (hW _ fun e => hP (by rw [← e])).2
  obtain rfl := Option.some_injective _ (hy.symm.trans hy₁)
  obtain rfl := Option.some_injective _ (hy.symm.trans hy₂)
  obtain ⟨b₁, b₂⟩ := M.multiplicities_siteLevel (m := m') h.pos h.lt
  obtain ⟨d₁, d₂⟩ := sideMultiplicities_base (T := T) (m := m) (m' := m')
    (segmentBase T.layers m') h.lt.le
  simp only [if_true] at hC hC' eX eZ
  rw [hν, d₁, b₁] at hA
  rw [hν, d₂, b₂] at hB
  simp only [siteLevel, ← hj, List.getElem?_map, hy, Option.map_some, Option.some.injEq] at hA hB
  simp only [midBelow, midAbove, ← hj, List.getElem?_mapIdx, hy, Option.map_some,
    Option.some.injEq] at hC hC'
  have off : ((M.midAbove m i L false).take (M.point i).2).sum =
      M.siteOffset m' i (M.point i).2 := by
    rw [siteOffset, List.map_take]
    congr 1
    refine List.ext_getElem? fun P => ?_
    rw [List.getElem?_take, List.getElem?_take]
    split
    · next hP =>
      rw [(hmid P hP.ne).2]
      rfl
    · rfl
  have hm : M.midMultiplicity m i L false (j, (M.point i).2) y.1 = m i := by
    rw [midMultiplicity, if_neg]
    · simp [hyi, cableBase]
    simp only [Bool.false_eq_true, if_false, List.mem_map, List.mem_range'_1]
    rintro ⟨x, hx, ex⟩
    have := (M.pathPoint_inj i (i' := i) (x := x) (y := 0) (by omega) (by omega)
      (ex.trans (M.pathPoint_zero i).symm)).2
    omega
  refine ⟨pre, post, stateStage T.layers (cableBase m) (M.passLower m i a L false) q j,
    stateStage T.layers (cableBase m) (M.passUpper m i a L false) q' j, _, _, y.2, hl, hup, hX₀,
    hZ₀, rfl, rfl, rfl, rfl, ?_, ?_, ?_, by rw [M.siteTower_update m i P₀]; exact e₂⟩
  · simp only [stateStage, TowerStage.word, passLower, lowerPieces, if_true, j]
    refine eX.trans ?_
    simp only [turnBelow, end_, Prod.mk.eta, true_and, hup, hν, d₁, b₁, forall_const]
    rw [show ((M.siteLevel m' i).take (M.point i).2).sum = M.siteOffset m' i (M.point i).2 from
      by rw [siteOffset, siteLevel, List.map_take]]
    cases hy2 : y.2 <;> simp [pointPiece, turnWord]
  · simp only [stateStage, TowerStage.word, passUpper, upperPieces, if_true, j]
    refine eZ.trans ?_
    simp only [turnAbove, end_, Prod.mk.eta, true_and, hup, off]
    rw [hm] at hC'
    rw [hyi] at hB
    cases hy2 : y.2
    · simp [hy2, ← hB, ← hC', cableBase, m']
    · simp [pointPiece]
  · rw [passTower, hν, hmiddle]
    exact e₁

end TangleMarking

end FoamCat

end
