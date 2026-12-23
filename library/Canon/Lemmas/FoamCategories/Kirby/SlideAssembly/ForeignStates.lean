/-
The states of a turnback at a band while another component waits there with a cup.
-/
import Canon.Lemmas.FoamCategories.Kirby.SatelliteUniqueness.Lines
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.StraddledStates

/-!
# States beside the cup of another component

While the turnback of a band sum travels along the parallel of `i` the turn of the component `c`
that is slid waits at the band: its cup is in the junction next to the mark of `c`, on the side
where `c` leaves, and its parallels are two more everywhere else.  So the coarse form of such a
state is the cut tower of a state of the way of `i` in which the middle word gives up the turn
beside it to that junction.

## Main definitions

* `FoamCat.TangleMarking.foreignBelow`, `FoamCat.TangleMarking.foreignAbove`: the words.
* `FoamCat.TangleMarking.foreignLow`, `FoamCat.TangleMarking.foreignHigh`: the multiplicities
  beside the middle stage.
* `FoamCat.TangleMarking.foreignTower`: the towers.
* `FoamCat.TangleMarking.IsForeignSite`: the setting.
* `FoamCat.TangleMarking.foreignStage`: the stage of the cup alone.

## Main results

* `FoamCat.TangleMarking.IsForeignSite.stack`: the junctions at the cut in two parts.
* `FoamCat.TangleMarking.IsForeignSite.word`: the words are single turnbacks.
* `FoamCat.TangleMarking.IsForeignSite.isCutConfig`,
  `FoamCat.TangleMarking.IsForeignSite.towerAfter_foreign`: **the states fit**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat.TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T)
  (m₁ : Fin r → ℕ) (i c : Fin r) (a b P₀ x : ℕ) (e : Bool)

/-- The words below the cut. -/
def foreignBelow (Q : ℕ × ℕ) : List PlanarPiece :=
  splitPointWord (M.runsUp Q) (M.turnBelow i a x e Q) (M.markCup c b false Q)

/-- The words above the cut. -/
def foreignAbove (Q : ℕ × ℕ) : List PlanarPiece :=
  splitPointWord (M.runsUp Q) (M.markCup c b true Q) (M.turnAbove i a x e Q)

/-- The multiplicities below the middle stage: at the mark of `c` those before its turn where
the cup is below. -/
def foreignLow : List ℕ :=
  if M.runsUp (M.point c) then M.midBelow (addTwo m₁ c) i x e
  else (M.midBelow (addTwo m₁ c) i x e).set (M.point c).2 (m₁ c)

/-- The multiplicities above the middle stage. -/
def foreignHigh : List ℕ :=
  if M.runsUp (M.point c) then (M.midAbove (addTwo m₁ c) i x e).set (M.point c).2 (m₁ c)
  else M.midAbove (addTwo m₁ c) i x e

/-- The junctions below the cut. -/
def foreignLower : ℕ → List (ℕ × List PlanarPiece) :=
  lowerPieces u T.layers (cableBase (addTwo m₁ c)) (M.reachedMultiplicity (addTwo m₁ c) i x)
    (M.foreignBelow i c a b x e) (M.foreignLow m₁ i c x e) (M.point i).1

/-- The junctions above the cut. -/
def foreignUpper : ℕ → List (ℕ × List PlanarPiece) :=
  upperPieces u T.layers (cableBase (addTwo m₁ c)) (M.reachedMultiplicity (addTwo m₁ c) i x)
    (M.foreignAbove i c a b x e) (M.foreignHigh m₁ i c x e) (M.point i).1

/-- **The tower of a state beside the cup of `c`**, `γ` on the two bundles. -/
def foreignTower (q q' : ℕ → ℤ) (g : ℤ) (γ : List PlanarPiece) : List TowerStage :=
  middleTower T.layers (cableBase (addTwo m₁ c)) (M.reachedMultiplicity (addTwo m₁ c) i x)
    (M.foreignLower m₁ i c a b x e) q (0, g, (M.passRows (addTwo m₁ c) i a P₀ x e).middle γ)
    (M.foreignUpper m₁ i c a b x e) q' (M.point i).1

/-- **A turnback of `i` at a band beside the waiting cup of `c`**: two neighbouring marks, the
components running against each other there, with two parallels more on `c`. -/
structure IsForeignSite : Prop where
  /-- The bundles with the colours of the phase of `i`. -/
  site : M.IsBandSite (addTwo m₁ c) i a P₀
  /-- The bundles before the turn of `c`. -/
  turn : M.IsBandSite m₁ c b P₀
  /-- The marks are at one level. -/
  level : (M.point c).1 = (M.point i).1
  /-- The components are different. -/
  ne : c ≠ i
  /-- They run against each other. -/
  dir : M.runsUp (M.point c) = !M.runsUp (M.point i)

/-- The stage of the cup alone, above the middle stage (`up`) or below it. -/
def foreignStage (up : Bool) : TowerStage :=
  (0, 0, if M.runsUp (M.point c) = up then
    (M.passRows (addTwo m₁ c) i a P₀ x e).middle (M.ringWord m₁ c b P₀ []) else [])

variable {M m₁ i c a b P₀ x e}

/-- Off the level of the band the junctions are those of the way. -/
theorem foreign_off (hlev : (M.point c).1 = (M.point i).1) {l : ℕ} (hl : l ≠ (M.point i).1) :
    M.foreignLower m₁ i c a b x e l = M.passLower (addTwo m₁ c) i a x e l ∧
      M.foreignUpper m₁ i c a b x e l = M.passUpper (addTwo m₁ c) i a x e l := by
  have hne : ∀ R, (l, R) ≠ M.point c := fun R e' => hl ((congrArg Prod.fst e').trans hlev)
  constructor
  · simp only [foreignLower, passLower, lowerPieces, if_neg hl]
    exact levelPieces_congr_words fun P _ _ => by
      simp [foreignBelow, markCup, hne P, splitPointWord]
  · simp only [foreignUpper, passUpper, upperPieces, if_neg hl]
    exact levelPieces_congr_words fun P _ _ => by
      simp [foreignAbove, markCup, hne P, splitPointWord]

/-- The middle word with the turn of `c` is the word between the stages of the cup. -/
theorem middle_foreignWord_split (γ : List PlanarPiece) :
    (M.passRows (addTwo m₁ c) i a P₀ x e).middle (M.ringWord m₁ c b P₀ γ) =
      (M.foreignStage m₁ i c a b P₀ x e false).word ++
        (M.passRows (addTwo m₁ c) i a P₀ x e).middle γ ++
        (M.foreignStage m₁ i c a b P₀ x e true).word := by
  simp only [foreignStage, TowerStage.word, ringWord, PassRows.middle]
  cases M.runsUp (M.point c) <;> simp

namespace IsForeignSite

variable (H : M.IsForeignSite m₁ i c a b P₀) (hst : IsPassState (M.path i).length x e)

include H

/-- The mark of `c` is the bundle beside the mark of `i`. -/
theorem markPoint :
    ∃ y : TangleStrand r, (levelWord u T.layers (M.point i).1)[(M.point c).2]? = some y ∧
      y.1 = some c ∧ M.runsUp (M.point c) = y.2 ∧ (M.point c).2 ≠ (M.point i).2 := by
  obtain ⟨-, -, hlev, hne, -⟩ := H
  obtain ⟨y, hy, hyc, hu⟩ := M.exists_markStrand c
  rw [hlev] at hy
  refine ⟨y, hy, hyc, hu, fun e' => ?_⟩
  obtain ⟨y', hy', hyi, -⟩ := M.exists_markStrand i
  rw [e', hy', Option.some.injEq] at hy
  subst hy
  exact hne (Option.some.inj (hyc.symm.trans hyi))

include hst

/-- **The levels of the cup alone.** -/
theorem levels :
    let w := levelWord u T.layers (M.point i).1
    IsLevel w (M.midBelow (addTwo m₁ c) i x e) (M.foreignLow m₁ i c x e) (M.markCup c b false)
      (M.point i).1 ∧
    IsLevel w (M.foreignHigh m₁ i c x e) (M.midAbove (addTwo m₁ c) i x e) (M.markCup c b true)
      (M.point i).1 ∧
    sideWord (levelPieces w (M.midBelow (addTwo m₁ c) i x e) (M.foreignLow m₁ i c x e)
      (M.markCup c b false) (M.point i).1) = (M.foreignStage m₁ i c a b P₀ x e false).word ∧
    sideWord (levelPieces w (M.foreignHigh m₁ i c x e) (M.midAbove (addTwo m₁ c) i x e)
      (M.markCup c b true) (M.point i).1) = (M.foreignStage m₁ i c a b P₀ x e true).word := by
  intro w
  obtain ⟨y, hy, hyc, hu, hP⟩ := H.markPoint
  obtain ⟨h, hc, hlev, hne, hdir⟩ := H
  have hsite : (M.point c).2 = P₀ ∨ (M.point c).2 = P₀ + 1 := hc.mark
  have hb := hc.place_le
  have hmult := h.midMultiplicity_site hst hsite y.1
  simp only [hyc, cableBase, addTwo, Function.update_self] at hmult
  set p := (M.point c).2 with hp_def
  have hp : p < w.length := (List.getElem?_eq_some_iff.1 hy).1
  have eB : (M.midBelow (addTwo m₁ c) i x e)[p]? = some (m₁ c + 2) := by
    simp [midBelow, hy, hyc, addTwo, hmult, hP]
  have eA : (M.midAbove (addTwo m₁ c) i x e)[p]? = some (m₁ c + 2) := by
    simp [midAbove, hy, hyc, addTwo, hmult, hP]
  have hpt : ((M.point i).1, p) = M.point c := Prod.ext hlev.symm rfl
  have hlen : (M.midBelow (addTwo m₁ c) i x e).length = w.length ∧
      (M.midAbove (addTwo m₁ c) i x e).length = w.length := by simp [midBelow, midAbove, w]
  have off : ∀ P, P ≠ p → ∀ up, M.markCup c b up ((M.point i).1, P) = [] := fun P hP up => by
    simp [markCup, show ((M.point i).1, P) ≠ M.point c from fun e' => hP (congrArg Prod.snd e')]
  have straight : ∀ (A B : List ℕ) (up : Bool), A.length = w.length → B.length = w.length →
      (∀ P, P ≠ p → A[P]? = B[P]?) →
      (∀ A' B', A[p]? = some A' → B[p]? = some B' →
        IsPointWord y.2 A' B' (M.markCup c b up (M.point c))) →
      IsLevel w A B (M.markCup c b up) (M.point i).1 := by
    refine fun A B up hA hB hAB hp' => ⟨hA, hB, fun P z A' B' hz hA' hB' => ?_⟩
    by_cases hPp : P = p
    · subst hPp
      obtain rfl := Option.some.inj (hy.symm.trans hz)
      rw [hpt]
      exact hp' A' B' hA' hB'
    · rw [hAB P hPp, hB'] at hA'
      obtain rfl := Option.some.inj hA'
      simp [off P hPp up, IsPointWord, wordAfter, Fits]
  have l₀ : IsLevel w (M.midBelow (addTwo m₁ c) i x e) (M.foreignLow m₁ i c x e)
      (M.markCup c b false) (M.point i).1 := by
    refine straight _ _ _ hlen.1 (by simp only [foreignLow]; split <;> simp [hlen.1])
      (fun P hP => by simp only [foreignLow, ← hp_def]; split <;> simp [Ne.symm hP]) ?_
    intro A' B' hA' hB'
    obtain rfl := Option.some.inj (eB.symm.trans hA')
    simp only [foreignLow, ← hp_def, markCup, hu, true_and] at hB' ⊢
    cases hy2 : y.2 with
    | true =>
      obtain rfl : m₁ c + 2 = B' := by simpa [hy2, eB] using hB'
      simp [IsPointWord, wordAfter, Fits]
    | false =>
      obtain rfl : m₁ c = B' := by simpa [hy2, hlen.1, hp] using hB'
      simpa [IsPointWord, PlanarPiece.after, PlanarPiece.crossings, PlanarPiece.place,
        PlanarPiece.ins, wordAfter, Fits] using hb
  have l₁ : IsLevel w (M.foreignHigh m₁ i c x e) (M.midAbove (addTwo m₁ c) i x e)
      (M.markCup c b true) (M.point i).1 := by
    refine straight _ _ _ (by simp only [foreignHigh]; split <;> simp [hlen.2]) hlen.2
      (fun P hP => by simp only [foreignHigh, ← hp_def]; split <;> simp [Ne.symm hP]) ?_
    intro A' B' hA' hB'
    obtain rfl := Option.some.inj (eA.symm.trans hB')
    simp only [foreignHigh, ← hp_def, markCup, hu, true_and] at hA' ⊢
    cases hy2 : y.2 with
    | false =>
      obtain rfl : m₁ c + 2 = A' := by simpa [hy2, eA] using hA'
      simp [IsPointWord, wordAfter, Fits]
    | true =>
      obtain rfl : m₁ c = A' := by simpa [hy2, hlen.2, hp] using hA'
      simpa [IsPointWord, PlanarPiece.after, PlanarPiece.crossings, PlanarPiece.place,
        PlanarPiece.ins, wordAfter, Fits] using hb
  refine ⟨l₀, l₁, ?_⟩
  -- the offset of the mark of `c`
  have eo : ∀ L : List ℕ, L.take P₀ = (M.midBelow (addTwo m₁ c) i x e).take P₀ →
      (∀ y', (levelWord u T.layers (M.point i).1)[P₀]? = some y' → P₀ ≠ p →
        L[P₀]? = some (cableBase (addTwo m₁ c) y'.1)) →
      (L.take p).sum =
        M.markOffset m₁ c P₀ + (sideTops (M.passRows (addTwo m₁ c) i a P₀ x e).lowLeft).sum := by
    intro L hL hL₀
    rw [show (sideTops (M.passRows (addTwo m₁ c) i a P₀ x e).lowLeft).sum =
      ((M.midBelow (addTwo m₁ c) i x e).take P₀).sum by
        rw [← h.tops_passLower hst]
        simp [passRows, sideTops, List.map_take], ← hL]
    rcases hc.markOffset_eq with ⟨e', eo⟩ | ⟨y', e', hy', eo⟩
    · rw [eo, show p = P₀ from e', Nat.zero_add]
    · rw [hlev] at hy'
      have hn : P₀ ≠ p := by have : p = P₀ + 1 := e'; omega
      have hyi : y'.1 ≠ some c := hc.off P₀ y' (Or.inl rfl) hn (by rw [hlev]; exact hy')
      have ecb : cableBase (addTwo m₁ c) y'.1 = cableBase m₁ y'.1 := by
        rcases hy1 : y'.1 with _ | d
        · rfl
        · have : d ≠ c := fun e => hyi (by rw [hy1, e])
          simp [cableBase, addTwo, this]
      rw [show p = P₀ + 1 from e', List.take_add_one, hL₀ y' hy' hn, eo, ← ecb]
      simp
      omega
  obtain ⟨el, -⟩ := h.midBelow_eq_midAbove (x := x) (e := e)
  have beside : ∀ y', (levelWord u T.layers (M.point i).1)[P₀]? = some y' → P₀ ≠ p →
      (y.2 = false → (M.midBelow (addTwo m₁ c) i x e)[P₀]? =
        some (cableBase (addTwo m₁ c) y'.1)) ∧
      (y.2 = true → (M.midAbove (addTwo m₁ c) i x e)[P₀]? =
        some (cableBase (addTwo m₁ c) y'.1)) := by
    intro y' hy' hn
    have hm : (M.point i).2 = P₀ := by
      rcases h.mark with e' | e'
      · exact e'
      · rcases hsite with e'' | e'' <;> omega
    have hu' : M.runsUp (M.point i) = y'.2 := by simp [runsUp, hm, hy']
    rw [hu, hu'] at hdir
    constructor <;> intro hy2 <;>
      simp [midBelow, midAbove, hy', hm, h.midMultiplicity_site hst (Or.inl rfl), hy2] at hdir ⊢ <;>
      simp [hdir]
  obtain ⟨z₀, A₀, B₀, hz₀, hA₀, hB₀, -, e₀⟩ := sideWord_levelPieces_single l₀ hp
    fun P _ hP => off P hP false
  obtain ⟨z₁, A₁, B₁, hz₁, hA₁, hB₁, -, e₁⟩ := sideWord_levelPieces_single l₁ hp
    fun P _ hP => off P hP true
  obtain rfl := Option.some.inj (hy.symm.trans hz₀)
  obtain rfl := Option.some.inj (hy.symm.trans hz₁)
  obtain rfl := Option.some.inj (eB.symm.trans hA₀)
  obtain rfl := Option.some.inj (eA.symm.trans hB₁)
  rw [e₀, e₁, hpt]
  cases hy2 : y.2 with
  | true =>
    obtain rfl : A₁ = m₁ c := by
      simpa [foreignHigh, ← hp_def, hu, hy2, hlen.2, hp, eq_comm] using hA₁
    have := eo (M.foreignHigh m₁ i c x e)
      (by rcases hsite with e' | e' <;>
        simp [foreignHigh, hu, hy2, ← hp_def, e', el, List.take_set_of_le])
      fun y' hy' hn => by
        simpa [foreignHigh, hu, hy2, ← hp_def, Ne.symm hn] using (beside y' hy' hn).2 hy2
    simp [markCup, foreignStage, TowerStage.word, hu, hy2, ringWord, PassRows.middle, pointPiece,
      PlanarPiece.move, this, Nat.add_assoc, Nat.add_left_comm]
  | false =>
    obtain rfl : B₀ = m₁ c := by
      simpa [foreignLow, ← hp_def, hu, hy2, hlen.1, hp, eq_comm] using hB₀
    have := eo (M.midBelow (addTwo m₁ c) i x e) rfl fun y' hy' hn => (beside y' hy' hn).1 hy2
    simp [markCup, foreignStage, TowerStage.word, hu, hy2, ringWord, PassRows.middle, pointPiece,
      turnWord, turnPiece, PlanarPiece.move, this, Nat.add_assoc, Nat.add_left_comm]

/-- **The junctions at the cut are those of the way stacked with the levels of the cup.** -/
theorem stack :
    let j := (M.point i).1
    let w := levelWord u T.layers j
    let ν := M.reachedMultiplicity (addTwo m₁ c) i x
    let A := belowMultiplicities u T.layers (cableBase (addTwo m₁ c)) ν j
    let B := aboveMultiplicities u T.layers (cableBase (addTwo m₁ c)) ν j
    (IsLevel w A (M.foreignLow m₁ i c x e) (M.foreignBelow i c a b x e) j ∧
      IsLevel w (M.foreignHigh m₁ i c x e) B (M.foreignAbove i c a b x e) j) ∧
    M.foreignLower m₁ i c a b x e j = stackPieces (M.passLower (addTwo m₁ c) i a x e j)
      (levelPieces w (M.midBelow (addTwo m₁ c) i x e) (M.foreignLow m₁ i c x e)
        (M.markCup c b false) j) ∧
    M.foreignUpper m₁ i c a b x e j = stackPieces
      (levelPieces w (M.foreignHigh m₁ i c x e) (M.midAbove (addTwo m₁ c) i x e)
        (M.markCup c b true) j) (M.passUpper (addTwo m₁ c) i a x e j) ∧
    WordMove A.sum (sideWord (M.foreignLower m₁ i c a b x e j))
      (sideWord (M.passLower (addTwo m₁ c) i a x e j) ++
        (M.foreignStage m₁ i c a b P₀ x e false).word) ∧
    WordMove (M.foreignHigh m₁ i c x e).sum (sideWord (M.foreignUpper m₁ i c a b x e j))
      ((M.foreignStage m₁ i c a b P₀ x e true).word ++
        sideWord (M.passUpper (addTwo m₁ c) i a x e j)) := by
  intro j w ν A B
  obtain ⟨l₀, l₁, e₀, e₁⟩ := H.levels hst
  have h := H.site
  have hlo := (h.isCutConfig hst).lower _ le_rfl
  have hhi := (h.isCutConfig hst).upper _ le_rfl h.lt.le
  simp only [if_true] at hlo hhi
  obtain ⟨s₀, t₀⟩ := levelPieces_stack hlo l₀
  obtain ⟨s₁, t₁⟩ := levelPieces_stack l₁ hhi
  have hu : ∀ P z, w[P]? = some z → M.runsUp (j, P) = z.2 := fun P z hz => by
    simp [runsUp, show (levelWord u T.layers j)[P]? = _ from hz]
  have c₀ : M.foreignLower m₁ i c a b x e j = levelPieces w A (M.foreignLow m₁ i c x e)
      (fun Q => (w[Q.2]?).elim [] fun z =>
        splitPointWord z.2 (M.turnBelow i a x e Q) (M.markCup c b false Q)) j := by
    simp only [foreignLower, lowerPieces, if_true, j]
    exact levelPieces_congr_words fun P z hz => by
      simp [foreignBelow, hu P z hz, show w[P]? = _ from hz, j]
  have c₁ : M.foreignUpper m₁ i c a b x e j = levelPieces w (M.foreignHigh m₁ i c x e) B
      (fun Q => (w[Q.2]?).elim [] fun z =>
        splitPointWord z.2 (M.markCup c b true Q) (M.turnAbove i a x e Q)) j := by
    simp only [foreignUpper, upperPieces, if_true, j]
    exact levelPieces_congr_words fun P z hz => by
      simp [foreignAbove, hu P z hz, show w[P]? = _ from hz, j]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨s₀.1, s₀.2.1, fun P z p q hz hp hq => ?_⟩
    have := s₀.2.2 P z p q hz hp hq
    simp only [show (levelWord u T.layers (M.point i).1)[P]? = some z from hz,
      Option.elim_some] at this
    simpa [foreignBelow, hu P z hz] using this
  · refine ⟨s₁.1, s₁.2.1, fun P z p q hz hp hq => ?_⟩
    have := s₁.2.2 P z p q hz hp hq
    simp only [show (levelWord u T.layers (M.point i).1)[P]? = some z from hz,
      Option.elim_some] at this
    simpa [foreignAbove, hu P z hz] using this
  · rw [c₀, t₀]
    simp [passLower, lowerPieces, w, j]
  · rw [c₁, t₁]
    simp [passUpper, upperPieces, w, j]
  · rw [c₀, ← e₀]
    simpa [passLower, lowerPieces, w, j, A, ν] using wordMove_splitLevel hlo l₀
  · rw [c₁, ← e₁]
    simpa [passUpper, upperPieces, w, j] using wordMove_splitLevel l₁ hhi

/-- **The states are cut configurations.** -/
theorem isCutConfig :
    IsCutConfig u T.layers (cableBase (addTwo m₁ c)) (M.reachedMultiplicity (addTwo m₁ c) i x)
      (M.foreignBelow i c a b x e) (M.foreignAbove i c a b x e) (M.foreignLow m₁ i c x e)
      (M.foreignHigh m₁ i c x e) (M.point i).1 := by
  obtain ⟨⟨hlo, hhi⟩, -⟩ := H.stack hst
  obtain ⟨h, hc, hlev, hne, hdir⟩ := H
  have hcfg := h.isCutConfig hst
  refine ⟨hcfg.pos, hcfg.lt, fun l hl => ?_, fun l hl hl' => ?_⟩ <;>
    rcases eq_or_ne l (M.point i).1 with rfl | hl₀
  · simpa using hlo
  · obtain ⟨d₁, d₂, d₃⟩ := hcfg.lower l hl
    rw [if_neg hl₀] at d₂ d₃ ⊢
    refine ⟨d₁, d₂, fun P y p q hy hp hq => ?_⟩
    have : (l, P) ≠ M.point c := fun e' => hl₀ ((congrArg Prod.fst e').trans hlev)
    simpa [foreignBelow, markCup, this, splitPointWord] using d₃ P y p q hy hp hq
  · simpa using hhi
  · obtain ⟨d₁, d₂, d₃⟩ := hcfg.upper l hl hl'
    rw [if_neg hl₀] at d₁ d₃ ⊢
    refine ⟨d₁, d₂, fun P y p q hy hp hq => ?_⟩
    have : (l, P) ≠ M.point c := fun e' => hl₀ ((congrArg Prod.fst e').trans hlev)
    simpa [foreignAbove, markCup, this, splitPointWord] using d₃ P y p q hy hp hq

/-- **The strands of the middle stage**, where the word with the turn fits the bundles of `i`. -/
theorem planar_middle {γ : List PlanarPiece}
    (hγ : IsPlanarWord H.site.siteWidth H.site.siteWidth' (M.ringWord m₁ c b P₀ γ)) :
    IsPlanarWord (M.foreignLow m₁ i c x e).sum (M.foreignHigh m₁ i c x e).sum
      ((M.passRows (addTwo m₁ c) i a P₀ x e).middle γ) := by
  have h := H.site
  have p := h.planar_passMiddle hst hγ
  rw [middle_foreignWord_split] at p
  obtain ⟨l₀, l₁, e₀, e₁⟩ := H.levels hst
  obtain ⟨s₀, b₀, t₀, -⟩ := l₀.spec
  obtain ⟨s₁, b₁, t₁, -⟩ := l₁.spec
  obtain ⟨-, a₀⟩ := fits_sideWord (show IsSide _ from s₀)
  obtain ⟨-, a₁⟩ := fits_sideWord (show IsSide _ from s₁)
  rw [e₀, b₀, t₀] at a₀
  rw [e₁, b₁, t₁] at a₁
  obtain ⟨f, cr, af⟩ := p
  simp only [wordCrossings_append] at cr
  cases hu : M.runsUp (M.point c) with
  | true =>
    simp only [foreignStage, TowerStage.word, hu, Bool.true_eq_false, if_false, if_true,
      List.nil_append, wordAfter] at f af a₀ a₁
    obtain ⟨fγ, fc⟩ := fits_append.1 f
    refine ⟨a₀ ▸ fγ, by omega, ?_⟩
    rw [wordAfter_append] at af
    rw [← a₀]
    simp only [ringWord, hu, if_true, List.nil_append, PassRows.middle, List.map_cons,
      List.map_nil, wordAfter, PlanarPiece.move, PlanarPiece.after] at af a₁ ⊢
    omega
  | false =>
    simp only [foreignStage, TowerStage.word, hu, Bool.false_eq_true, if_false, if_true,
      List.append_nil, wordAfter] at f af a₀ a₁
    obtain ⟨fc, fγ⟩ := fits_append.1 f
    rw [wordAfter_append] at af
    rw [a₀] at fγ af
    exact ⟨fγ, by omega, af.trans a₁.symm⟩

/-- **The towers fit.** -/
theorem towerAfter_foreign {γ : List PlanarPiece}
    (hγ : IsPlanarWord H.site.siteWidth H.site.siteWidth' (M.ringWord m₁ c b P₀ γ)) (q q' : ℕ → ℤ)
    (g : ℤ) : towerAfter u.length (M.foreignTower m₁ i c a b P₀ x e q q' g γ) = v.length :=
  ((H.isCutConfig hst).isMiddle rfl T.isPath
    (γ := (0, g, (M.passRows (addTwo m₁ c) i a P₀ x e).middle γ))
    (H.planar_middle hst hγ).after).towerAfter_eq

omit hst in
/-- **The words of a state are single turnbacks**, of `i` or the cup of `c`. -/
theorem word {l P : ℕ} {y : TangleStrand r} (hy : (levelWord u T.layers l)[P]? = some y)
    (W : List PlanarPiece) (hW : W = M.foreignBelow i c a b x e (l, P) ∨
      W = M.foreignAbove i c a b x e (l, P)) :
    W = [] ∨ y.1 = some c ∧ W = [.cup b] ∨ y.1 = some i ∧ W = [.cap a] := by
  have hne := H.ne
  have name : ∀ q, (l, P) = M.pathPoint i q → y.1 = some i := fun q hq => by
    have hL := M.one_lt_length_path i
    obtain ⟨τ, hτ, hc', et, -⟩ := M.exists_pathSegment i
      (Nat.mod_lt q (show 0 < (M.path i).length by omega))
    rw [pathPoint_mod, ← hq] at et
    rw [Option.some.inj (hy.symm.trans (strand_of_end T.isPath hτ (.inl et))), hc']
  by_cases hP : (l, P) = M.point c
  · have hyc : y.1 = some c := by
      obtain ⟨y', hy', hyc, -⟩ := M.exists_markStrand c
      rw [← hP] at hy'
      exact Option.some.inj (hy.symm.trans hy') ▸ hyc
    have ht : ∀ q, M.point c ≠ M.pathPoint i q := fun q hq =>
      hne (Option.some.inj (hyc.symm.trans (name q (hP.trans hq))))
    rcases hW with rfl | rfl <;> cases hu : M.runsUp (M.point c) <;>
      simp [foreignBelow, foreignAbove, markCup, turnBelow, turnAbove, splitPointWord, hP, hu,
        ht x, hyc]
  · rcases hW with rfl | rfl <;> cases hu : M.runsUp (l, P) <;>
      simp only [foreignBelow, foreignAbove, markCup, turnBelow, turnAbove, splitPointWord, hu,
        hP, false_and, if_false, if_true, List.append_nil, List.nil_append,
        Bool.false_eq_true] <;>
      split_ifs with h' <;> first | (simp; done) | simp [name x h'.1]

end IsForeignSite

end FoamCat.TangleMarking

end
