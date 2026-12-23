/-
The junction of a cable at the level of the mark, cut around a word on two bundles.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteWindows
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.WindowChains

/-!
# Junctions cut at the level of the mark

The cable of colours and the cable with a turnback on its way differ from the towers cut at the
level of the mark in one stage: the junction there stands for three planar stages, whose middle
word is straight, or has the cup of the turn at the mark.

## Main definitions

* `FoamCat.TangleMarking.ringWord`: a word on two bundles with the cup of a turn at the mark.
* `FoamCat.TangleMarking.IsCutShift`: shifts at the two sides of the cut for a cable of colours.

## Main results

* `FoamCat.TangleMarking.IsBandSite.exists_turnCut`: the cable with a turnback on its way.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} {ls : List (TangleLayer r)} {base : Option (Fin r) → ℕ} {μ : ℕ × ℕ → ℕ}
  {R P P' : ℕ → List (ℕ × List PlanarPiece)} {Q q q' : ℕ → ℤ} {γ : TowerStage} {j : ℕ}

/-- A tower, and the same with three stages at a level. -/
theorem exists_stateCut (hj : j < ls.length) (hlo : ∀ l < j, P l = R l ∧ q l = Q l)
    (hhi : ∀ l, j < l → P' l = R l ∧ q' l = Q l) :
    ∃ pre post : List TowerStage, pre.length = 2 * j ∧
      pre = (List.range j).flatMap (stateLevel ls base μ P q) ∧
      stateTower ls base μ R Q = pre ++ ([stateStage ls base R Q j] ++ post) ∧
      middleTower ls base μ P q γ P' q' j = pre ++
        ([stateStage ls base P q j, γ, stateStage ls base P' q' j] ++ post) := by
  obtain ⟨pre, post, hl, hpre, e₁, e₂⟩ := middleTower_surgery_middle (γ := γ) (γ₁ := γ)
    (base := base) (μ := μ) (P := P) (Q := R) (q := q) (s := Q) (P' := P') (Q' := R) (q' := q')
    (s' := Q) hj (fun l hl => (hlo l hl).1) (fun l hl => (hlo l hl).2)
    (fun l hl => (hhi l hl).1) fun l hl => (hhi l hl).2
  obtain ⟨pre', post', hl', -, e, -⟩ := stateTower_surgery_junction (base := base) (μ := μ)
    (P := R) (P' := R) (q := Q) (q' := Q) hj.le (fun _ _ => rfl) fun _ _ => rfl
  have e₂' : middleTower ls base μ R Q γ R Q j = pre' ++
      ([stateStage ls base R Q j, γ, stateStage ls base R Q j] ++ post') := by
    rw [middleTower, e]
    simp [List.take_append, ← hl',
      List.take_of_length_le (show pre'.length ≤ pre'.length + 1 by omega)]
  obtain ⟨rfl, rfl⟩ := cut_unique (e₂.symm.trans e₂') (hl.trans hl'.symm)
  exact ⟨pre, post, hl, hpre, by simpa using e, e₁⟩

/-- **The isomorphism of a cut**, where the junction and the three stages have the same word. -/
theorem exists_cutIso {k : Type} [CommRing k] {N b n m p c : ℕ} (hj0 : 0 < j) (hj : j < ls.length)
    (hlo : ∀ l < j, P l = R l ∧ q l = Q l) (hhi : ∀ l, j < l → P' l = R l ∧ q' l = Q l)
    (hpre : towerAfter N ((List.range j).flatMap (stateLevel ls base μ P q)) = n)
    (px : IsPlanarWord n m (sideWord (P j))) (py : IsPlanarWord m p γ.word)
    (pz : IsPlanarWord p c (sideWord (P' j))) (hcr : wordCrossings (sideWord (R j)) = 0)
    (hw : WordMove n (sideWord (R j)) (sideWord (P j) ++ γ.word ++ sideWord (P' j)))
    (hh : γ.hShift = 0) (hq : q j + γ.qShift + q' j = Q j)
    {hS : towerAfter N (stateTower ls base μ R Q) = b}
    {hS' : towerAfter N (middleTower ls base μ P q γ P' q' j) = b} :
    ∃ f : towerArrow k N (stateTower ls base μ R Q) hS ⟶
        towerArrow k N (middleTower ls base μ P q γ P' q' j) hS',
      IsWindowIso (2 * j) 1 3 f := by
  obtain ⟨pre, post, hl, rfl, eS, eS'⟩ :=
    exists_stateCut (base := base) (μ := μ) (γ := γ) hj hlo hhi
  have pv := (px.append py).append pz
  have h₃ : towerAfter n [stateStage ls base P q j, γ, stateStage ls base P' q' j] = c := by
    rw [towerAfter_three]
    exact pv.after
  have h₁ : towerAfter n [stateStage ls base R Q j] = c :=
    (show towerAfter n [stateStage ls base R Q j] = wordAfter n (sideWord (R j)) from rfl).trans
      (hw.wordAfter_eq.symm.trans pv.after)
  have hpost : towerAfter c post = b := by
    have := hS'
    rwa [eS', towerAfter_append, hpre, towerAfter_append, h₃] at this
  have hb : junctionBalance ls base j = 0 := if_neg hj0.ne'
  have hpv := pv.crossings
  simp only [wordCrossings_append] at hpv
  obtain ⟨f, hf⟩ := exists_windowIso (k := k) (hS := hS) (hS' := hS') h₁ h₃
    (.of_wordMove (by simpa [stagesWord, stateStage, TowerStage.word] using hw))
    (by
      simp [stagesHShift, stagesWord, stateStage, TowerStage.word, TowerStage.hShift, hb]
        at hh hpv ⊢
      omega)
    (by
      simp [stagesHShift, stagesQShift, stateStage, TowerStage.hShift, TowerStage.qShift, hb]
        at hh hq ⊢
      omega)
    eS eS' hpre hpost
  exact ⟨f, hl ▸ hf⟩

namespace TangleMarking

open PlanarPiece (move)

variable {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T) (m : Fin r → ℕ)
  (i : Fin r) (a P₀ : ℕ)

/-- A word on the two bundles with the cup of a turn at the mark: above it where the component
runs upwards there, and turned, below it, otherwise. -/
def ringWord (β : List PlanarPiece) : List PlanarPiece :=
  if M.runsUp (M.point i) then β ++ [.cup (M.markOffset m i P₀ + a)]
  else .cap (M.markOffset m i P₀ + (m i - a)) :: β

/-- The shifts on the two sides of the cut and in the middle are those of a cable of colours. -/
def IsCutShift (t : Fin r → ℤ) (q q' : ℕ → ℤ) (g : ℤ) : Prop :=
  (∀ l < (M.point i).1, q l = M.levelShift (fun c => -t c) l) ∧
    (∀ l, (M.point i).1 < l → q' l = M.levelShift (fun c => -t c) l) ∧
    q (M.point i).1 + g + q' (M.point i).1 = M.levelShift (fun c => -t c) (M.point i).1

variable {M m i a P₀}

/-- The mark among the strands of the two bundles. -/
theorem IsBandSite.markOffset_eq (h : M.IsBandSite m i a P₀) :
    (M.point i).2 = P₀ ∧ M.markOffset m i P₀ = 0 ∨
      ∃ y, (M.point i).2 = P₀ + 1 ∧ (levelWord u T.layers (M.point i).1)[P₀]? = some y ∧
        M.markOffset m i P₀ = cableBase m y.1 := by
  rcases h.mark with e | e
  · exact Or.inl ⟨e, by simp [markOffset, e]⟩
  · have hlt : P₀ < (levelWord u T.layers (M.point i).1).length := by
      have := h.inRange
      omega
    obtain ⟨y, hy⟩ : ∃ y, (levelWord u T.layers (M.point i).1)[P₀]? = some y :=
      ⟨_, List.getElem?_eq_getElem hlt⟩
    refine Or.inr ⟨y, e, hy, ?_⟩
    simp [markOffset, siteOffset, e, List.take_add_one, hy]

/-- The two bundles of the site, the cable having `n` strands there. -/
theorem IsBandSite.exists_siteWidth (h : M.IsBandSite m i a P₀) :
    ∃ n, h.siteWidth = n + (if M.runsUp (M.point i) then 0 else 2) ∧
      h.siteWidth' = n + (if M.runsUp (M.point i) then 2 else 0) ∧
      M.markOffset m i P₀ + m i ≤ n ∧
      n = M.siteOffset m i (P₀ + 2) - M.siteOffset m i P₀ := by
  obtain ⟨y, hy, hyi, hup⟩ := M.exists_markStrand i
  obtain ⟨y₀, hy₀, b₀, a₀⟩ := h.siteBelow_eq (Or.inl rfl)
  obtain ⟨y₁, hy₁, b₁, a₁⟩ := h.siteBelow_eq (Or.inr rfl)
  refine ⟨cableBase m y₀.1 + cableBase m y₁.1, ?_, ?_, ?_, ?_⟩
  · simp only [IsBandSite.siteWidth, b₀, b₁, hup]
    rcases h.mark with e | e <;> rw [e] at hy ⊢
    · obtain rfl := Option.some.inj (hy.symm.trans hy₀)
      cases y.2 <;> simp
      all_goals omega
    · obtain rfl := Option.some.inj (hy.symm.trans hy₁)
      cases y.2 <;> simp
      all_goals omega
  · simp only [IsBandSite.siteWidth', a₀, a₁, hup]
    rcases h.mark with e | e <;> rw [e] at hy ⊢
    · obtain rfl := Option.some.inj (hy.symm.trans hy₀)
      cases y.2 <;> simp
      all_goals omega
    · obtain rfl := Option.some.inj (hy.symm.trans hy₁)
      cases y.2 <;> simp
      all_goals omega
  · rcases h.markOffset_eq with ⟨e, eo⟩ | ⟨y', e, hy', eo⟩ <;> rw [e] at hy <;> rw [eo]
    · obtain rfl := Option.some.inj (hy.symm.trans hy₀)
      simp [hyi, cableBase]
    · obtain rfl := Option.some.inj (hy.symm.trans hy₁)
      obtain rfl := Option.some.inj (hy'.symm.trans hy₀)
      simp [hyi, cableBase]
  · simp [siteOffset, show P₀ + 2 = P₀ + 1 + 1 from rfl, List.take_add_one, hy₀, hy₁]

/-- The word with the cup at the mark is a word on the two bundles. -/
theorem IsBandSite.planar_ringWord (h : M.IsBandSite m i a P₀) {β : List PlanarPiece}
    (hβ : IsPlanarWord (M.siteOffset m i (P₀ + 2) - M.siteOffset m i P₀)
      (M.siteOffset m i (P₀ + 2) - M.siteOffset m i P₀) β) :
    IsPlanarWord h.siteWidth h.siteWidth' (M.ringWord m i a P₀ β) := by
  obtain ⟨n, e₁, e₂, hle, en⟩ := h.exists_siteWidth
  have ha := h.place_le
  rw [← en] at hβ
  rw [e₁, e₂, ringWord]
  cases M.runsUp (M.point i) <;>
    simp only [Bool.false_eq_true, if_false, if_true, Nat.add_zero]
  · have e : (PlanarPiece.cap (M.markOffset m i P₀ + (m i - a))).after (n + 2) = n := by
      simp [PlanarPiece.after]
    refine ⟨⟨by simp [PlanarPiece.place, PlanarPiece.ins]; omega, by rw [e]; exact hβ.fits⟩,
      by simp [PlanarPiece.crossings, hβ.crossings], ?_⟩
    rw [wordAfter, e, hβ.after]
  · refine ⟨fits_append.2 ⟨hβ.fits, ?_⟩, by simp [hβ.crossings, PlanarPiece.crossings], ?_⟩
    · rw [hβ.after]
      exact ⟨by simp [PlanarPiece.place, PlanarPiece.ins]; omega, trivial⟩
    · rw [wordAfter_append, hβ.after]
      simp [wordAfter, PlanarPiece.after]

/-- The straight word with the cup at the mark. -/
theorem IsBandSite.planar_ringWord_nil (h : M.IsBandSite m i a P₀) :
    IsPlanarWord h.siteWidth h.siteWidth' (M.ringWord m i a P₀ []) :=
  h.planar_ringWord ⟨trivial, rfl, rfl⟩

/-- **The middle stage with the cup at the mark** is a level with one piece. -/
theorem IsBandSite.middle_ringWord (h : M.IsBandSite m i a P₀) {x : ℕ} {e : Bool}
    (hst : IsPassState (M.path i).length x e) {W : ℕ × ℕ → List PlanarPiece}
    (hW : W = fun Q => if Q = M.point i then [PlanarPiece.cup a] else []) :
    IsLevel (levelWord u T.layers (M.point i).1) (M.midBelow m i x e) (M.midAbove m i x e) W
        (M.point i).1 ∧
      (M.passRows m i a P₀ x e).middle (M.ringWord m i a P₀ []) = sideWord (levelPieces
        (levelWord u T.layers (M.point i).1) (M.midBelow m i x e) (M.midAbove m i x e) W
        (M.point i).1) := by
  obtain ⟨y, hy, hyi, hup⟩ := M.exists_markStrand i
  set j := (M.point i).1 with hj
  have hmid : M.midMultiplicity m i x e (j, (M.point i).2) y.1 = m i := by
    rw [h.midMultiplicity_site hst h.mark, hyi]
    rfl
  have ha := h.place_le
  have hlev : IsLevel (levelWord u T.layers j) (M.midBelow m i x e) (M.midAbove m i x e) W j := by
    refine ⟨by simp [midBelow, ← hj], by simp [midAbove, ← hj], fun P z A B hz hA hB => ?_⟩
    simp only [midBelow, midAbove, ← hj, List.getElem?_mapIdx, hz, Option.map_some,
      Option.some.injEq] at hA hB
    subst hA hB hW
    by_cases hP : P = (M.point i).2
    · subst hP
      obtain rfl := Option.some.inj (hy.symm.trans hz)
      simp only [hj, Prod.mk.eta, if_true, true_and] at hmid ⊢
      rw [hmid]
      cases y.2 <;>
        simp [IsPointWord, PlanarPiece.after, PlanarPiece.crossings, PlanarPiece.place,
          PlanarPiece.ins, wordAfter, Fits] <;> omega
    · have : (j, P) ≠ M.point i := fun e => hP (congrArg Prod.snd e)
      simp only [this, hP, false_and, if_false, Nat.add_zero]
      cases z.2 <;> simp [IsPointWord, wordAfter, Fits]
  refine ⟨hlev, ?_⟩
  have hp : (M.point i).2 < (levelWord u T.layers j).length := (List.getElem?_eq_some_iff.1 hy).1
  obtain ⟨z, A, B, hz, hA, hB, -, eW⟩ := sideWord_levelPieces_single hlev hp fun P _ hP => by
    subst hW
    exact if_neg fun e => hP (congrArg Prod.snd e)
  obtain rfl := Option.some.inj (hy.symm.trans hz)
  simp only [midBelow, midAbove, ← hj, List.getElem?_mapIdx, hy, Option.map_some,
    Option.some.injEq] at hA hB
  rw [hmid] at hA hB
  have hoff : ((M.midBelow m i x e).take (M.point i).2).sum =
      M.markOffset m i P₀ + ((M.midBelow m i x e).take P₀).sum := by
    rcases h.markOffset_eq with ⟨e', eo⟩ | ⟨y', e', hy', eo⟩
    · rw [e', eo, Nat.zero_add]
    · obtain ⟨y₀, hy₀, b₀, -⟩ := h.siteBelow_eq (Or.inl rfl)
      obtain rfl := Option.some.inj (hy'.symm.trans hy₀)
      simp only [e', Nat.ne_add_one, false_and, if_false, Nat.add_zero] at b₀
      rw [e', List.take_add_one, h.getElem?_midBelow hst (Or.inl rfl), eo, b₀]
      simp
      omega
  rw [eW, hoff, PassRows.middle, show (sideTops (M.passRows m i a P₀ x e).lowLeft).sum =
    ((M.midBelow m i x e).take P₀).sum by
      rw [← h.tops_passLower hst]
      simp [passRows, sideTops, List.map_take], ringWord, hup, ← hA, ← hB]
  subst hW
  simp only [hj, Prod.mk.eta, if_true]
  cases y.2 <;> simp [pointPiece, turnWord, turnPiece, PlanarPiece.move, Nat.add_assoc,
    Nat.add_left_comm]

/-- **The junction with a turnback on its way** is the three stages around the cup at the
mark. -/
theorem IsBandSite.wordMove_passJunction (h : M.IsBandSite m i a P₀) {x : ℕ} (hx : 1 ≤ x)
    (hxL : x ≤ (M.path i).length) :
    let j := (M.point i).1
    let ν := M.reachedMultiplicity m i x
    let J := configPieces u T.layers (cableBase m) ν (M.turnWords ⟨i, a, a, x⟩ ⟨i, a, a, 0⟩) j
    WordMove (belowMultiplicities u T.layers (cableBase m) ν j).sum (sideWord J)
        (sideWord (M.passLower m i a x false j) ++
          (M.passRows m i a P₀ x false).middle (M.ringWord m i a P₀ []) ++
            sideWord (M.passUpper m i a x false j)) ∧
      wordCrossings (sideWord J) = 0 := by
  intro j ν J
  have hst : IsPassState (M.path i).length x false := by simp [IsPassState]; omega
  obtain ⟨hmid, emid⟩ := h.middle_ringWord hst rfl
  have hlo := (h.isCutConfig hst).lower _ le_rfl
  have hhi := (h.isCutConfig hst).upper _ le_rfl h.lt.le
  simp only [if_true] at hlo hhi
  set w := levelWord u T.layers j with hw
  set A := belowMultiplicities u T.layers (cableBase m) ν j
  set B := aboveMultiplicities u T.layers (cableBase m) ν j
  set Wm : ℕ × ℕ → List PlanarPiece := fun Q => if Q = M.point i then [PlanarPiece.cup a] else []
  set S₁ : ℕ × ℕ → List PlanarPiece := fun Q =>
    (w[Q.2]?).elim [] fun z => splitPointWord z.2 (M.turnBelow i a x false Q) (Wm Q)
  have h₁ := (levelPieces_stack hlo hmid).1
  have m₁ := wordMove_splitLevel hlo hmid
  have h₂ := (levelPieces_stack h₁ hhi).1
  have m₂ := wordMove_splitLevel h₁ hhi
  have eJ : J = levelPieces w A B
      (fun Q => (w[Q.2]?).elim [] fun z => splitPointWord z.2 (S₁ Q)
        (M.turnAbove i a x false Q)) j := by
    simp only [J, configPieces]
    refine List.ext_getElem? fun P => ?_
    rw [getElem?_levelPieces, getElem?_levelPieces]
    rcases hz : w[P]? with _ | z
    · simp
    simp only [Option.bind_some]
    congr 2
    funext A'
    congr 1
    funext B'
    congr 1
    have hu : M.runsUp (j, P) = z.2 := by
      simp [runsUp, show (levelWord u T.layers j)[P]? = _ from hz]
    have hL := M.one_lt_length_path i
    simp only [S₁, hz, Option.elim_some, turnWords, turnCap, turnCup, turnBelow, turnAbove, Wm,
      splitPointWord, hu, hx, true_and, Nat.add_zero, forall_const, j, M.pathPoint_zero i,
      show ¬ (1 ≤ 0) by omega, false_and, if_false, List.append_nil, List.nil_append]
    cases z.2 <;> simp
  rw [eJ, emid]
  refine ⟨?_, wordCrossings_sideWord h₂.spec.2.2.2⟩
  simp only [passLower, passUpper, lowerPieces, upperPieces, if_true, j]
  exact m₂.trans (WordMove.append _ m₁)

variable {k : Type} [Field k]

/-- **The cable with a turnback on its way** is the cable with the cup of the turn at the mark on
the two bundles, cut at the level of the mark. -/
theorem IsBandSite.exists_turnCut (h : M.IsBandSite m i a P₀) {x : ℕ} (hx : 1 ≤ x)
    (hxL : x ≤ (M.path i).length) (hst : IsPassState (M.path i).length x false) {t : Fin r → ℤ}
    {q q' : ℕ → ℤ} {g : ℤ} (hs : M.IsCutShift i t q q' g) :
    ∃ θ : M.turnObj k (M.isTurnOn_soloPairs h.place_le h.place_le x).1
        (M.isTurnOn_soloPairs h.place_le h.place_le x).2 t ⟶
        h.passArrow k hst q q' g h.planar_ringWord_nil,
      IsWindowIso (2 * (M.point i).1) 1 3 θ := by
  set j := (M.point i).1 with hj
  set ν := M.reachedMultiplicity m i x
  obtain ⟨hw, hcr⟩ := h.wordMove_passJunction hx hxL
  have hW : M.turnWords (M.soloPairs m i a a x).1 (M.soloPairs m i a a x).2 =
      M.turnWords ⟨i, a, a, x⟩ ⟨i, a, a, 0⟩ := by
    funext Q
    simp [turnWords, turnCap, turnCup, leftPairs, runTurn, min_eq_left hxL]
  have hν : M.turnMultiplicity m (M.soloPairs m i a a x).1 (M.soloPairs m i a a x).2 = ν := by
    funext s
    simp [turnMultiplicity, turnExtra, leftPairs, runTurn, min_eq_left hxL, reachedMultiplicity, ν]
  have hoff : ∀ Q : ℕ × ℕ, Q.1 ≠ j →
      M.turnBelow i a x false Q = M.turnWords ⟨i, a, a, x⟩ ⟨i, a, a, 0⟩ Q ∧
      M.turnAbove i a x false Q = M.turnWords ⟨i, a, a, x⟩ ⟨i, a, a, 0⟩ Q := by
    intro Q hQ
    have h0 : Q ≠ M.pathPoint i 0 := fun e => hQ (by rw [e, M.pathPoint_zero i])
    constructor <;> simp [turnBelow, turnAbove, turnWords, turnCap, turnCup, ← hj, hQ, h0, hx]
  have hc := h.isCutConfig hst
  have py := h.planar_passMiddle hst h.planar_ringWord_nil
  have hmid := hc.isMiddle rfl T.isPath
    (γ := (0, g, (M.passRows m i a P₀ x false).middle (M.ringWord m i a P₀ []))) py.after
  have hl := hc.lower _ le_rfl
  have hu := hc.upper _ le_rfl h.lt.le
  simp only [if_true, ← hj] at hl hu
  have hplanar : ∀ {A B : List ℕ} {W : ℕ × ℕ → List PlanarPiece},
      IsLevel (levelWord u T.layers j) A B W j →
      IsPlanarWord A.sum B.sum (sideWord (levelPieces (levelWord u T.layers j) A B W j)) :=
    fun {A B W} hl => by
      obtain ⟨s, eb, et, hcr⟩ := hl.spec
      obtain ⟨f, f'⟩ := fits_sideWord (show IsSide _ from s)
      rw [eb] at f f'
      rw [et] at f'
      exact ⟨f, wordCrossings_sideWord hcr, f'⟩
  have key : ∀ {S : List TowerStage} (hS : towerAfter u.length S = v.length),
      S = stateTower T.layers (cableBase m) ν (configPieces u T.layers (cableBase m) ν
        (M.turnWords ⟨i, a, a, x⟩ ⟨i, a, a, 0⟩)) (M.levelShift fun c => -t c) →
      ∃ θ : towerArrow k u.length S hS ⟶ h.passArrow k hst q q' g h.planar_ringWord_nil,
        IsWindowIso (2 * j) 1 3 θ := by
    rintro S hS rfl
    refine exists_cutIso (n := (belowMultiplicities u T.layers (cableBase m) ν j).sum) h.pos h.lt
      (fun l hl => ⟨?_, hs.1 l hl⟩) (fun l hl => ⟨?_, hs.2.1 l hl⟩) ?_
      (m := (M.midBelow m i x false).sum) (p := (M.midAbove m i x false).sum)
      (c := (aboveMultiplicities u T.layers (cableBase m) ν j).sum) ?_ py ?_ hcr ?_ rfl hs.2.2
    · have e := fun R => (hoff (l, R) hl.ne).1
      simp only [passLower, lowerPieces, configPieces, levelPieces, ← hj,
        show l ≠ j from hl.ne, if_false, e]
    · have e := fun R => (hoff (l, R) hl.ne').2
      simp only [passUpper, upperPieces, configPieces, levelPieces, ← hj,
        show l ≠ j from hl.ne', if_false, e]
    · refine (hmid.towerAfter_below le_rfl).trans ?_
      simp only [lowerPieces, if_true]
      rw [hl.spec.2.1]
    · simpa only [passLower, lowerPieces, if_true, ← hj] using hplanar hl
    · simpa only [passUpper, upperPieces, if_true, ← hj] using hplanar hu
    · exact hw
  exact key _ (by rw [turnTower, hν, hW])

end TangleMarking

end FoamCat

end
