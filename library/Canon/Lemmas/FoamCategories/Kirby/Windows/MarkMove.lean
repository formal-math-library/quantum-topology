/-
Moves of one point of a level between configurations.
-/
import Canon.Lemmas.FoamCategories.Kirby.States.SaddleWords
import Canon.Lemmas.FoamCategories.Kirby.Windows.Config
import Canon.Lemmas.FoamCategories.Kirby.Windows.StageTop
import Canon.Lemmas.FoamCategories.Kirby.Windows.TurnSteps

/-!
# Saddles at one point

Two configurations that differ at one point, where one word is the other with a cap and a cup
more at an end, have the canonical class between their stages of that level, and so a move
between their towers.  A turnback on a turn that has gone all the way round, and the change of
the place of one of its two ends by one, are such saddles.

## Main results

* `FoamCat.saddle_pointPiece`: a saddle along a component is one at its point.
* `FoamCat.exists_isApart_levelPieces`: the stages of the level are a saddle apart.
* `FoamCat.exists_isTopMove_point`: the move between the towers.
* `FoamCat.saddle_turnback_left`, `FoamCat.saddle_turnback_right`,
  `FoamCat.saddle_turnback_mixed`: the saddles at a mark.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece

open TemperleyLiebB (Diagram)

variable {n : ℕ} {w w' : List PlanarPiece}

/-- A cap and a cup, turned by a half turn. -/
theorem turnWord_capCup {j : ℕ} :
    turnWord n [cap j, cup j] = [cap (n - 2 - j), cup (n - 2 - j)] := by
  simp only [turnWord, turnPiece, PlanarPiece.after, List.nil_append, List.cons_append]

/-- **A saddle along a component is one at its point.** -/
theorem saddle_pointPiece {up : Bool} {A B : ℕ} (hw : IsPointWord up A B w)
    (hw' : IsPointWord up A B w')
    (h : SaddleAbove (if up then A else B) w w' ∨ SaddleBelow (if up then A else B) w w') :
    SaddleAbove A (pointPiece up A B w).2 (pointPiece up A B w').2 ∨
      SaddleBelow A (pointPiece up A B w).2 (pointPiece up A B w').2 := by
  cases up
  · simp only [Bool.false_eq_true, if_false] at h
    obtain ⟨f, f', -⟩ := hw
    obtain ⟨g, g', -⟩ := hw'
    simp only [Bool.false_eq_true, if_false] at f f' g g'
    simp only [pointPiece, Bool.false_eq_true, if_false]
    rcases h with ⟨j, hj, e⟩ | ⟨j, hj, e⟩
    · refine Or.inr ⟨A - 2 - j, by omega, ?_⟩
      have t := e.turn f
      rw [f', turnWord_append, g', turnWord_capCup] at t
      exact t
    · refine Or.inl ⟨B - 2 - j, ?_, ?_⟩
      · have := (fits_turnWord g).2.1
        rw [g'] at this
        omega
      · have t := e.turn f
        rw [f', turnWord_append, (fits_capCup hj).2, turnWord_capCup] at t
        exact t
  · simpa [pointPiece] using h

/-- **Words of caps and then cups** close no circle at a point. -/
theorem isCapsCups_pointPiece {up : Bool} {A B : ℕ} (hw : IsPointWord up A B w)
    {a b : List PlanarPiece} (e : w = a ++ b) (ha : ∀ p ∈ a, ∃ i, p = cap i)
    (hb : ∀ p ∈ b, ∃ i, p = cup i) :
    IsCapsCups (pointPiece up A B w).1 (pointPiece up A B w).2 := by
  subst e
  obtain ⟨f, f', -⟩ := hw
  cases up
  · simp only [Bool.false_eq_true, if_false] at f f'
    have h := isCapsCups_orientWord ha hb f false
    simpa [orientWord, pointPiece, f'] using h
  · simpa [orientWord, pointPiece] using isCapsCups_orientWord ha hb f true

variable {k : Type} [CommRing k] [Nontrivial k]

/-- **A saddle at one point of a level**: without circles the two levels are a saddle apart. -/
theorem exists_isApart_levelPieces {r j P : ℕ} {ws : List (TangleStrand r)} {A B : List ℕ}
    {W W' : ℕ × ℕ → List PlanarPiece} (h : IsLevel ws A B W j) (h' : IsLevel ws A B W' j)
    (hoff : ∀ Q, Q ≠ (j, P) → W Q = W' Q) (hP : P < ws.length)
    (hs : ∀ up : Bool, ∀ a b : ℕ, IsPointWord up a b (W (j, P)) → IsPointWord up a b (W' (j, P)) →
      SaddleAbove (if up then a else b) (W (j, P)) (W' (j, P)) ∨
        SaddleBelow (if up then a else b) (W (j, P)) (W' (j, P)))
    (hW : ∀ Q, ∃ a b, W Q = a ++ b ∧ (∀ p ∈ a, ∃ i, p = cap i) ∧ ∀ p ∈ b, ∃ i, p = cup i)
    (hW' : ∀ Q, ∃ a b, W' Q = a ++ b ∧ (∀ p ∈ a, ∃ i, p = cap i) ∧ ∀ p ∈ b, ∃ i, p = cup i) :
    ∃ D D' : Diagram A.sum B.sum,
      HasSmoothing k A.sum (sideWord (levelPieces ws A B W j)) D 0 ∧
      HasSmoothing k A.sum (sideWord (levelPieces ws A B W' j)) D' 0 ∧
        IsApart (-1) D 0 D' 0 := by
  obtain ⟨x, a, b, hx, ha, hb, eP, hwP⟩ := h.getElem hP
  obtain ⟨x', a', b', hx', ha', hb', eP', hwP'⟩ := h'.getElem hP
  obtain rfl : x = x' := Option.some_injective _ (hx.symm.trans hx')
  obtain rfl : a = a' := Option.some_injective _ (ha.symm.trans ha')
  obtain rfl : b = b' := Option.some_injective _ (hb.symm.trans hb')
  obtain ⟨T₁, T₃, e, eset⟩ := exists_cut_getElem? eP
  have e' : levelPieces ws A B W' j =
      (levelPieces ws A B W j).set P (pointPiece x.2 a b (W' (j, P))) := by
    refine List.ext_getElem? fun i => ?_
    rcases eq_or_ne i P with rfl | hi
    · rw [eP', List.getElem?_set_self]
      rw [h.length_levelPieces]
      exact hP
    · rw [List.getElem?_set_ne (Ne.symm hi), getElem?_levelPieces, getElem?_levelPieces,
        hoff (j, i) fun e => hi (congrArg Prod.snd e)]
  rw [eset] at e'
  have free : ∀ {V : ℕ × ℕ → List PlanarPiece}, IsLevel ws A B V j →
      (∀ Q, ∃ a b, V Q = a ++ b ∧ (∀ p ∈ a, ∃ i, p = cap i) ∧ ∀ p ∈ b, ∃ i, p = cup i) →
      IsCapsCups A.sum (sideWord (levelPieces ws A B V j)) := by
    intro V hV hc
    have := isCapsCups_sideWord (l := levelPieces ws A B V j) fun p hp => by
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
      have hlt := (List.getElem?_eq_some_iff.1 hi).1
      rw [hV.length_levelPieces] at hlt
      obtain ⟨y, c, d, -, -, -, ey, hy⟩ := hV.getElem hlt
      obtain rfl := Option.some_injective _ (hi.symm.trans ey)
      obtain ⟨u, v, euv, hu, hv⟩ := hc (j, i)
      exact isCapsCups_pointPiece hy euv hu hv
    rwa [hV.spec.2.1] at this
  have mk : ∀ {V : ℕ × ℕ → List PlanarPiece}, IsLevel ws A B V j →
      IsCapsCups A.sum (sideWord (levelPieces ws A B V j)) →
      ∃ D : Diagram A.sum B.sum,
        HasSmoothing k A.sum (sideWord (levelPieces ws A B V j)) D 0 := by
    intro V hV hc
    obtain ⟨c, D, hD⟩ := hc.exists_hasSmoothing k
    obtain rfl : c = B.sum := by
      obtain ⟨s, s₁, s₂, -⟩ := hV.spec
      have := (fits_sideWord s).2
      rw [s₁, s₂, hD.wordAfter_eq] at this
      exact this
    exact ⟨D, hD⟩
  obtain ⟨D, hD⟩ := mk h (free h hW)
  obtain ⟨D', hD'⟩ := mk h' (free h' hW')
  refine ⟨D, D', hD, hD', ?_⟩
  obtain ⟨sd, -, -, -⟩ := h.spec
  obtain ⟨sd', sb', -, cr'⟩ := h'.spec
  rw [e] at sd
  rw [e'] at sd' sb' cr'
  obtain ⟨hT₁, hT₃⟩ := IsSide.append_iff.1 sd'
  have key := saddle_sideWord (w := (pointPiece x.2 a b (W (j, P))).2)
    (w' := (pointPiece x.2 a b (W' (j, P))).2) hT₁
    (fun p hp => hT₃ p (List.mem_cons_of_mem _ hp)) hwP'.piece.1
    (saddle_pointPiece hwP hwP' (hs x.2 a b hwP hwP'))
  have ee : (a, (pointPiece x.2 a b (W' (j, P))).2) = pointPiece x.2 a b (W' (j, P)) := rfl
  have ee' : (a, (pointPiece x.2 a b (W (j, P))).2) = pointPiece x.2 a b (W (j, P)) := rfl
  simp only [ee, ee'] at key
  rw [sb', ← e, ← e'] at key
  have hcr : wordCrossings (sideWord (levelPieces ws A B W' j)) = 0 :=
    wordCrossings_sideWord h'.spec.2.2.2
  rcases key with ⟨i, hi, m⟩ | ⟨i, hi, m⟩
  · rw [hD'.wordAfter_eq] at hi
    generalize B.sum = N at D D' hi hD hD' ⊢
    obtain ⟨c, rfl⟩ : ∃ c, N = c + 2 := ⟨N - 2, by omega⟩
    exact (HasSmoothing.isApart_saddle_above (j := i) (by omega) hD' (hD.of_wordMove m.symm
      (by simp [hcr, PlanarPiece.crossings]))).symm
  · generalize A.sum = N at D D' hi hD hD' m ⊢
    obtain ⟨c, rfl⟩ : ∃ c, N = c + 2 := ⟨N - 2, by omega⟩
    exact (HasSmoothing.isApart_saddle_below (j := i) (by omega) hD' (hD.of_wordMove m.symm
      (by simp [hcr, PlanarPiece.crossings]))).symm

variable {r : ℕ} {u v : List Bool} {ls : List (TangleLayer r)} {base : Option (Fin r) → ℕ}
  {ν : ℕ × ℕ → ℕ} {W W' : ℕ × ℕ → List PlanarPiece}

/-- **The move of a saddle at one point**, to a shift one higher there. -/
theorem exists_isTopMove_point (hb : base none = 1) (h : IsConfig u ls base ν W)
    (h' : IsConfig u ls base ν W') {Q : ℕ × ℕ} (hj : Q.1 ≤ ls.length)
    (hQ : Q.2 < (levelWord u ls Q.1).length) (hoff : ∀ R, R ≠ Q → W R = W' R)
    (hs : (∀ up : Bool, ∀ a b : ℕ, IsPointWord up a b (W Q) → IsPointWord up a b (W' Q) →
        SaddleAbove (if up then a else b) (W Q) (W' Q) ∨
          SaddleBelow (if up then a else b) (W Q) (W' Q)) ∨
      ∀ up : Bool, ∀ a b : ℕ, IsPointWord up a b (W' Q) → IsPointWord up a b (W Q) →
        SaddleAbove (if up then a else b) (W' Q) (W Q) ∨
          SaddleBelow (if up then a else b) (W' Q) (W Q))
    (hW : ∀ R, ∃ a b, W R = a ++ b ∧ (∀ p ∈ a, ∃ i, p = cap i) ∧ ∀ p ∈ b, ∃ i, p = cup i)
    (hW' : ∀ R, ∃ a b, W' R = a ++ b ∧ (∀ p ∈ a, ∃ i, p = cap i) ∧ ∀ p ∈ b, ∃ i, p = cup i)
    {q q' : ℕ → ℤ} (hq : ∀ i, i ≠ Q.1 → q i = q' i) (hqQ : q' Q.1 = q Q.1 + 1) {c : ℕ}
    (hS : towerAfter u.length (stateTower ls base ν (configPieces u ls base ν W) q) = c)
    (hS' : towerAfter u.length (stateTower ls base ν (configPieces u ls base ν W') q') = c) :
    ∃ f : towerArrow k u.length (stateTower ls base ν (configPieces u ls base ν W) q) hS ⟶
        towerArrow k u.length (stateTower ls base ν (configPieces u ls base ν W') q') hS',
      IsTopMove (2 * Q.1) f := by
  obtain ⟨j, P⟩ := Q
  dsimp only at hj hQ hq hqQ ⊢
  have hP : ∀ i, i ≠ j → configPieces u ls base ν W i = configPieces u ls base ν W' i :=
    fun i hi => configPieces_congr (fun p => hoff (i, p) fun e => hi (congrArg Prod.fst e))
      fun _ _ _ => rfl
  obtain ⟨pre, post, hlen, epre, eS, eS'⟩ := stateTower_surgery_junction (base := base) (μ := ν)
    (P := configPieces u ls base ν W) (P' := configPieces u ls base ν W') hj hP hq
  have hA := towerAfter_stateLevels (q := q) h.isState hb (j := j) hj
  rw [← epre, h.isState.bottoms_eq j hj] at hA
  have planar : ∀ {V : ℕ × ℕ → List PlanarPiece}, IsConfig u ls base ν V →
      IsPlanarWord (belowMultiplicities u ls base ν j).sum
        (aboveMultiplicities u ls base ν j).sum (sideWord (configPieces u ls base ν V j)) := by
    intro V hV
    obtain ⟨s, s₁, s₂, cr⟩ := (hV j hj).spec
    obtain ⟨f, f'⟩ := fits_sideWord s
    rw [s₁, s₂] at f'
    rw [s₁] at f
    exact ⟨f, wordCrossings_sideWord cr, f'⟩
  have hc : towerAfter (aboveMultiplicities u ls base ν j).sum post = c := by
    rw [eS, towerAfter_append, hA] at hS
    rw [← (planar h).after]
    rw [show ∀ x, stateStage ls base (configPieces u ls base ν W) q j :: x =
      [stateStage ls base (configPieces u ls base ν W) q j] ++ x from fun _ => rfl,
      towerAfter_append] at hS
    exact hS
  obtain ⟨D, D', hD, hD', hDD⟩ : ∃ D D' : Diagram (belowMultiplicities u ls base ν j).sum
      (aboveMultiplicities u ls base ν j).sum,
      HasSmoothing k _ (sideWord (configPieces u ls base ν W j)) D 0 ∧
      HasSmoothing k _ (sideWord (configPieces u ls base ν W' j)) D' 0 ∧
        IsApart (-1) D 0 D' 0 := by
    rcases hs with hs | hs
    · exact exists_isApart_levelPieces (h j hj) (h' j hj) hoff hQ hs hW hW'
    · obtain ⟨D, D', hD, hD', hDD⟩ := exists_isApart_levelPieces (k := k) (h' j hj) (h j hj)
        (fun R hR => (hoff R hR).symm) hQ hs hW' hW
      exact ⟨D', D, hD', hD, hDD.symm⟩
  obtain ⟨f, hf⟩ := exists_isTopMove (k := k) (hS := hS) (hS' := hS')
    (h := junctionBalance ls base j) (planar h) (planar h')
    (isTopPair_planarObj (q := junctionBalance ls base j + q j)
      (q' := junctionBalance ls base j + q' j) hD hD' hDD (by rw [hqQ]; ring))
    hA hc (by simpa [stateStage] using eS) (by simpa [stateStage] using eS')
  exact ⟨f, hlen ▸ hf⟩

/-! ### Saddles at a mark -/

variable {a c : ℕ}

/-- A cap and a cup below a cup on their right. -/
theorem wordMove_capCup_cup (hac : a ≤ c) (hc : c + 2 ≤ n) :
    WordMove n [cap a, cup a, cup (c + 2)] [cup (c + 2), cap a, cup a] := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  have e₁ : WordMove (n + 2) [cap a, cup a, cup (c + 2)] [cap a, cup c, cup a] :=
    .cons _ (by simp only [place, ins]; omega) (by
      simpa [PlanarPiece.after] using wordMove_cup_cup (n := n) hac (by omega))
  have h := WordMove.exchange (n := n + 2) (cap a) (cup (c - a))
    (by simp only [place, ins]; omega)
  simp only [PlanarPiece.move, place, ins, outs, Nat.add_zero,
    show a + (c - a) = c by omega, show a + 2 + (c - a) = c + 2 by omega] at h
  exact e₁.trans (h.append [cup a])

/-- **The left of two turnbacks on top.** -/
theorem saddle_turnback_left (hac : a ≤ c) (hc : c + 2 ≤ n) :
    SaddleAbove n [cap a, cup a, cup (c + 2)] [cup (c + 2)] ∧
      SaddleAbove (n + 2) [cap (c + 2), cap a, cup a, cup (c + 2)] [cap (c + 2), cup (c + 2)] := by
  have e := wordMove_capCup_cup hac hc
  refine ⟨⟨a, ?_, e⟩, ⟨a, ?_, .cons _ (by simp only [place, ins]; omega) ?_⟩⟩
  · simp only [wordAfter, PlanarPiece.after]; omega
  · simp only [wordAfter, PlanarPiece.after]; omega
  · simpa [PlanarPiece.after] using e

/-- **The right of two turnbacks on top.** -/
theorem saddle_turnback_right (hac : a ≤ c) (hc : c + 2 ≤ n) :
    SaddleAbove n [cap c, cup a, cup (c + 2)] [cup a] ∧
      SaddleAbove (n + 2) [cap (c + 2), cap a, cup a, cup (c + 2)] [cap a, cup a] := by
  have e : WordMove n [cap c, cup a, cup (c + 2)] [cup a, cap (c + 2), cup (c + 2)] :=
    ((wordMove_cup_cap hac hc).symm).append [cup (c + 2)]
  refine ⟨⟨c + 2, ?_, e⟩, ⟨c + 2, ?_, ?_⟩⟩
  · simp only [wordAfter, PlanarPiece.after]; omega
  · simp only [wordAfter, PlanarPiece.after]; omega
  · exact ((wordMove_cap_cap hac (by omega)).symm.append [cup a, cup (c + 2)]).trans
      (.cons _ (by simp only [place, ins]; omega) (by simpa [PlanarPiece.after] using e))

/-- **Two neighbouring places**: the turnback at either is a saddle from the pair of both. -/
theorem saddle_turnback_mixed (h : a + 1 = c ∨ c + 1 = a) (ha : a + 2 ≤ n) (hc : c + 2 ≤ n) :
    SaddleAbove n [cap a, cup a] [cap a, cup c] ∧ SaddleBelow n [cap c, cup c] [cap a, cup c] := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  have z₁ : WordMove n [cup c, cap a] [] := .zigzag h.symm (by omega) (by omega)
  refine ⟨⟨a, by simp only [wordAfter, PlanarPiece.after]; omega, ?_⟩, c, hc, ?_⟩
  · exact (WordMove.cons (cap a) (by simp only [place, ins]; omega)
      (by simpa [PlanarPiece.after] using z₁.append [cup a])).symm
  · refine (WordMove.cons (cap c) (by simp only [place, ins]; omega) ?_).symm
    simpa [PlanarPiece.after] using z₁.append [cup c]

end FoamCat

end
