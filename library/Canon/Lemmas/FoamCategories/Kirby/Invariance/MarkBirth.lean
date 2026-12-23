/-
The first two segments of a turn seen from two marks.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkStates
import Canon.Lemmas.FoamCategories.Kirby.Invariance.WindowSpans
import Canon.Lemmas.FoamCategories.Kirby.Windows.TurnSquares

/-!
# The circle at a moved mark

Between the births at the two marks stands a state with a small circle at the new mark and no
segment carried.  It is born there in the windows of both segments next to the mark, and the
first slide from the old mark followed by the change of states factors through it.

## Main definitions

* `FoamCat.TangleMarking.circleTower`: the state.

## Main results

* `FoamCat.TangleMarking.exists_markBirth`: its birth, with a retraction.
* `FoamCat.TangleMarking.IsMarkTurn.exists_birthSquare`: the first slide through it.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece

/-- A split move is a map of its window. -/
theorem IsSplitMove.isWindowMap {k : Type} [CommRing k] {n b pos : ℕ} {S S' : List TowerStage}
    {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'} (h : IsSplitMove pos f) :
    IsWindowMap pos f := by
  obtain ⟨_, _, _, _, _, _, m, c, hB, hB', g, -, -, hl⟩ := h
  exact ⟨m, c, _, _, hB, hB', g, rfl, rfl, hl⟩

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T) {m : Fin r → ℕ}
  {c : Fin r} {a : ℕ}

/-- A turn alone before its start leaves all points straight. -/
theorem turnWords_soloStart (Q : ℕ × ℕ) :
    M.turnWords (M.soloPairs m c a a 0).1 (M.soloPairs m c a a 0).2 Q = [] := by
  simp [turnWords, turnCap, turnCup, leftPairs, runTurn]

variable (c a) in
/-- The words with a small circle at the mark of `c`. -/
def circleWords (Q : ℕ × ℕ) : List PlanarPiece := if Q = M.point c then [cup a, cap a] else []

/-- The circle at the mark is a configuration. -/
theorem isConfig_circleWords (ha : a ≤ m c) :
    IsConfig u T.layers (cableBase m)
      (M.turnMultiplicity m (M.soloPairs m c a a 0).1 (M.soloPairs m c a a 0).2)
      (M.circleWords c a) := by
  have hν : ∀ s, M.turnMultiplicity m (M.soloPairs m c a a 0).1 (M.soloPairs m c a a 0).2 s =
      segmentBase T.layers m s := fun s => by
    rw [M.turnMultiplicity_solo (Nat.zero_le _)]
    simp
  have hbase : ∀ (i : Fin r) {x : ℕ} (hx : x < (M.path i).length),
      segmentBase T.layers m (M.path i)[x] = m i := fun i x hx => by
    obtain ⟨σ, hσ, hc, -⟩ := M.exists_pathSegment i hx
    simp [segmentBase, hσ, hc, cableBase]
  refine M.isConfig_of_path rfl (fun s σ hσ hn => ?_) (fun Q x hx hn => ?_)
    fun i x y hx hy _ => ?_
  · simp [hν, segmentBase, hσ, hn, cableBase]
  · refine if_neg fun e => ?_
    obtain ⟨-, d, hd⟩ := M.exists_point_strand c
    rw [← e, hx, Option.some.injEq] at hd
    simp [hd] at hn
  · simp only [hν, hbase i hx, hbase i hy, circleWords]
    split_ifs with e
    · rw [← M.pathPoint_zero] at e
      have hL := M.one_lt_length_path c
      obtain ⟨rfl, -⟩ := M.pathPoint_inj i hy (show 0 < (M.path c).length by omega) e
      simp [Fits, wordAfter, wordCrossings, PlanarPiece.place, PlanarPiece.ins,
        PlanarPiece.after, PlanarPiece.crossings, ha]
    · simp [Fits, wordAfter, wordCrossings]

/-- The state with a small circle at the mark of `c`. -/
def circleTower (m : Fin r → ℕ) (c : Fin r) (a : ℕ) (τ : Fin r → ℤ) : List TowerStage :=
  stateTower T.layers (cableBase m)
    (M.turnMultiplicity m (M.soloPairs m c a a 0).1 (M.soloPairs m c a a 0).2)
    (configPieces u T.layers (cableBase m)
      (M.turnMultiplicity m (M.soloPairs m c a a 0).1 (M.soloPairs m c a a 0).2)
      (M.circleWords c a))
    (M.levelShift fun i => -τ i)

/-- It ends on the top ends. -/
theorem towerAfter_circleTower (ha : a ≤ m c) (τ : Fin r → ℤ) :
    towerAfter u.length (M.circleTower m c a τ) = v.length :=
  (M.isConfig_circleWords ha).towerAfter_stateTower T.isPath rfl _

/-- The complex of the state. -/
abbrev circleObj (k : Type) [CommRing k] (ha : a ≤ m c) (τ : Fin r → ℤ) :
    (⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩ :=
  towerArrow k u.length (M.circleTower m c a τ) (M.towerAfter_circleTower ha τ)

/-- **The circle is born at the mark**, with a retraction in the windows of the layers next to
it, in both degrees. -/
theorem exists_markBirth {k : Type} [Field k] (ha : a ≤ m c) {τ τ₀ : Fin r → ℤ}
    (hτ : τ₀ = τ - Pi.single c 1 ∨ τ₀ = τ + Pi.single c 1) :
    ∃ (g : M.turnObj k (M.isTurnOn_soloPairs ha ha 0).1 (M.isTurnOn_soloPairs ha ha 0).2 τ₀ ⟶
        M.circleObj k ha τ)
      (g' : M.circleObj k ha τ ⟶
        M.turnObj k (M.isTurnOn_soloPairs ha ha 0).1 (M.isTurnOn_soloPairs ha ha 0).2 τ₀),
      ∀ j < T.layers.length, (M.point c).1 = j ∨ (M.point c).1 = j + 1 →
        IsWindowRetract (2 * j) 3 3 g g' := by
  obtain ⟨hJ, d, hd⟩ := M.exists_point_strand c
  have hP := (List.getElem?_eq_some_iff.1 hd).1
  have hs := M.levelShift_sub_single (i := c)
  have hc : ∀ up A B, IsPointWord up A B (M.circleWords c a ((M.point c).1, (M.point c).2)) →
      CirclesIn (if up then A else B)
        (M.turnWords (M.soloPairs m c a a 0).1 (M.soloPairs m c a a 0).2
          ((M.point c).1, (M.point c).2))
        (M.circleWords c a ((M.point c).1, (M.point c).2)) 1 := fun up A B hw => by
    simp only [turnWords_soloStart, circleWords, if_true] at hw ⊢
    obtain ⟨f, -⟩ := hw
    simp [Fits, PlanarPiece.place, PlanarPiece.ins] at f
    simpa using CirclesIn.insert (n := if up then A else B) (v := []) (x := []) (j := a)
      CirclesIn.refl (by simpa [wordAfter] using f.1)
  have hdown : ∀ i, M.levelShift (fun x => -τ x) i =
      M.levelShift (fun x => -(τ + Pi.single c 1 : Fin r → ℤ) x) i +
        if (M.point c).1 = i then 1 else 0 := fun i => by rw [← hs, add_sub_cancel_right]
  obtain ⟨g, g', h₁, h₂⟩ := exists_pointBirth (k := k) (base := cableBase m) rfl
    (M.isConfig_turns (M.isTurnOn_soloPairs ha ha 0).1 (M.isTurnOn_soloPairs ha ha 0).2)
    (M.isConfig_circleWords ha) hJ hP
    (fun Q hQ => by rw [turnWords_soloStart, circleWords, if_neg hQ]) hc
    (q := M.levelShift fun i => -τ₀ i) (q' := M.levelShift fun i => -τ i)
    (fun i hi => by
      rcases hτ with rfl | rfl
      · rw [hs, if_neg (Ne.symm hi), add_zero]
      · rw [hdown, if_neg (Ne.symm hi), add_zero])
    (by
      rcases hτ with rfl | rfl
      · exact Or.inl (by rw [hs, if_pos rfl])
      · exact Or.inr (by rw [hdown (M.point c).1, if_pos rfl]))
    (M.towerAfter_turnTower (M.isTurnOn_soloPairs ha ha 0).1
      (M.isTurnOn_soloPairs ha ha 0).2 τ₀) (M.towerAfter_circleTower ha τ)
  exact ⟨g, g', fun j hj hcase => hcase.elim (fun e => e ▸ h₁ (e ▸ hj)) fun e => h₂ j e.symm⟩

variable {M} {M' : TangleMarking T}

/-- **The first slide from the old mark** is, up to a unit, a split move to the circle at the new
mark, a split move from it and the change of states. -/
theorem IsMarkTurn.exists_birthSquare {k : Type} [Field k] (h : IsMarkTurn M M' c) {ha : a ≤ m c}
    (S : M.SoloMoves k m c a ha) (τ : Fin r → ℤ)
    {V : M'.turnObj k (M'.isTurnOn_soloPairs ha ha 1).1 (M'.isTurnOn_soloPairs ha ha 1).2 τ ⟶
      M.turnObj k (M.isTurnOn_soloPairs ha ha 2).1 (M.isTurnOn_soloPairs ha ha 2).2 τ}
    (hV : IsWindowIso (2 * M.stepLevel c 0) 3 3 V) :
    ∃ (F : M.turnObj k (M.isTurnOn_soloPairs ha ha 1).1 (M.isTurnOn_soloPairs ha ha 1).2 τ ⟶
        M'.circleObj k ha τ)
      (F₂ : M'.circleObj k ha τ ⟶
        M'.turnObj k (M'.isTurnOn_soloPairs ha ha 1).1 (M'.isTurnOn_soloPairs ha ha 1).2 τ),
      IsSplitMove (2 * M.stepLevel c 0) F ∧ IsSplitMove (2 * M.stepLevel c 1) F₂ ∧
        EqUpToUnit k (S.run.slide 0 τ) (F ≫ F₂ ≫ V) := by
  have hL := M.one_lt_length_path c
  have hL' := h.length_path
  have hA := fun n => M.isTurnOn_soloPairs (m := m) (i := c) ha ha n
  have hB := fun n => M'.isTurnOn_soloPairs (m := m) (i := c) ha ha n
  obtain ⟨t₀, σ, l, e₀, hT, hH, hl, R, hword, -⟩ :=
    h.exists_windowChange (m := m) ha (n := 1) le_rfl hL fun i => -τ i
  rw [← M.pathPoint_zero] at hT
  rw [h.point_eq] at hH
  have h0 : (M.path c)[0] = (M.stepLevel c 0, t₀) := by
    rw [← e₀]
    simp [List.getD, List.getElem?_eq_getElem (show 0 < (M.path c).length by omega)]
  obtain ⟨σ', hch, w, hw, hcirc⟩ := M.isTurnStepData_left (β := absentTurn c m) ha ha
    (M.isTurnOn_absentTurn c m) (fun _ => ⟨ha, ha⟩) hL fun e => absurd e one_ne_zero
  obtain ⟨σ₁, hch', -⟩ := M'.isTurnStepData_left (β := absentTurn c m) ha ha
    (M'.isTurnOn_absentTurn c m) (fun _ => ⟨ha, ha⟩) (show 0 < (M'.path c).length by omega)
    fun _ => rfl
  have es : (M'.path c)[0] = (M.path c)[1] := by
    have := h.getD_path (show 0 < (M.path c).length by omega)
    simpa [List.getD, List.getElem?_eq_getElem (show 0 < (M'.path c).length by omega),
      List.getElem?_eq_getElem hL, Nat.mod_eq_of_lt hL] using this
  have hlev : M.stepLevel c 1 = ((M.path c)[1]).1 := M.stepLevel_eq hL
  obtain ⟨l₁, hl₁, -⟩ := segmentAt_eq_some.1 (hch 0 0 fun _ _ _ => rfl).segment
  have hfree := M.isCapsCups_step (hA 1).1 (hA 1).2 hL hl₁ fun t ht => by
      rcases ht with rfl | rfl
      exacts [Or.inl ⟨rfl, min_eq_left hL.le⟩, Or.inr (Or.inl rfl)]
  obtain ⟨⟨j₁, t₁⟩, hjt⟩ : ∃ x, (M.path c)[1] = x := ⟨_, rfl⟩
  rw [hlev]
  simp only [hjt] at hw hcirc hfree hl₁ ⊢
  have hc := hch (M.levelShift fun i => -τ i) (M.levelShift fun i => -τ i) fun _ _ _ => rfl
  have hc' := hch' (M'.levelShift fun i => -τ i) (M'.levelShift fun i => -τ i) fun _ _ _ => rfl
  rw [hjt] at hc
  rw [es, hjt] at hc'
  obtain rfl : σ' = σ₁ := Option.some_injective _ (hc.segment.symm.trans hc'.segment)
  obtain ⟨σ₂, hσ₂, hσc, hT', hH'⟩ := M.exists_pathSegment c hL
  rw [hjt] at hσ₂
  obtain rfl : σ' = σ₂ := Option.some_injective _ (hc.segment.symm.trans hσ₂)
  simp only [show 1 + 1 = 2 from rfl] at hH' hcirc R hword hc
  have inj : ∀ {x y : ℕ}, x < (M.path c).length → y < (M.path c).length →
      M.pathPoint c x = M.pathPoint c y → x = y :=
    fun hx hy e => (M.pathPoint_inj c hx hy e).2
  have d₁₀ : M.pathPoint c 1 ≠ M.pathPoint c 0 := fun e => by
    have := inj hL (by omega) e; omega
  have d₁₂ : M.pathPoint c 1 ≠ M.pathPoint c 2 := fun e => by
    rcases Nat.lt_or_ge 2 (M.path c).length with hlt | hge
    · have := inj hL hlt e; omega
    · rw [show 2 = (M.path c).length by omega, M.pathPoint_length c] at e
      exact d₁₀ e
  have wA₁ := fun Q => M.turnWords_solo (m := m) (a := a) (i := c) (le_refl 1) hL.le Q
  have wA₂ := fun Q => M.turnWords_solo (m := m) (a := a) (i := c) (Nat.le_succ 1) (show 2 ≤ _
    from hL) Q
  have wB₁ := fun Q => M'.turnWords_solo (m := m) (a := a) (i := c) (le_refl 1) (by omega) Q
  simp only [h.pathPoint_eq] at wB₁
  have wZ : ∀ Q, M'.circleWords c a Q = if Q = M.pathPoint c 1 then [cup a, cap a] else [] :=
    fun Q => by rw [circleWords, h.point_eq]
  -- the four changes
  have L₀ : IsWindowChange u T.layers (cableBase m) (M.stepLevel c 0, t₀) σ
      (M.turnMultiplicity m (M.soloPairs m c a a 1).1 (M.soloPairs m c a a 1).2)
      (M'.turnMultiplicity m (M'.soloPairs m c a a 0).1 (M'.soloPairs m c a a 0).2)
      (M.turnWords (M.soloPairs m c a a 1).1 (M.soloPairs m c a a 1).2) (M'.circleWords c a)
      (M.levelShift fun i => -τ i) (M'.levelShift fun i => -τ i) :=
    { config := M.isConfig_turns (hA 1).1 (hA 1).2
      config' := M'.isConfig_circleWords ha
      segment := R.segment
      words_eq := fun Q hQ hQ' => by
        rw [hT] at hQ
        rw [hH] at hQ'
        simp [wA₁, wZ, hQ, hQ']
      mult_eq := fun s hs => by
        rw [M.turnMultiplicity_solo hL.le, M'.turnMultiplicity_solo (Nat.zero_le _)]
        simp [List.take_one, List.head?_eq_getElem?,
          List.getElem?_eq_getElem (show 0 < (M.path c).length by omega), h0, hs]
      shift_eq := R.symm.shift_eq }
  have R₀ : IsWindowChange u T.layers (cableBase m) (j₁, t₁) σ'
      (M'.turnMultiplicity m (M'.soloPairs m c a a 0).1 (M'.soloPairs m c a a 0).2)
      (M'.turnMultiplicity m (M'.soloPairs m c a a 1).1 (M'.soloPairs m c a a 1).2)
      (M'.circleWords c a) (M'.turnWords (M'.soloPairs m c a a 1).1 (M'.soloPairs m c a a 1).2)
      (M'.levelShift fun i => -τ i) (M'.levelShift fun i => -τ i) :=
    { config := M'.isConfig_circleWords ha
      config' := hc'.config'
      segment := hc'.segment
      words_eq := fun Q hQ hQ' => by
        have := hc'.words_eq Q hQ hQ'
        rw [← this, turnWords_soloStart, wZ, if_neg (hT' ▸ hQ)]
      mult_eq := hc'.mult_eq
      shift_eq := fun _ _ _ => rfl }
  have hm : segmentBase T.layers m (M.stepLevel c 0, t₀) = m c ∧
      segmentBase T.layers m (j₁, t₁) = m c := by
    obtain ⟨ρ, hρ, hρc, -⟩ := M.exists_pathSegment c (show 0 < (M.path c).length by omega)
    rw [h0] at hρ
    simp [segmentBase, hσ₂, hσc, hρ, hρc, cableBase]
  have hne : (j₁, t₁) ≠ (M.stepLevel c 0, t₀) := fun e => by
    have := (M.path_getElem_inj (hp := hL) (hq := (show 0 < (M.path c).length by omega))
      (hjt.trans (e.trans h0.symm))).2
    omega
  have hin₀ : (M.stepLevel c 0, t₀) ∈ (M.path c).take 1 :=
    List.mem_take_iff_getElem.2 ⟨0, by omega, h0⟩
  have hin₁ : (j₁, t₁) ∈ (M.path c).take 2 :=
    List.mem_take_iff_getElem.2 ⟨1, by omega, hjt⟩
  have hout : (j₁, t₁) ∉ (M.path c).take 1 := fun hmem => by
    obtain ⟨x, hx, ex⟩ := List.mem_take_iff_getElem.1 hmem
    obtain rfl : x = 0 := by omega
    exact hne (ex.symm.trans h0)
  let ν : Bool → Bool → ℕ × ℕ → ℕ := fun x y =>
    cond x (cond y (M'.turnMultiplicity m (M'.soloPairs m c a a 1).1 (M'.soloPairs m c a a 1).2)
        (M'.turnMultiplicity m (M'.soloPairs m c a a 0).1 (M'.soloPairs m c a a 0).2))
      (cond y (M.turnMultiplicity m (M.soloPairs m c a a 2).1 (M.soloPairs m c a a 2).2)
        (M.turnMultiplicity m (M.soloPairs m c a a 1).1 (M.soloPairs m c a a 1).2))
  let W : Bool → Bool → ℕ × ℕ → List PlanarPiece := fun x y =>
    cond x (cond y (M'.turnWords (M'.soloPairs m c a a 1).1 (M'.soloPairs m c a a 1).2)
        (M'.circleWords c a))
      (cond y (M.turnWords (M.soloPairs m c a a 2).1 (M.soloPairs m c a a 2).2)
        (M.turnWords (M.soloPairs m c a a 1).1 (M.soloPairs m c a a 1).2))
  let q : Bool → Bool → ℕ → ℤ := fun x _ =>
    cond x (M'.levelShift fun i => -τ i) (M.levelShift fun i => -τ i)
  have hadj : j₁ = M.stepLevel c 0 + 1 ∨ M.stepLevel c 0 = j₁ + 1 := by
    obtain ⟨-, -, -, -, ⟨-, e, -⟩ | ⟨-, e, -⟩⟩ := exists_slots_of_sharedEnd (P := σ'.tail) hne
      hc.segment R.segment (Or.inl rfl) (Or.inr (by rw [hH, hT']))
    exacts [Or.inl e, Or.inr e]
  have hcu : σ.head = σ'.tail → Fits (ν true false (M.stepLevel c 0, t₀)) [cup a] ∧
      wordAfter (ν true false (M.stepLevel c 0, t₀)) [cup a] =
        ν false false (M.stepLevel c 0, t₀) ∧ wordCrossings [cup a] = 0 ∧
      ∀ y, WordMove (ν true false (M.stepLevel c 0, t₀)) (W true y σ.head)
        ([cup a] ++ W false y σ.head) := by
    intro _
    have hν₀ : M'.turnMultiplicity m (M'.soloPairs m c a a 0).1 (M'.soloPairs m c a a 0).2
        (M.stepLevel c 0, t₀) = m c := by
      rw [M'.turnMultiplicity_solo (Nat.zero_le _)]
      simp [hm.1]
    have hν₁ : M.turnMultiplicity m (M.soloPairs m c a a 1).1 (M.soloPairs m c a a 1).2
        (M.stepLevel c 0, t₀) = m c + 2 := by
      rw [M.turnMultiplicity_solo hL.le, if_pos hin₀, hm.1]
    simp only [ν, W, cond_true, cond_false, hν₀, hν₁]
    refine ⟨by simp [Fits, PlanarPiece.place, PlanarPiece.ins, ha],
      by simp [wordAfter, PlanarPiece.after],
      by simp [wordCrossings, PlanarPiece.crossings], fun y => WordMove.of_eq ?_⟩
    cases y <;> simp [wA₁, wA₂, wB₁, wZ, hH, d₁₀, d₁₂]
  have hcd : σ.tail = σ'.head → Fits (ν false true (j₁, t₁)) [cap a] ∧
      wordAfter (ν false true (j₁, t₁)) [cap a] = ν false false (j₁, t₁) ∧
      wordCrossings [cap a] = 0 ∧
      ∀ x, WordMove (ν false true (j₁, t₁)) (W x true σ.tail) ([cap a] ++ W x false σ.tail) := by
    intro e
    have hν₂ : M.turnMultiplicity m (M.soloPairs m c a a 2).1 (M.soloPairs m c a a 2).2
        (j₁, t₁) = m c + 2 := by
      rw [M.turnMultiplicity_solo (show 2 ≤ _ from hL), if_pos hin₁, hm.2]
    have hν₁ : M.turnMultiplicity m (M.soloPairs m c a a 1).1 (M.soloPairs m c a a 1).2
        (j₁, t₁) = m c := by
      rw [M.turnMultiplicity_solo hL.le, if_neg hout, hm.2, Nat.add_zero]
    simp only [ν, W, cond_true, cond_false, hν₁, hν₂]
    refine ⟨by simp [Fits, PlanarPiece.place, PlanarPiece.ins]; omega,
      by simp [wordAfter, PlanarPiece.after],
      by simp [wordCrossings, PlanarPiece.crossings], fun x => WordMove.of_eq ?_⟩
    rw [hT, hH'] at e
    cases x <;> simp [wA₁, wA₂, wB₁, wZ, hT, e, d₁₂.symm]
  have hwL : ∀ N, WordMove N
      (W true false σ.tail ++ if σ.head = σ'.tail then [cup a] else W true false σ.head)
      (W false false σ.tail ++ if σ.head = σ'.tail then [] else W false false σ.head) := by
    intro N
    refine WordMove.of_eq ?_
    simp [W, wA₁, wZ, hT, hH, hT', d₁₀.symm]
  have hwR : ∀ N, WordMove N
      (W false true σ'.tail ++ if σ'.head = σ.tail then [cap a] else W false true σ'.head)
      (W false false σ'.tail ++ if σ'.head = σ.tail then [] else W false false σ'.head) := by
    intro N
    refine WordMove.of_eq ?_
    simp only [W, cond_true, cond_false, hT', hH', hT]
    split_ifs with e <;> simp [wA₁, wA₂, d₁₀, d₁₂, d₁₂.symm, e]
  obtain ⟨F, F₂, E, E₁, hF, hF₂, hE, hE₁, hcomm⟩ := IsWindowChange.exists_slideSquare (k := k)
    (ν := ν) (W := W) (q := q) (t := t₀) (t' := t₁) (σ := σ) (σ' := σ')
    (hS := fun x y => by
      cases x <;> cases y
      exacts [M.towerAfter_turnTower (hA 1).1 (hA 1).2 τ,
        M.towerAfter_turnTower (hA 2).1 (hA 2).2 τ, M'.towerAfter_circleTower ha τ,
        M'.towerAfter_turnTower (hB 1).1 (hB 1).2 τ])
    T.isPath rfl (fun y => by cases y; exacts [L₀, R.symm])
    (fun x => by cases x; exacts [hc, R₀]) hadj
    (cu := [cup a]) (cd := [cap a]) hcu hcd (hwL _) (hwR _)
    (fun _ => (h.levelShift_window _).2) (fun x => by cases x <;> rfl)
  refine ⟨F, F₂, hF, hF₂, ?_⟩
  have hq₁ : M.levelShift (fun i => -τ i) j₁ + M.levelShift (fun i => -τ i) (j₁ + 1) =
      M.levelShift (fun i => -τ i) j₁ + M.levelShift (fun i => -τ i) (j₁ + 1) + ((0 : ℕ) : ℤ) :=
    by simp
  have hmove := S.isRun.slide_move 0 τ (by omega)
  rw [show M.stepLevel c (0 + 1) = j₁ by rw [M.stepLevel_eq hL, hjt]] at hmove
  rw [if_neg one_ne_zero] at hcirc
  have u₁ : EqUpToUnit k (S.run.slide 0 τ) E := hc.eqUpToUnit_moves T.isPath hl₁ rfl hw hcirc hq₁
    hfree hmove (hc.isStageMove T.isPath hl₁ rfl hw hcirc hq₁ hfree hE)
  have := hV.isIso
  have hq₀ : M.levelShift (fun i => -τ i) (M.stepLevel c 0) +
      M.levelShift (fun i => -τ i) (M.stepLevel c 0 + 1) =
      M'.levelShift (fun i => -τ i) (M.stepLevel c 0) +
        M'.levelShift (fun i => -τ i) (M.stepLevel c 0 + 1) + ((0 : ℕ) : ℤ) := by
    rw [(h.levelShift_window _).2, Nat.cast_zero, add_zero]
  have hfree₂ := M.isCapsCups_layerThrough (hA 2).1 (hA 2).2 hl fun t ht h1 => by
    rcases ht with rfl | rfl <;> simp [leftPairs, runTurn] at h1
    omega
  have u₂ : EqUpToUnit k (inv V) E₁ := R.symm.eqUpToUnit_moves T.isPath hl rfl (.of_eq hword)
    .refl hq₀ hfree₂
    (R.symm.isStageMove T.isPath hl rfl (.of_eq hword) .refl hq₀ hfree₂
      hV.inv.retract.isSplitMove)
    (R.symm.isStageMove T.isPath hl rfl (.of_eq hword) .refl hq₀ hfree₂ hE₁)
  have key := ((u₁.comp_right (inv V)).trans (u₂.comp_left E)).comp_right V
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at key
  exact key.trans (.of_eq ((congrArg (· ≫ V) hcomm.symm).trans (Category.assoc _ _ _)))

end TangleMarking

end FoamCat

end
