/-
A word on two bundles put into a configuration that is straight there.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.CutStates
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PassRows
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PassStates
import Canon.Lemmas.FoamCategories.Kirby.Windows.TurnTower

/-!
# Configurations off the site

A configuration that is straight on two neighbouring bundles of a level, whatever happens to the
other components, takes a word on these bundles in two new stages at the level: a stage of the
word and an empty one, either above the junction of the level or below it.  The two ways are
isomorphic through three planar stages.

## Main definitions

* `FoamCat.IsOffSite`: straight at the two bundles.
* `FoamCat.offSiteTower`: the tower with the word.

## Main results

* `FoamCat.IsOffSite.towerAfter_offSiteTower`: it fits.
* `FoamCat.IsOffSite.valid_rows`: the rows at the level.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

/-- Straight strands below leave words side by side. -/
theorem stackPieces_straight_left : ∀ {H : List (ℕ × List PlanarPiece)} {l : List ℕ},
    sideBottoms H = l → stackPieces (l.map fun n => (n, [])) H = H
  | [], _, rfl => rfl
  | p :: H, _, rfl => by
    have := stackPieces_straight_left (H := H) rfl
    simp only [stackPieces, sideBottoms, List.map_map] at this
    simp [stackPieces, sideBottoms, this]

/-- Straight strands above leave words side by side. -/
theorem stackPieces_straight_right : ∀ {H : List (ℕ × List PlanarPiece)} {l : List ℕ},
    H.length = l.length → stackPieces H (l.map fun n => (n, [])) = H
  | [], [], _ => rfl
  | p :: H, n :: l, e => by
    have := stackPieces_straight_right (H := H) (l := l) (by simpa using e)
    simp only [stackPieces] at this
    simp [stackPieces, this]

variable {r : ℕ} (u : List Bool) (ls : List (TangleLayer r)) (base : Option (Fin r) → ℕ)

/-- The parallels between the junction of the level `j` and a word put below it, if `above`, or
above it. -/
def offSiteMid (ν : ℕ × ℕ → ℕ) (j : ℕ) (above : Bool) : List ℕ :=
  bif above then belowMultiplicities u ls base ν j else aboveMultiplicities u ls base ν j

/-- The parallels to the left of the two bundles. -/
def offSiteShift (ν : ℕ × ℕ → ℕ) (j P₀ : ℕ) (above : Bool) : ℕ :=
  ((offSiteMid u ls base ν j above).take P₀).sum

/-- **The tower of a configuration with the word `β`** on the bundles `P₀`, `P₀ + 1` of the level
`j`, in a stage of shift `g` beside an empty one of shift `g₀`: below the junction of the level if
`above` and above it otherwise. -/
def offSiteTower (j P₀ : ℕ) (ν : ℕ × ℕ → ℕ) (W : ℕ × ℕ → List PlanarPiece) (above : Bool)
    (q : ℕ → ℤ) (g g₀ : ℤ) (β : List PlanarPiece) : List TowerStage :=
  let S := stateTower ls base ν (configPieces u ls base ν W) q
  let γ : TowerStage := (0, g, β.map (PlanarPiece.move (offSiteShift u ls base ν j P₀ above)))
  bif above then S.take (2 * j) ++ (0, g₀, []) :: γ :: S.drop (2 * j)
  else S.take (2 * j + 1) ++ γ :: (0, g₀, []) :: S.drop (2 * j + 1)

/-- The rows beside the two bundles at the level. -/
def offSiteRows (j P₀ : ℕ) (ν : ℕ × ℕ → ℕ) (W : ℕ × ℕ → List PlanarPiece) (above : Bool) :
    PassRows :=
  let L := configPieces u ls base ν W j
  let I := (offSiteMid u ls base ν j above).map fun n => (n, ([] : List PlanarPiece))
  { lowLeft := bif above then I.take P₀ else L.take P₀
    lowRight := bif above then I.drop (P₀ + 2) else L.drop (P₀ + 2)
    highLeft := bif above then L.take P₀ else I.take P₀
    highRight := bif above then L.drop (P₀ + 2) else I.drop (P₀ + 2) }

/-- **The configuration is straight on the bundles `P₀`, `P₀ + 1` of the level `j`**, which have
`n₁` and `n₂` parallels, and closes no circle at a point of that level. -/
structure IsOffSite (j P₀ n₁ n₂ : ℕ) (ν : ℕ × ℕ → ℕ) (W : ℕ × ℕ → List PlanarPiece) : Prop where
  config : IsConfig u ls base ν W
  base_none : base none = 1
  pos : 0 < j
  lt : j < ls.length
  inRange : P₀ + 1 < (levelWord u ls j).length
  left : W (j, P₀) = []
  right : W (j, P₀ + 1) = []
  width_left : (belowMultiplicities u ls base ν j)[P₀]? = some n₁
  width_right : (belowMultiplicities u ls base ν j)[P₀ + 1]? = some n₂
  capsCups : ∀ p ∈ configPieces u ls base ν W j, IsCapsCups p.1 p.2

variable {u ls base} {v : List Bool} {j P₀ n₁ n₂ : ℕ} {ν : ℕ × ℕ → ℕ}
  {W : ℕ × ℕ → List PlanarPiece} {q : ℕ → ℤ} (h : IsOffSite u ls base j P₀ n₁ n₂ ν W)
  (above : Bool)

include h

/-- The pieces and parallels at a straight bundle. -/
theorem IsOffSite.getElem?_bundle {P n : ℕ}
    (hP : P = P₀ ∧ n = n₁ ∨ P = P₀ + 1 ∧ n = n₂) :
    (configPieces u ls base ν W j)[P]? = some (n, []) ∧
      (offSiteMid u ls base ν j above)[P]? = some n := by
  obtain ⟨hlt, hW, hn⟩ : P < (levelWord u ls j).length ∧ W (j, P) = [] ∧
      (belowMultiplicities u ls base ν j)[P]? = some n := by
    have := h.inRange
    rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨by omega, h.left, h.width_left⟩, ⟨this, h.right, h.width_right⟩]
  obtain ⟨x, A, B, -, hA, hB, e, hw⟩ := (h.config j h.lt.le).getElem hlt
  obtain rfl := Option.some.inj (hn.symm.trans hA)
  rw [hW] at e hw
  obtain rfl : n = B := by
    obtain ⟨-, hw, -⟩ := hw
    rcases x with ⟨c, _ | _⟩
    exacts [hw.symm, hw]
  refine ⟨e.trans ?_, ?_⟩
  · cases x.2 <;> simp [pointPiece, turnWord]
  · cases above <;> simp [offSiteMid, hA, hB]

/-- The lengths of the lists of the level. -/
theorem IsOffSite.length_eq :
    (configPieces u ls base ν W j).length = (levelWord u ls j).length ∧
      (offSiteMid u ls base ν j above).length = (levelWord u ls j).length := by
  obtain ⟨a, b, -⟩ := h.config j h.lt.le
  exact ⟨(h.config j h.lt.le).length_levelPieces, by cases above <;> assumption⟩

/-- **The rows are the junction and straight strands.** -/
theorem IsOffSite.valid_rows :
    (offSiteRows u ls base j P₀ ν W above).Valid ∧
      (offSiteRows u ls base j P₀ ν W above).low n₁ n₂ =
        (bif above then (offSiteMid u ls base ν j above).map fun n => (n, [])
          else configPieces u ls base ν W j) ∧
      (offSiteRows u ls base j P₀ ν W above).high n₁ n₂ =
        (bif above then configPieces u ls base ν W j
          else (offSiteMid u ls base ν j above).map fun n => (n, [])) := by
  obtain ⟨eL, eI⟩ := h.getElem?_bundle above (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨eL', eI'⟩ := h.getElem?_bundle above (Or.inr ⟨rfl, rfl⟩)
  set L := configPieces u ls base ν W j
  set l := offSiteMid u ls base ν j above with hl
  set I := l.map fun n => (n, ([] : List PlanarPiece)) with hI
  have cutI : I = I.take P₀ ++ (n₁, []) :: (n₂, []) :: I.drop (P₀ + 2) :=
    eq_take_pair_drop (by simp [I, eI]) (by simp [I, eI'])
  have cutL : L = L.take P₀ ++ (n₁, []) :: (n₂, []) :: L.drop (P₀ + 2) :=
    eq_take_pair_drop eL eL'
  obtain ⟨sL, bL, tL, cL⟩ := (h.config j h.lt.le).spec
  have sI : IsSide I := fun p hp => by
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 hp
    exact trivial
  have cI : ∀ p ∈ I, wordCrossings p.2 = 0 ∧ IsCapsCups p.1 p.2 := fun p hp => by
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 hp
    exact ⟨rfl, isCapsCups_nil n⟩
  have bI : sideBottoms I = l ∧ sideTops I = l := by
    simp [I, sideBottoms, sideTops, Function.comp_def, wordAfter]
  have lenL : L.length = l.length := (h.length_eq above).1.trans (h.length_eq above).2.symm
  cases above
  · have tL' : sideTops L = l := tL
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    all_goals simp only [offSiteRows, PassRows.low, PassRows.high, cond_false, ← hl, ← hI]
    · exact fun p hp => sL p (List.mem_of_mem_take hp)
    · exact fun p hp => sL p (List.mem_of_mem_drop hp)
    · exact fun p hp => sI p (List.mem_of_mem_take hp)
    · exact fun p hp => sI p (List.mem_of_mem_drop hp)
    · simpa [sideBottoms, sideTops, List.map_take] using
        congrArg (List.take P₀) (bI.1.trans tL'.symm)
    · simpa [sideBottoms, sideTops, List.map_drop] using
        congrArg (List.drop (P₀ + 2)) (bI.1.trans tL'.symm)
    · exact fun p hp => cL p (by
        rcases List.mem_append.1 hp with hp | hp
        exacts [List.mem_of_mem_take hp, List.mem_of_mem_drop hp])
    · exact fun p hp => (cI p (by
        rcases List.mem_append.1 hp with hp | hp
        exacts [List.mem_of_mem_take hp, List.mem_of_mem_drop hp])).1
    · exact fun p hp => (cI p (by
        rcases List.mem_append.1 hp with hp | hp
        exacts [List.mem_of_mem_take hp, List.mem_of_mem_drop hp])).2
    · intro p hp
      simp only [stackPieces, ← List.take_zipWith, ← List.drop_zipWith] at hp
      rw [show List.zipWith _ L I = L from stackPieces_straight_right lenL] at hp
      exact h.capsCups p (by
        rcases List.mem_append.1 hp with hp | hp
        exacts [List.mem_of_mem_take hp, List.mem_of_mem_drop hp])
    · exact cutL.symm
    · exact cutI.symm
  · have bL' : sideBottoms L = l := bL
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    all_goals simp only [offSiteRows, PassRows.low, PassRows.high, cond_true, ← hl, ← hI]
    · exact fun p hp => sI p (List.mem_of_mem_take hp)
    · exact fun p hp => sI p (List.mem_of_mem_drop hp)
    · exact fun p hp => sL p (List.mem_of_mem_take hp)
    · exact fun p hp => sL p (List.mem_of_mem_drop hp)
    · simpa [sideBottoms, sideTops, List.map_take] using
        congrArg (List.take P₀) (bL'.trans bI.2.symm)
    · simpa [sideBottoms, sideTops, List.map_drop] using
        congrArg (List.drop (P₀ + 2)) (bL'.trans bI.2.symm)
    · exact fun p hp => (cI p (by
        rcases List.mem_append.1 hp with hp | hp
        exacts [List.mem_of_mem_take hp, List.mem_of_mem_drop hp])).1
    · exact fun p hp => cL p (by
        rcases List.mem_append.1 hp with hp | hp
        exacts [List.mem_of_mem_take hp, List.mem_of_mem_drop hp])
    · exact fun p hp => h.capsCups p (by
        rcases List.mem_append.1 hp with hp | hp
        exacts [List.mem_of_mem_take hp, List.mem_of_mem_drop hp])
    · intro p hp
      simp only [stackPieces, ← List.take_zipWith, ← List.drop_zipWith] at hp
      rw [show List.zipWith _ I L = L from stackPieces_straight_left bL'] at hp
      exact h.capsCups p (by
        rcases List.mem_append.1 hp with hp | hp
        exacts [List.mem_of_mem_take hp, List.mem_of_mem_drop hp])
    · exact cutI.symm
    · exact cutL.symm

/-- The two rows stack to the junction. -/
theorem IsOffSite.stack_rows :
    stackPieces (offSiteRows u ls base j P₀ ν W false).lowLeft
        (offSiteRows u ls base j P₀ ν W false).highLeft =
      stackPieces (offSiteRows u ls base j P₀ ν W true).lowLeft
        (offSiteRows u ls base j P₀ ν W true).highLeft ∧
    stackPieces (offSiteRows u ls base j P₀ ν W false).lowRight
        (offSiteRows u ls base j P₀ ν W false).highRight =
      stackPieces (offSiteRows u ls base j P₀ ν W true).lowRight
        (offSiteRows u ls base j P₀ ν W true).highRight := by
  obtain ⟨-, bL, -, -⟩ := (h.config j h.lt.le).spec
  have key : stackPieces (configPieces u ls base ν W j)
        ((offSiteMid u ls base ν j false).map fun n => (n, [])) =
      stackPieces ((offSiteMid u ls base ν j true).map fun n => (n, []))
        (configPieces u ls base ν W j) :=
    (stackPieces_straight_right ((h.length_eq false).1.trans (h.length_eq false).2.symm)).trans
      (stackPieces_straight_left (l := offSiteMid u ls base ν j true) bL).symm
  simp only [stackPieces] at key
  simp [offSiteRows, stackPieces, ← List.take_zipWith, ← List.drop_zipWith, key]

/-- The parallels at the word. -/
theorem IsOffSite.sum_mid :
    (sideTops ((offSiteRows u ls base j P₀ ν W above).low n₁ n₂)).sum =
        (offSiteMid u ls base ν j above).sum ∧
      (sideBottoms ((offSiteRows u ls base j P₀ ν W above).high n₁ n₂)).sum =
        (offSiteMid u ls base ν j above).sum ∧
      ∀ β, (offSiteRows u ls base j P₀ ν W above).middle β =
        β.map (PlanarPiece.move (offSiteShift u ls base ν j P₀ above)) := by
  obtain ⟨-, eL, eH⟩ := h.valid_rows above
  obtain ⟨-, bL, tL, -⟩ := (h.config j h.lt.le).spec
  simp only [sideBottoms, sideTops] at bL tL
  rw [eL, eH]
  cases above <;>
    simp [PassRows.middle, offSiteRows, offSiteShift, offSiteMid, sideBottoms, sideTops,
      configPieces, bL, tL, Function.comp_def, wordAfter, List.map_take]

/-- The middle word is planar. -/
theorem IsOffSite.planar_middle {β : List PlanarPiece}
    (hβ : IsPlanarWord (n₁ + n₂) (n₁ + n₂) β) :
    IsPlanarWord (offSiteMid u ls base ν j above).sum (offSiteMid u ls base ν j above).sum
      (β.map (PlanarPiece.move (offSiteShift u ls base ν j P₀ above))) := by
  have e := (h.valid_rows above).1.planar_middle (a := n₁) (b := n₂) (a' := n₁) (b' := n₂) hβ
  obtain ⟨e₁, e₂, e₃⟩ := h.sum_mid above
  rwa [e₁, e₂, e₃] at e

/-- **The window at the level.** -/
theorem IsOffSite.exists_window
    (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
      (v.map fun b => (none, b))) :
    ∃ pre post : List TowerStage, pre.length = 2 * j ∧
      towerAfter u.length pre = (sideBottoms (configPieces u ls base ν W j)).sum ∧
      towerAfter (sideTops (configPieces u ls base ν W j)).sum post = v.length ∧
      stateTower ls base ν (configPieces u ls base ν W) q =
        pre ++ stateStage ls base (configPieces u ls base ν W) q j :: post ∧
      ∀ g g₀ β,
        offSiteTower u ls base j P₀ ν W above q g g₀ β = pre ++
          ((bif above then
            [(0, g₀, []), (0, g, β.map (PlanarPiece.move (offSiteShift u ls base ν j P₀ above))),
              stateStage ls base (configPieces u ls base ν W) q j]
          else [stateStage ls base (configPieces u ls base ν W) q j,
            (0, g, β.map (PlanarPiece.move (offSiteShift u ls base ν j P₀ above))),
            (0, g₀, [])]) ++ post) := by
  obtain ⟨pre, post, hl, hpre, eS, -⟩ := stateTower_surgery_junction (μ := ν) (base := base)
    (P := configPieces u ls base ν W) (P' := configPieces u ls base ν W) (q := q) (q' := q)
    h.lt.le (fun _ _ => rfl) fun _ _ => rfl
  have hst := h.config.isState
  have hbase := h.base_none
  obtain ⟨s, -⟩ := (h.config j h.lt.le).spec
  have e₀ : towerAfter u.length pre = (sideBottoms (configPieces u ls base ν W j)).sum := by
    rw [hpre, towerAfter_stateLevels hst hbase h.lt.le, hst.bottoms_eq j h.lt.le]
  refine ⟨pre, post, hl, e₀, ?_, eS, fun g g₀ β => ?_⟩
  · have := h.config.towerAfter_stateTower hp hbase q
    rwa [eS, towerAfter_append, e₀, towerAfter_stage_cons,
      show towerAfter (sideBottoms (configPieces u ls base ν W j)).sum
        [stateStage ls base (configPieces u ls base ν W) q j] = _ from (fits_sideWord s).2] at this
  · unfold offSiteTower
    rw [eS]
    cases above
    · simp only [cond_false, List.take_append, List.drop_append, hl,
        List.take_of_length_le (show pre.length ≤ 2 * j + 1 by omega),
        List.drop_of_length_le (show pre.length ≤ 2 * j + 1 by omega), Nat.add_sub_cancel_left]
      simp
    · simp only [cond_true, List.take_append, List.drop_append, hl,
        List.take_of_length_le (show pre.length ≤ 2 * j by omega),
        List.drop_of_length_le (show pre.length ≤ 2 * j by omega), Nat.sub_self]
      simp

/-- **The tower fits.** -/
theorem IsOffSite.towerAfter_offSiteTower
    (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
      (v.map fun b => (none, b))) {β : List PlanarPiece}
    (hβ : IsPlanarWord (n₁ + n₂) (n₁ + n₂) β) (q : ℕ → ℤ) (g g₀ : ℤ) :
    towerAfter u.length (offSiteTower u ls base j P₀ ν W above q g g₀ β) = v.length := by
  obtain ⟨pre, post, -, e₀, e₁, -, e⟩ := h.exists_window (q := q) above hp
  obtain ⟨s, bL, tL, -⟩ := (h.config j h.lt.le).spec
  have hm := (h.planar_middle above hβ).after
  have hs := (fits_sideWord (show IsSide (configPieces u ls base ν W j) from s)).2
  rw [e, towerAfter_append, e₀, towerAfter_append, ← e₁]
  congr 1
  cases above <;> simp only [cond_false, cond_true, towerAfter_three, wordAfter_append,
    stateStage, TowerStage.word]
  · have et : (sideTops (configPieces u ls base ν W j)).sum =
        (offSiteMid u ls base ν j false).sum := congrArg List.sum tL
    rw [hs, et, hm]
    rfl
  · have eb : (sideBottoms (configPieces u ls base ν W j)).sum =
        (offSiteMid u ls base ν j true).sum := congrArg List.sum bL
    rw [show ∀ n, wordAfter n [] = n from fun _ => rfl, eb, hm, ← eb, hs]

end FoamCat

end
