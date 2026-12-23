/-
The dot of a turn at the mark passes the slides of its run.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.RunExists
import Canon.Lemmas.FoamCategories.Kirby.Windows.SlideDot

/-!
# Dots carried along runs

A parallel of the first segment carries a dot at the mark.  It is outside the window of every
slide but those in the layer of that segment, and there the parallel runs straight through the
other end of the segment.  So the dot passes the slides of a run up to a unit.

## Main definitions

* `FoamCat.TangleMarking.IsFirstDot`: the dot of a parallel of the first segment at the mark.

## Main results

* `FoamCat.TangleMarking.exists_isFirstDot`: it exists.
* `FoamCat.TangleMarking.TurnRun.eqUpToUnit_comp_carry`: it passes the slides up to a unit.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

/-- A composite along a sequence commutes up to a unit with maps across it. -/
theorem eqUpToUnit_seqComp_comm {k : Type} [CommRing k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] {X Y : ℕ → C} {f : ∀ n, X n ⟶ X (n + 1)} {g : ∀ n, Y n ⟶ Y (n + 1)}
    (D : ∀ n, X n ⟶ Y n) :
    ∀ N, (∀ n < N, EqUpToUnit k (D n ≫ g n) (f n ≫ D (n + 1))) →
      EqUpToUnit k (D 0 ≫ seqComp g N) (seqComp f N ≫ D N)
  | 0, _ => .of_eq ((Category.comp_id _).trans (Category.id_comp _).symm)
  | N + 1, h => by
    have h₁ := (eqUpToUnit_seqComp_comm D N fun n hn => h n (hn.trans N.lt_succ_self)).comp_right
      (g N)
    rw [Category.assoc, Category.assoc] at h₁
    simpa only [seqComp, Category.assoc] using
      h₁.trans ((h N N.lt_succ_self).comp_left (seqComp f N))

variable {r : ℕ} {u : List Bool} {ls : List (TangleLayer r)} {base : Option (Fin r) → ℕ}

/-- The place of a parallel beside a layer depends on that layer alone. -/
theorem junctionPlace_congr_layer {ν ν' : ℕ × ℕ → ℕ} {Q : ℕ × ℕ} {j : ℕ}
    (hQ : Q.1 = j ∨ Q.1 = j + 1) (h : ∀ t, ν (j, t) = ν' (j, t)) (a : ℕ) :
    junctionPlace u ls base ν (decide (Q.1 = j)) Q a =
      junctionPlace u ls base ν' (decide (Q.1 = j)) Q a := by
  obtain ⟨i, P⟩ := Q
  simp only at hQ
  rcases hQ with rfl | rfl
  · have e : aboveMultiplicities u ls base ν i = aboveMultiplicities u ls base ν' i := by
      unfold aboveMultiplicities
      cases ls[i]? <;> simp [h]
    simp [junctionPlace, e]
  · have e : belowMultiplicities u ls base ν (j + 1) =
        belowMultiplicities u ls base ν' (j + 1) := by
      unfold belowMultiplicities
      cases ls[j]? <;> simp [h]
    simp [junctionPlace, e]

namespace TangleMarking

variable {v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T) {k : Type} [Field k]
  {m : Fin r → ℕ} {i : Fin r}

/-- The map is the dot of the parallel `A` of the first segment of the component `i` at its mark,
in the configuration of a pair of turns. -/
def IsFirstDot (m : Fin r → ℕ) (i : Fin r) (P : Turn r × Turn r) (A : ℕ) {n b : ℕ}
    {S S' : List TowerStage} {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    (f : towerArrow k n S hS ⟶ towerArrow k n S' hS') : Prop :=
  IsPointDot (2 * (M.point i).1)
    (junctionPlace u T.layers (cableBase m) (M.turnMultiplicity m P.1 P.2)
      (decide ((M.point i).1 = M.stepLevel i 0)) (M.point i) A) f

theorem point_side (i : Fin r) :
    (M.point i).1 = M.stepLevel i 0 ∨ (M.point i).1 = M.stepLevel i 0 + 1 := by
  have h := M.one_lt_length_path i
  rw [M.stepLevel_eq (show 0 < (M.path i).length by omega)]
  exact (M.path_layer i (show 0 < (M.path i).length by omega)).2 (Or.inl rfl)

variable {P : Turn r × Turn r} {A : ℕ}

/-- A parallel of the first segment has a place at the mark. -/
theorem exists_firstPlace (hP : M.IsTurnOn m P.1 ∧ M.IsTurnOn m P.2)
    (hA : A < M.turnMultiplicity m P.1 P.2 ((M.path i).getD 0 (0, 0))) :
    let Ps := configPieces u T.layers (cableBase m) (M.turnMultiplicity m P.1 P.2)
      (M.turnWords P.1 P.2) (M.point i).1
    ∃ y : Fin (sideBottoms Ps).sum ⊕ Fin (sideTops Ps).sum, Sum.map Fin.val Fin.val y =
      junctionPlace u T.layers (cableBase m) (M.turnMultiplicity m P.1 P.2)
        (decide ((M.point i).1 = M.stepLevel i 0)) (M.point i) A := by
  have hL : 0 < (M.path i).length := Nat.zero_lt_of_lt (M.one_lt_length_path i)
  obtain ⟨σ, hσ, -, ht, -⟩ := M.exists_pathSegment i hL
  obtain ⟨l, hl, hs⟩ := segmentAt_eq_some.1 hσ
  have hj := (List.getElem?_eq_some_iff.1 hl).1
  have hst := (M.isConfig_turns hP.1 hP.2).isState
  rw [List.getD, List.getElem?_eq_getElem hL, Option.getD_some] at hA
  obtain ⟨eA, eB⟩ := exists_junctionPlace (u := u) (base := cableBase m)
    (μ := M.turnMultiplicity m P.1 P.2) hl hs (Q := M.point i)
    (Or.inl (ht.trans (M.pathPoint_zero i))) hA
  have hside := M.point_side i
  rw [M.stepLevel_eq hL] at hside ⊢
  rcases hside with e | e
  · obtain ⟨x, y, hx, rfl, hy⟩ := eA e
    exact ⟨.inr ⟨_, (sum_take_add_lt hy).trans_eq (by rw [hst.tops_eq _ (by omega), e])⟩,
      by rw [decide_eq_true e, hx]; rfl⟩
  · obtain ⟨x, y, hx, rfl, hy⟩ := eB e
    exact ⟨.inl ⟨_, (sum_take_add_lt hy).trans_eq (by rw [hst.bottoms_eq _ (by omega), e])⟩,
      by rw [decide_eq_false (show (M.point i).1 ≠ _ by omega), hx]; rfl⟩

/-- **The dot of a parallel of the first segment exists** at every step of two degrees. -/
theorem exists_isFirstDot (hP : M.IsTurnOn m P.1 ∧ M.IsTurnOn m P.2)
    (hA : A < M.turnMultiplicity m P.1 P.2 ((M.path i).getD 0 (0, 0))) {τ τ' : Fin r → ℤ}
    (h : IsDotStep i τ τ') :
    ∃ f : M.turnObj k hP.1 hP.2 τ ⟶ M.turnObj k hP.1 hP.2 τ', M.IsFirstDot m i P A f := by
  obtain ⟨y, hy⟩ := M.exists_firstPlace hP hA
  obtain ⟨hj, -, -⟩ := M.exists_point_strand i
  have key : ∀ (q : ℕ → ℤ) {b : ℕ}, q = bumpShift (M.levelShift fun j => -τ j) (M.point i).1 →
      ∀ (hS : towerAfter u.length (M.turnTower P.1 P.2 m τ) = b)
        (hS' : towerAfter u.length (stateTower T.layers (cableBase m)
          (M.turnMultiplicity m P.1 P.2) (configPieces u T.layers (cableBase m)
            (M.turnMultiplicity m P.1 P.2) (M.turnWords P.1 P.2)) q) = b),
      ∃ f : towerArrow k u.length _ hS ⟶ towerArrow k u.length _ hS',
        IsPointDot (2 * (M.point i).1) (Sum.map Fin.val Fin.val y) f := by
    rintro q b rfl hS hS'
    obtain ⟨f, hf⟩ := exists_isLevelDot (k := k) (hS := hS) (hS' := hS')
      (M.isConfig_turns hP.1 hP.2).isState rfl hj y
    exact ⟨f, hf.isPointDot⟩
  obtain ⟨f, hf⟩ := key _ (M.levelShift_bump h) (M.towerAfter_turnTower hP.1 hP.2 τ)
    (M.towerAfter_turnTower hP.1 hP.2 τ')
  exact ⟨f, show IsPointDot _ _ _ from hy ▸ hf⟩

variable {P' : Turn r × Turn r} {n : ℕ}

/-- **A slide passed by the dot**, up to a unit. -/
theorem eqUpToUnit_firstDot_slide (hP : M.IsTurnOn m P.1 ∧ M.IsTurnOn m P.2)
    (hP' : M.IsTurnOn m P'.1 ∧ M.IsTurnOn m P'.2) (hn : n < (M.path i).length) (hn0 : n ≠ 0)
    (hstep : M.IsTurnStepData m i n hn P P')
    (hfree : ∀ t, t = P.1 ∨ t = P.2 →
      t.comp = i ∧ t.reach = n ∨ t.reach = 0 ∨ t.reach = (M.path t.comp).length)
    (hA : A < M.turnMultiplicity m P.1 P.2 ((M.path i).getD 0 (0, 0)))
    (hQ : 2 ≤ n → M.turnWords P.1 P.2 (M.pathPoint i 1) = [] ∧
      M.turnWords P'.1 P'.2 (M.pathPoint i 1) = [])
    {τ τ' : Fin r → ℤ} (h : IsDotStep i τ τ')
    {g : ∀ τ, M.turnObj k hP.1 hP.2 τ ⟶ M.turnObj k hP'.1 hP'.2 τ}
    (hg : ∀ τ, IsStageMove (2 * M.stepLevel i n) _ _ (M.towerAfter_turnTower hP.1 hP.2 τ)
      (M.towerAfter_turnTower hP'.1 hP'.2 τ) (g τ))
    (hdot : ∀ pos Q, IsOutside (M.stepLevel i n) pos Q → ∀ D D', IsPointDot pos Q D →
      IsPointDot pos Q D' → D ≫ g τ' = g τ ≫ D')
    {f : M.turnObj k hP.1 hP.2 τ ⟶ M.turnObj k hP.1 hP.2 τ'}
    {f' : M.turnObj k hP'.1 hP'.2 τ ⟶ M.turnObj k hP'.1 hP'.2 τ'}
    (hf : M.IsFirstDot m i P A f) (hf' : M.IsFirstDot m i P' A f') :
    EqUpToUnit k (f ≫ g τ') (g τ ≫ f') := by
  have hL : 0 < (M.path i).length := Nat.zero_lt_of_lt (M.one_lt_length_path i)
  have hside := M.point_side i
  obtain ⟨σ, hch, w, hw, hcirc⟩ := hstep
  rw [if_neg hn0] at hcirc
  have hc := hch (M.levelShift fun j => -τ j) (M.levelShift fun j => -τ j) fun _ _ _ => rfl
  have hne : (M.path i)[0] ≠ (M.path i)[n] := fun e =>
    hn0 (((M.isCircuit i).1.2.1.getElem_inj_iff).1 e).symm
  rw [M.stepLevel_eq hn] at hg hdot
  by_cases hj : ((M.path i)[n]).1 = ((M.path i)[0]).1
  · -- the slide is in the layer of the first segment
    have hn2 : 2 ≤ n := by
      by_contra hlt
      obtain rfl : n = 1 := by omega
      exact M.layer_ne_first hn hj
    obtain ⟨ρ, hρ, -, ht, hh⟩ := M.exists_pathSegment i hL
    obtain ⟨l, hl, hs⟩ := segmentAt_eq_some.1 hρ
    rw [← hj] at hl
    have hword : WordMove (startMultiplicity ((M.path i)[n]).1
        (belowMultiplicities u T.layers (cableBase m) (M.turnMultiplicity m P.1 P.2)
          ((M.path i)[n]).1)
        (aboveMultiplicities u T.layers (cableBase m) (M.turnMultiplicity m P.1 P.2)
          (((M.path i)[n]).1 + 1)) σ)
        (M.turnWords P.1 P.2 σ.tail ++ M.turnWords P.1 P.2 σ.head)
        (M.turnWords P'.1 P'.2 σ.tail ++ M.turnWords P'.1 P'.2 σ.head) := by
      cases hcirc
      exact hw.symm
    have hf₀ := M.isCapsCups_step hP.1 hP.2 hn hl hfree
    obtain ⟨hQ₁, hQ₂⟩ := hQ hn2
    have e0 : (M.path i)[0] = (((M.path i)[n]).1, ((M.path i)[0]).2) := Prod.ext hj.symm rfl
    unfold IsFirstDot at hf hf'
    rw [M.stepLevel_eq hL, ← hj] at hf hf'
    rw [← hj] at hs
    rw [List.getD, List.getElem?_eq_getElem hL, Option.getD_some, e0] at hA
    exact hc.eqUpToUnit_slide_levelDot T.isPath rfl hl hword hf₀ hs
      (hc.mult_eq _ fun e => hne (e0.trans e)).symm hA
      (Or.inl ⟨ht.trans (M.pathPoint_zero i), hh⟩) hQ₁ hQ₂ (M.levelShift_bump h)
      (fun q => (M.isConfig_turns hP.1 hP.2).towerAfter_stateTower T.isPath rfl q)
      (fun q => (M.isConfig_turns hP'.1 hP'.2).towerAfter_stateTower T.isPath rfl q)
      hf hf' (hg τ) (hg τ')
  · -- it does not meet the first layer
    refine .of_eq (hdot _ _ ?_ f f' hf ?_)
    · rw [M.stepLevel_eq hL] at hside ⊢
      refine ⟨by omega, fun e => ?_, fun e => ?_⟩
      · simp [junctionPlace, show (M.point i).1 ≠ ((M.path i)[0]).1 by omega]
      · simp [junctionPlace, show (M.point i).1 = ((M.path i)[0]).1 by omega]
    · unfold IsFirstDot at hf'
      rwa [junctionPlace_congr_layer hside fun t => ?_]
      rw [M.stepLevel_eq hL]
      exact (hc.mult_eq (((M.path i)[0]).1, t) fun e => hj (congrArg Prod.fst e).symm)

namespace TurnRun

variable {M} {pr : ℕ → Turn r × Turn r} {hp : ∀ n, M.IsTurnOn m (pr n).1 ∧ M.IsTurnOn m (pr n).2}
  {F : M.TurnRun k m i pr hp}

/-- **The dot of a parallel of the first segment passes the slides up to a unit**, if the parallel
runs straight through the other end once the turn has left it. -/
theorem IsRun.eqUpToUnit_comp_carry (hF : F.IsRun)
    (hstep : ∀ n (hn : n < (M.path i).length), M.IsTurnStepData m i n hn (pr n) (pr (n + 1)))
    (hfree : ∀ n, n < (M.path i).length → ∀ t, t = (pr n).1 ∨ t = (pr n).2 →
      t.comp = i ∧ t.reach = n ∨ t.reach = 0 ∨ t.reach = (M.path t.comp).length)
    (hA : ∀ n, n ≠ 0 →
      A < M.turnMultiplicity m (pr n).1 (pr n).2 ((M.path i).getD 0 (0, 0)))
    (hQ : ∀ n, 2 ≤ n → n ≤ (M.path i).length →
      M.turnWords (pr n).1 (pr n).2 (M.pathPoint i 1) = [])
    {τ τ' : Fin r → ℤ} (h : IsDotStep i τ τ')
    {f : M.turnObj k (hp 1).1 (hp 1).2 τ ⟶ M.turnObj k (hp 1).1 (hp 1).2 τ'}
    {f' : M.turnObj k (hp ((M.path i).length - 1 + 1)).1 (hp ((M.path i).length - 1 + 1)).2 τ ⟶
      M.turnObj k (hp ((M.path i).length - 1 + 1)).1 (hp ((M.path i).length - 1 + 1)).2 τ'}
    (hf : M.IsFirstDot m i (pr 1) A f)
    (hf' : M.IsFirstDot m i (pr ((M.path i).length - 1 + 1)) A f') :
    EqUpToUnit k (f ≫ F.carry τ') (F.carry τ ≫ f') := by
  choose D hD using fun n => M.exists_isFirstDot (k := k) (hp (n + 1)) (hA (n + 1) n.succ_ne_zero) h
  rw [IsPointDot.eq hf (hD 0), IsPointDot.eq hf' (hD _)]
  exact eqUpToUnit_seqComp_comm D _ fun n hn =>
    M.eqUpToUnit_firstDot_slide (hp (n + 1)) (hp (n + 2)) (by omega) n.succ_ne_zero
      (hstep (n + 1) (by omega)) (hfree (n + 1) (by omega)) (hA (n + 1) n.succ_ne_zero)
      (fun h2 => ⟨hQ _ h2 (by omega), hQ _ (by omega) (by omega)⟩) h
      (fun τ => hF.slide_move n τ (by omega))
      (fun pos Q => hF.slide_dot n τ τ' pos Q (by omega)) (hD n) (hD (n + 1))

end TurnRun

end TangleMarking

end FoamCat

end
