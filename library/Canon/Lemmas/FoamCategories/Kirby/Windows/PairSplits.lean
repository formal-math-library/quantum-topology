/-
Turns side by side split their towers and their dots pass.
-/
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SoloDots
import Canon.Lemmas.FoamCategories.Kirby.Windows.PairTurns
import Canon.Lemmas.FoamCategories.Kirby.Windows.RunSplitting

/-!
# Splittings and dots of two turns

A run, its death and the dot of the left parallel of its turn at the mark split the tower of the
turn that has gone all the way round.  The dot of either of two turns passes the birth and the
death of the other up to units and its saddles exactly.

## Main definitions

* `FoamCat.TangleMarking.splitTurn`: the split turn of a run.
* `FoamCat.TangleMarking.soloSplit`, `FoamCat.TangleMarking.PairMoves.leftSplit`,
  `FoamCat.TangleMarking.PairMoves.rightSplit`: the split turns alone and beside another.

## Main results

* `FoamCat.TangleMarking.PairMoves.dot_birth_left`, `…dot_death_left`, `…dot_up_left`,
  `…dot_down_left` and the four for the right turn.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

theorem EqUpToUnit.conj_birth {k : Type} [CommRing k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] {X X' A A' B B' : C} {d : X ⟶ X'} {e : X ⟶ A} {e' : X' ⟶ A'} {D : A ⟶ A'}
    {g : A ⟶ B} {g' : A' ⟶ B'} {D' : B ⟶ B'} (h : EqUpToUnit k (D ≫ g') (g ≫ D'))
    (he : d ≫ e' = e ≫ D) : EqUpToUnit k (d ≫ e' ≫ g') ((e ≫ g) ≫ D') := by
  rw [← Category.assoc, he, Category.assoc, Category.assoc]
  exact h.comp_left e

theorem EqUpToUnit.conj_death {k : Type} [CommRing k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] {X X' A A' B B' : C} {d : X ⟶ X'} {e : A ⟶ X} {e' : A' ⟶ X'} {D : A ⟶ A'}
    {g : B ⟶ A} {g' : B' ⟶ A'} {D' : B ⟶ B'} (h : EqUpToUnit k (D' ≫ g') (g ≫ D))
    (he : e ≫ d = D ≫ e') : EqUpToUnit k (D' ≫ g' ≫ e') ((g ≫ e) ≫ d) := by
  rw [Category.assoc, he, ← Category.assoc, ← Category.assoc g]
  exact h.comp_right e'

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T} {k : Type}
  [Field k] {m : Fin r → ℕ} {i : Fin r} {pr : ℕ → Turn r × Turn r}
  {hp : ∀ n, M.IsTurnOn m (pr n).1 ∧ M.IsTurnOn m (pr n).2}

/-- The split turn of a run, its dot on the parallel `A`. -/
def splitTurn (F : M.TurnRun k m i pr hp)
    {X : (Fin r → ℤ) → ((⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩)}
    (hX : ∀ τ, X τ = M.turnObj k (hp 0).1 (hp 0).2 τ) (hF : F.IsRun)
    (hstep : ∀ n (hn : n < (M.path i).length), M.IsTurnStepData m i n hn (pr n) (pr (n + 1)))
    (hfree : ∀ n, n < (M.path i).length → ∀ t, t = (pr n).1 ∨ t = (pr n).2 →
      t.comp = i ∧ t.reach = n ∨ t.reach = 0 ∨ t.reach = (M.path t.comp).length)
    {A : ℕ} (hpar : M.IsRunParallel m i pr A) :
    SplitTurn k X (fun τ => M.turnObj k (hp (M.lastStep i)).1 (hp (M.lastStep i)).2 τ)
      (Pi.single i 1) where
  birth h := runBirth F hX h
  death h := runDeath F hX hF h
  dot h := M.firstDot k _ (hp (M.lastStep i))
    (Nat.lt_of_succ_lt (hpar.lt (M.lastStep i) (Nat.succ_ne_zero _))) h
  split {t t₁ t₂ s s₀} h h₀ h₁ hd h₂ h₂' := by
    obtain ⟨θ, θ', hs, -⟩ := hF.exists_isSplitting hstep hfree hpar
      (isDotStep_of_eq hd) (isDotStep_of_eq h₂)
      (d := M.firstDot k _ (hp (M.lastStep i))
        (Nat.lt_of_succ_lt (hpar.lt (M.lastStep i) (Nat.succ_ne_zero _))) hd)
      (d' := M.firstDot k _ (hp (M.lastStep i))
        (Nat.lt_of_succ_lt (hpar.lt (M.lastStep i) (Nat.succ_ne_zero _))) h₂)
      (isFirstDot_firstDot _ _ _) (isFirstDot_firstDot _ _ _)
    refine ⟨θ, θ / θ', ?_⟩
    have e₁ : M.turnObj k (hp 0).1 (hp 0).2 (t - Pi.single i 1) = X s := by
      rw [hX s, h, add_sub_cancel_right]
    have e₀ : M.turnObj k (hp 0).1 (hp 0).2 (t₁ - Pi.single i 1) = X s₀ := by
      rw [hX s₀, h₁, add_sub_cancel_right]
    simpa [runBirth, runDeath, Units.val_div_eq_div_val] using
      hs.of_iso (Iso.refl _) (eqToIso e₁) (eqToIso e₀)

theorem isFirstDot_dot {F : M.TurnRun k m i pr hp}
    {X : (Fin r → ℤ) → ((⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩)}
    {hX : ∀ τ, X τ = M.turnObj k (hp 0).1 (hp 0).2 τ} {hF : F.IsRun}
    {hstep : ∀ n (hn : n < (M.path i).length), M.IsTurnStepData m i n hn (pr n) (pr (n + 1))}
    {hfree : ∀ n, n < (M.path i).length → ∀ t, t = (pr n).1 ∨ t = (pr n).2 →
      t.comp = i ∧ t.reach = n ∨ t.reach = 0 ∨ t.reach = (M.path t.comp).length}
    {A : ℕ} {hpar : M.IsRunParallel m i pr A} {t t' : Fin r → ℤ}
    (h : t = t' + (Pi.single i 1 + Pi.single i 1)) :
    M.IsFirstDot m i (pr (M.lastStep i)) A ((splitTurn F hX hF hstep hfree hpar).dot h) :=
  isFirstDot_firstDot (hp (M.lastStep i))
    (Nat.lt_of_succ_lt (hpar.lt (M.lastStep i) (Nat.succ_ne_zero _))) h

/-- The place of a parallel at a mark sees the cable by the multiplicities alone. -/
theorem junctionPlace_cables {m m' : Fin r → ℕ} {μ μ' : ℕ × ℕ → ℕ} (h : μ = μ') (above : Bool)
    (c : Fin r) (A : ℕ) :
    junctionPlace u T.layers (cableBase m) μ above (M.point c) A =
      junctionPlace u T.layers (cableBase m') μ' above (M.point c) A := by
  subst h
  obtain ⟨e₁, e₂⟩ := sideMultiplicities_base (T := T) (m := m) (m' := m') μ
    (M.exists_point_strand c).1
  simp [junctionPlace, e₁, e₂]

variable (M k)

/-- The split turn of a turn alone. -/
def soloSplit {a : ℕ} (ha : a ≤ m i) :
    SplitTurn k (fun τ => M.colourArrow k τ m) (fun τ => M.fullObj k ha τ) (Pi.single i 1) :=
  splitTurn (M.soloChoice k m i a ha).run (M.colourArrow_eq_solo k ha)
    (M.soloChoice k m i a ha).isRun
    (fun n hn => M.isTurnStepData_left ha ha (M.isTurnOn_absentTurn i m) (fun _ => ⟨ha, ha⟩) hn
      fun _ => rfl)
    (fun n hn t ht => by
      rcases ht with rfl | rfl
      exacts [Or.inl ⟨rfl, min_eq_left hn.le⟩, Or.inr (Or.inl rfl)])
    (isRunParallel_left ha (M.isTurnOn_absentTurn i m) (fun _ => ⟨ha, ha⟩) (Or.inl rfl))

variable {M k}

/-- The multiplicities of a turn all the way round beside another one. -/
theorem turnMultiplicity_beside {α β γ : Turn r} (hα : α.reach = (M.path α.comp).length)
    (hβ : β.reach = γ.reach) (hc : β.comp = γ.comp) {δ : Turn r} (hδ : δ.reach = 0) :
    M.turnMultiplicity m α β = M.turnMultiplicity (addTwo m α.comp) γ δ := by
  funext s
  simp [turnMultiplicity, turnExtra, hα, hβ, hc, hδ, addTwo,
    ← M.segmentBase_full (m := m) α.comp s]

namespace PairMoves

variable {j : Fin r} {a c c' : ℕ} {m₁ m₂ m₃ : Fin r → ℕ}
  {P : GenFamily.TurnPair i j a c c' m m₁ m₂ m₃}

theorem reach_last (i : Fin r) (a : ℕ) :
    (M.runTurn i a a (M.lastStep i)).reach = (M.path i).length := by
  simp [runTurn, M.lastStep_eq i]

/-- The split left turn beside the right one. -/
def leftSplit (S : M.PairMoves k P) :
    SplitTurn k (fun τ => M.fullObj k P.right_le τ)
      (fun τ => M.pairObj k P.left_le P.right_le τ) (Pi.single i 1) :=
  splitTurn S.left (M.fullObj_eq_leftPairs k P.left_le P.right_le) S.isRun_left
    (fun n hn => M.isTurnStepData_left P.left_le P.left_le
      (M.isTurnOn_runTurn P.right_le P.right_le _) (fun e => ⟨P.order e, P.order e⟩) hn
      fun _ => rfl)
    (fun n hn t ht => by
      rcases ht with rfl | rfl
      exacts [Or.inl ⟨rfl, min_eq_left hn.le⟩, Or.inr (Or.inr (reach_last j c))])
    (isRunParallel_left P.left_le (M.isTurnOn_runTurn P.right_le P.right_le _)
      (fun e => ⟨P.order e, P.order e⟩) (Or.inr (reach_last j c)))

/-- The split right turn beside the left one. -/
def rightSplit (S : M.PairMoves k P) :
    SplitTurn k (fun τ => M.fullObj k P.left_le τ)
      (fun τ => M.pairObj k P.left_le P.right_le τ) (Pi.single j 1) :=
  splitTurn S.right (M.fullObj_eq_rightPairs k P.left_le P.right_le) S.isRun_right
    (fun n hn => M.isTurnStepData_right P.right_le P.right_le
      (M.isTurnOn_runTurn P.left_le P.left_le _) (fun e => P.order e) hn fun _ => rfl)
    (fun n hn t ht => by
      rcases ht with rfl | rfl
      exacts [Or.inr (Or.inr (reach_last i a)), Or.inl ⟨rfl, min_eq_left hn.le⟩])
    (isRunParallel_right P.right_le (M.isTurnOn_runTurn P.left_le P.left_le _)
      (Or.inr (reach_last i a)))

theorem rightParallel (P : GenFamily.TurnPair i j a c c' m m₁ m₂ m₃) :
    (c + if (M.runTurn i a a (M.lastStep i)).comp = j ∧
      1 ≤ (M.runTurn i a a (M.lastStep i)).reach then 2 else 0) = c' := by
  rw [P.moved, reach_last]
  simp only [runTurn, show 1 ≤ (M.path i).length from (M.one_lt_length_path i).le, and_true]
  split_ifs <;> rfl

theorem isFirstDot_soloSplit {a : ℕ} (ha : a ≤ m i) {t t' : Fin r → ℤ}
    (h : t = t' + (Pi.single i 1 + Pi.single i 1)) :
    M.IsFirstDot m i (M.soloPairs m i a a (M.lastStep i)) a ((M.soloSplit k ha).dot h) :=
  isFirstDot_dot h

variable (S : M.PairMoves k P)

theorem isFirstDot_leftSplit {t t' : Fin r → ℤ} (h : t = t' + (Pi.single i 1 + Pi.single i 1)) :
    M.IsFirstDot m i (M.runTurn i a a (M.lastStep i), M.runTurn j c c (M.lastStep j)) a
      (S.leftSplit.dot h) := by
  unfold leftSplit
  exact isFirstDot_dot (pr := M.leftPairs i a a (M.runTurn j c c (M.lastStep j))) (F := S.left) h

theorem isFirstDot_rightSplit {t t' : Fin r → ℤ} (h : t = t' + (Pi.single j 1 + Pi.single j 1)) :
    M.IsFirstDot m j (M.runTurn i a a (M.lastStep i), M.runTurn j c c (M.lastStep j)) c'
      (S.rightSplit.dot h) := by
  have e : M.IsFirstDot m j (M.runTurn i a a (M.lastStep i), M.runTurn j c c (M.lastStep j))
      (c + if (M.runTurn i a a (M.lastStep i)).comp = j ∧
        1 ≤ (M.runTurn i a a (M.lastStep i)).reach then 2 else 0)
      (S.rightSplit.dot h) := by
    unfold rightSplit
    exact isFirstDot_dot (pr := M.rightPairs j c c (M.runTurn i a a (M.lastStep i)))
      (F := S.right) h
  rwa [rightParallel P] at e

/-- The multiplicities at the two sides of the saddle of the left turn. -/
theorem turnMultiplicity_left (P : GenFamily.TurnPair i j a c c' m m₁ m₂ m₃) :
    M.turnMultiplicity m (M.runTurn i a a (M.lastStep i)) (M.runTurn j c c (M.lastStep j)) =
      M.turnMultiplicity m₁ (M.runTurn j c' c' (M.lastStep j)) (absentTurn j m₁) := by
  obtain rfl := P.left.eq_addTwo
  exact turnMultiplicity_beside (reach_last i a) (by simp [reach_last]) rfl rfl

/-- The parallel `c` of the right turn passes the run of the left one, to become `c'`. -/
theorem passes_left {τ τ' : Fin r → ℤ} (h : IsDotStep j τ τ')
    {D₁ : M.pairObj k P.left_le P.right_le τ ⟶ M.pairObj k P.left_le P.right_le τ'}
    (h₁ : M.IsFirstDot m j
      (M.runTurn i a a (M.lastStep i), M.runTurn j c c (M.lastStep j)) c' D₁) :
    (∀ (D₀ : M.turnObj k
        (M.isTurnOn_leftPairs P.left_le P.left_le (M.isTurnOn_runTurn P.right_le P.right_le _) 0).1
        (M.isTurnOn_leftPairs P.left_le P.left_le (M.isTurnOn_runTurn P.right_le P.right_le _) 0).2
        (τ - Pi.single i 1) ⟶ M.turnObj k
        (M.isTurnOn_leftPairs P.left_le P.left_le (M.isTurnOn_runTurn P.right_le P.right_le _) 0).1
        (M.isTurnOn_leftPairs P.left_le P.left_le (M.isTurnOn_runTurn P.right_le P.right_le _) 0).2
        (τ' - Pi.single i 1)),
      M.IsFirstDot m j (M.leftPairs i a a (M.runTurn j c c (M.lastStep j)) 0) c D₀ →
        EqUpToUnit k (D₀ ≫ S.left.cupPart τ') (S.left.cupPart τ ≫ D₁)) ∧
    ∀ (D₀ : M.turnObj k
        (M.isTurnOn_leftPairs P.left_le P.left_le (M.isTurnOn_runTurn P.right_le P.right_le _) 0).1
        (M.isTurnOn_leftPairs P.left_le P.left_le (M.isTurnOn_runTurn P.right_le P.right_le _) 0).2
        (τ + Pi.single i 1) ⟶ M.turnObj k
        (M.isTurnOn_leftPairs P.left_le P.left_le (M.isTurnOn_runTurn P.right_le P.right_le _) 0).1
        (M.isTurnOn_leftPairs P.left_le P.left_le (M.isTurnOn_runTurn P.right_le P.right_le _) 0).2
        (τ' + Pi.single i 1)),
      M.IsFirstDot m j (M.leftPairs i a a (M.runTurn j c c (M.lastStep j)) 0) c D₀ →
        EqUpToUnit k (D₁ ≫ S.left.capPart S.isRun_left τ')
          (S.left.capPart S.isRun_left τ ≫ D₀) := by
  have hi := M.one_lt_length_path i
  have hstep := fun n hn => M.isTurnStepData_left (n := n) P.left_le P.left_le
    (M.isTurnOn_runTurn P.right_le P.right_le (M.lastStep j))
    (fun e => ⟨P.order e, P.order e⟩) hn fun _ => rfl
  have hc := P.right_le
  have hlast := reach_last (M := M) j c
  by_cases e : i = j
  · subst e
    have hord := P.order rfl
    obtain rfl : c' = c + 2 := by simpa using P.moved
    have hpar := isRunParallel_left (M := M) P.left_le
      (M.isTurnOn_runTurn P.right_le P.right_le (M.lastStep i))
      (fun _ => ⟨hord, hord⟩) (Or.inr hlast)
    have hA : ∀ n x (hx : x < (M.path i).length), c + (if x < n then 2 else 0) <
        M.turnMultiplicity m (M.leftPairs i a a (M.runTurn i c c (M.lastStep i)) n).1
          (M.leftPairs i a a (M.runTurn i c c (M.lastStep i)) n).2 (M.path i)[x] := fun n x hx => by
      simp only [leftPairs, M.turnMultiplicity_path i _ _ hx, runTurn, true_and, lastStep_eq,
        min_self, if_pos hx]
      split_ifs <;> omega
    have hA₁ : ∀ n, n ≠ 0 → c + 2 <
        M.turnMultiplicity m (M.leftPairs i a a (M.runTurn i c c (M.lastStep i)) n).1
          (M.leftPairs i a a (M.runTurn i c c (M.lastStep i)) n).2
          ((M.path i).getD 0 (0, 0)) := fun n hn => by
      simpa [List.getD, List.getElem?_eq_getElem (show 0 < (M.path i).length by omega),
        Nat.pos_of_ne_zero hn] using hA n 0 (by omega)
    have hA₀' : ∀ x (hx : x < (M.path i).length), x ≠ 0 → c <
        M.turnMultiplicity m (M.leftPairs i a a (M.runTurn i c c (M.lastStep i)) 1).1
          (M.leftPairs i a a (M.runTurn i c c (M.lastStep i)) 1).2 (M.path i)[x] :=
      fun x hx h0 => by simpa [Nat.lt_one_iff, h0] using hA 1 x hx
    have hfree : ∀ n, n < (M.path i).length → ∀ t,
        t = (M.leftPairs i a a (M.runTurn i c c (M.lastStep i)) n).1 ∨
          t = (M.leftPairs i a a (M.runTurn i c c (M.lastStep i)) n).2 →
        t.comp = i ∧ t.reach = n ∨ t.reach = 0 ∨ t.reach = (M.path t.comp).length :=
      fun n hn t ht => by
        rcases ht with rfl | rfl
        exacts [Or.inl ⟨rfl, min_eq_left hn.le⟩, Or.inr (Or.inr hlast)]
    have hcap : strandAfter (M.turnWords (M.leftPairs i a a (M.runTurn i c c (M.lastStep i)) 1).1
        (M.leftPairs i a a (M.runTurn i c c (M.lastStep i)) 1).2 (M.pathPoint i 1)) (c + 2) =
          some c := by
      simp [hpar.cap_eq, strandAfter, show ¬ c + 2 < a by omega, hord]
    have hrest : ∀ x, 2 ≤ x → x < (M.path i).length →
        M.turnWords (M.leftPairs i a a (M.runTurn i c c (M.lastStep i)) 1).1
          (M.leftPairs i a a (M.runTurn i c c (M.lastStep i)) 1).2 (M.pathPoint i x) = [] :=
      fun x h2 hx => by
        simp only [leftPairs]
        rw [M.turnWords_between _ _
          (M.isTurnOn_runTurn P.left_le P.left_le 1).reach_le
          (M.isTurnOn_runTurn P.right_le P.right_le _).reach_le i (by omega) hx]
        simp [runTurn, min_eq_left hi.le, show 1 ≠ x by omega, lastStep_eq,
          show (M.path i).length ≠ x by omega]
    exact ⟨fun D₀ h₀ => TurnRun.IsRun.eqUpToUnit_cupPart_firstDot hfree hA₁
        (fun x hx => by simpa using hA 0 x hx) hA₀' hcap hpar.straight hrest h S.isRun_left hstep
        h₀ h₁,
      fun D₀ h₀ => TurnRun.IsRun.eqUpToUnit_capPart_firstDot hfree hA₁
        (fun x hx => by simpa using hA 0 x hx) hA₀' hcap hpar.straight hrest h S.isRun_left hstep
        h₀ h₁⟩
  · obtain rfl : c' = c := by simpa [e] using P.moved
    have hA : ∀ n x (hx : x < (M.path j).length), c' <
        M.turnMultiplicity m (M.leftPairs i a a (M.runTurn j c' c' (M.lastStep j)) n).1
          (M.leftPairs i a a (M.runTurn j c' c' (M.lastStep j)) n).2 (M.path j)[x] :=
      fun n x hx => by
        simp only [leftPairs, M.turnMultiplicity_path j _ _ hx, runTurn, e, false_and, if_false,
          true_and, lastStep_eq, min_self, if_pos hx]
        omega
    have hfree : ∀ n, n ≤ (M.path i).length → ∀ t,
        t = (M.leftPairs i a a (M.runTurn j c' c' (M.lastStep j)) n).1 ∨
          t = (M.leftPairs i a a (M.runTurn j c' c' (M.lastStep j)) n).2 →
        t.comp = j → t.reach = 0 ∨ t.reach = (M.path j).length := fun n _ t ht => by
      rcases ht with rfl | rfl
      exacts [fun h => absurd h e, fun _ => Or.inr hlast]
    exact ⟨fun D₀ h₀ => .of_eq (S.isRun_left.comp_cupPart_firstDot hstep hfree hA h h₀ h₁),
      fun D₀ h₀ => .of_eq (S.isRun_left.comp_capPart_firstDot hstep hfree hA h h₀ h₁)⟩

/-- The parallel `a` of the left turn passes the run of the right one. -/
theorem passes_right {τ τ' : Fin r → ℤ} (h : IsDotStep i τ τ')
    {D₁ : M.pairObj k P.left_le P.right_le τ ⟶ M.pairObj k P.left_le P.right_le τ'}
    (h₁ : M.IsFirstDot m i
      (M.runTurn i a a (M.lastStep i), M.runTurn j c c (M.lastStep j)) a D₁) :
    (∀ (D₀ : M.turnObj k
        (M.isTurnOn_rightPairs P.right_le P.right_le (M.isTurnOn_runTurn P.left_le P.left_le _) 0).1
        (M.isTurnOn_rightPairs P.right_le P.right_le (M.isTurnOn_runTurn P.left_le P.left_le _) 0).2
        (τ - Pi.single j 1) ⟶ M.turnObj k
        (M.isTurnOn_rightPairs P.right_le P.right_le (M.isTurnOn_runTurn P.left_le P.left_le _) 0).1
        (M.isTurnOn_rightPairs P.right_le P.right_le (M.isTurnOn_runTurn P.left_le P.left_le _) 0).2
        (τ' - Pi.single j 1)),
      M.IsFirstDot m i (M.rightPairs j c c (M.runTurn i a a (M.lastStep i)) 0) a D₀ →
        EqUpToUnit k (D₀ ≫ S.right.cupPart τ') (S.right.cupPart τ ≫ D₁)) ∧
    ∀ (D₀ : M.turnObj k
        (M.isTurnOn_rightPairs P.right_le P.right_le (M.isTurnOn_runTurn P.left_le P.left_le _) 0).1
        (M.isTurnOn_rightPairs P.right_le P.right_le (M.isTurnOn_runTurn P.left_le P.left_le _) 0).2
        (τ + Pi.single j 1) ⟶ M.turnObj k
        (M.isTurnOn_rightPairs P.right_le P.right_le (M.isTurnOn_runTurn P.left_le P.left_le _) 0).1
        (M.isTurnOn_rightPairs P.right_le P.right_le (M.isTurnOn_runTurn P.left_le P.left_le _) 0).2
        (τ' + Pi.single j 1)),
      M.IsFirstDot m i (M.rightPairs j c c (M.runTurn i a a (M.lastStep i)) 0) a D₀ →
        EqUpToUnit k (D₁ ≫ S.right.capPart S.isRun_right τ')
          (S.right.capPart S.isRun_right τ ≫ D₀) := by
  have hj := M.one_lt_length_path j
  have hstep := fun n hn => M.isTurnStepData_right (n := n) P.right_le P.right_le
    (M.isTurnOn_runTurn P.left_le P.left_le (M.lastStep i)) (fun e => P.order e) hn fun _ => rfl
  have ha := P.left_le
  have hlast := reach_last (M := M) i a
  by_cases e : i = j
  · subst e
    have hord := P.order rfl
    have hpar := isRunParallel_right (M := M) P.right_le
      (M.isTurnOn_runTurn P.left_le P.left_le (M.lastStep i)) (Or.inr hlast)
    have hA : ∀ n x (hx : x < (M.path i).length), a <
        M.turnMultiplicity m (M.rightPairs i c c (M.runTurn i a a (M.lastStep i)) n).1
          (M.rightPairs i c c (M.runTurn i a a (M.lastStep i)) n).2 (M.path i)[x] :=
        fun n x hx => by
      simp only [rightPairs, M.turnMultiplicity_path i _ _ hx, runTurn, true_and, lastStep_eq,
        min_self, if_pos hx]
      omega
    have hA₁ : ∀ n, n ≠ 0 → a <
        M.turnMultiplicity m (M.rightPairs i c c (M.runTurn i a a (M.lastStep i)) n).1
          (M.rightPairs i c c (M.runTurn i a a (M.lastStep i)) n).2
          ((M.path i).getD 0 (0, 0)) := fun n _ => by
      simpa [List.getD, List.getElem?_eq_getElem (show 0 < (M.path i).length by omega)]
        using hA n 0 (by omega)
    have hfree : ∀ n, n < (M.path i).length → ∀ t,
        t = (M.rightPairs i c c (M.runTurn i a a (M.lastStep i)) n).1 ∨
          t = (M.rightPairs i c c (M.runTurn i a a (M.lastStep i)) n).2 →
        t.comp = i ∧ t.reach = n ∨ t.reach = 0 ∨ t.reach = (M.path t.comp).length :=
      fun n hn t ht => by
        rcases ht with rfl | rfl
        exacts [Or.inr (Or.inr hlast), Or.inl ⟨rfl, min_eq_left hn.le⟩]
    have hcap : strandAfter (M.turnWords (M.rightPairs i c c (M.runTurn i a a (M.lastStep i)) 1).1
        (M.rightPairs i c c (M.runTurn i a a (M.lastStep i)) 1).2 (M.pathPoint i 1)) a =
          some a := by
      rw [hpar.cap_eq]
      simp [strandAfter, runTurn, show 1 ≤ (M.path i).length by omega,
        show a < c + 2 by omega]
    have hrest : ∀ x, 2 ≤ x → x < (M.path i).length →
        M.turnWords (M.rightPairs i c c (M.runTurn i a a (M.lastStep i)) 1).1
          (M.rightPairs i c c (M.runTurn i a a (M.lastStep i)) 1).2 (M.pathPoint i x) = [] :=
      fun x h2 hx => by
        simp only [rightPairs]
        rw [M.turnWords_between _ _
          (M.isTurnOn_runTurn P.left_le P.left_le _).reach_le
          (M.isTurnOn_runTurn P.right_le P.right_le 1).reach_le i (by omega) hx]
        simp [runTurn, min_eq_left hj.le, show 1 ≠ x by omega, lastStep_eq,
          show (M.path i).length ≠ x by omega]
    exact ⟨fun D₀ h₀ => TurnRun.IsRun.eqUpToUnit_cupPart_firstDot hfree hA₁
        (hA 0) (fun x hx _ => hA 1 x hx) hcap hpar.straight hrest h S.isRun_right hstep h₀ h₁,
      fun D₀ h₀ => TurnRun.IsRun.eqUpToUnit_capPart_firstDot hfree hA₁
        (hA 0) (fun x hx _ => hA 1 x hx) hcap hpar.straight hrest h S.isRun_right hstep h₀ h₁⟩
  · have hA : ∀ n x (hx : x < (M.path i).length), a <
        M.turnMultiplicity m (M.rightPairs j c c (M.runTurn i a a (M.lastStep i)) n).1
          (M.rightPairs j c c (M.runTurn i a a (M.lastStep i)) n).2 (M.path i)[x] :=
      fun n x hx => by
        simp only [rightPairs, M.turnMultiplicity_path i _ _ hx, runTurn, true_and, lastStep_eq,
          min_self, if_pos hx]
        omega
    have hfree : ∀ n, n ≤ (M.path j).length → ∀ t,
        t = (M.rightPairs j c c (M.runTurn i a a (M.lastStep i)) n).1 ∨
          t = (M.rightPairs j c c (M.runTurn i a a (M.lastStep i)) n).2 →
        t.comp = i → t.reach = 0 ∨ t.reach = (M.path i).length := fun n _ t ht => by
      rcases ht with rfl | rfl
      exacts [fun _ => Or.inr hlast, fun h => absurd h.symm e]
    exact ⟨fun D₀ h₀ => .of_eq (S.isRun_right.comp_cupPart_firstDot hstep hfree hA h h₀ h₁),
      fun D₀ h₀ => .of_eq (S.isRun_right.comp_capPart_firstDot hstep hfree hA h h₀ h₁)⟩

/-- The dot of a turn alone is the one at the same parallel before the birth of the other. -/
theorem exists_dot_before {Q Q' : Turn r × Turn r} (hQ : M.IsTurnOn m Q.1 ∧ M.IsTurnOn m Q.2)
    (hQ' : M.IsTurnOn m Q'.1 ∧ M.IsTurnOn m Q'.2)
    (hν : M.turnMultiplicity m Q.1 Q.2 = M.turnMultiplicity m Q'.1 Q'.2)
    (hT : ∀ σ, M.turnTower Q.1 Q.2 m σ = M.turnTower Q'.1 Q'.2 m σ)
    {A : ℕ} (hA : A < M.turnMultiplicity m Q.1 Q.2 ((M.path j).getD 0 (0, 0)))
    {σ σ' : Fin r → ℤ} (h : IsDotStep j σ σ')
    {d : M.turnObj k hQ.1 hQ.2 σ ⟶ M.turnObj k hQ.1 hQ.2 σ'}
    (hd : M.IsFirstDot m j Q A d) :
    ∃ D₀ : M.turnObj k hQ'.1 hQ'.2 σ ⟶ M.turnObj k hQ'.1 hQ'.2 σ',
      M.IsFirstDot m j Q' A D₀ ∧
      d ≫ eqToHom (towerArrow_congr (hT σ') _ _) = eqToHom (towerArrow_congr (hT σ) _ _) ≫ D₀ ∧
      eqToHom (towerArrow_congr (hT σ).symm _ _) ≫ d =
        D₀ ≫ eqToHom (towerArrow_congr (hT σ').symm _ _) := by
  obtain ⟨D₀, hD₀⟩ := M.exists_isFirstDot (k := k) hQ' (hν ▸ hA) h
  have hD₀' : M.IsFirstDot m j Q A D₀ := by
    unfold IsFirstDot
    rw [hν]
    exact hD₀
  exact ⟨D₀, hD₀, IsPointDot.comp_eqToHom hd hD₀' (hT σ) (hT σ') _ _,
    (IsPointDot.comp_eqToHom hD₀' hd (hT σ).symm (hT σ').symm _ _).symm⟩

/-- **The dot of the right turn passes the birth of the left one.** -/
theorem dot_birth_left {p₁ p w₁ w : Fin r → ℤ}
    (h₁ : p₁ = p + (Pi.single j 1 + Pi.single j 1)) (h₂ : w = p + Pi.single i 1)
    (h₃ : w₁ = p₁ + Pi.single i 1) (h₄ : w₁ = w + (Pi.single j 1 + Pi.single j 1)) :
    EqUpToUnit k ((M.soloSplit k P.right_le).dot h₁ ≫ S.leftSplit.birth h₂)
      (S.leftSplit.birth h₃ ≫ S.rightSplit.dot h₄) := by
  obtain rfl : p = w - Pi.single i 1 := eq_sub_of_add_eq h₂.symm
  obtain rfl : p₁ = w₁ - Pi.single i 1 := eq_sub_of_add_eq h₃.symm
  obtain ⟨D₀, hD₀, e⟩ := exists_dot_before (M := M) (k := k) (j := j)
    (Q := M.soloPairs m j c c (M.lastStep j))
    (Q' := M.leftPairs i a a (M.runTurn j c c (M.lastStep j)) 0)
    (M.isTurnOn_soloPairs P.right_le P.right_le _)
    (M.isTurnOn_leftPairs P.left_le P.left_le (M.isTurnOn_runTurn P.right_le P.right_le _) 0)
    (by funext s; simp [leftPairs, turnMultiplicity, turnExtra, runTurn])
    (fun σ => (M.turnTower_swap (by simp [leftPairs, runTurn]) rfl σ).symm) (A := c)
    (Nat.lt_of_succ_lt ((isRunParallel_left P.right_le (M.isTurnOn_absentTurn j m)
      (fun _ => ⟨P.right_le, P.right_le⟩) (Or.inl rfl)).lt _ (Nat.succ_ne_zero _)))
    (isDotStep_of_eq h₁) (isFirstDot_soloSplit P.right_le h₁)
  obtain ⟨e, -⟩ := e
  have key := (S.passes_left (isDotStep_of_eq h₄) (S.isFirstDot_rightSplit h₄)).1 D₀ hD₀
  exact key.conj_birth e

/-- **The dot of the right turn passes the death of the left one.** -/
theorem dot_death_left {w₁ w p₁ p : Fin r → ℤ}
    (h₁ : w₁ = w + (Pi.single j 1 + Pi.single j 1)) (h₂ : p = w + Pi.single i 1)
    (h₃ : p₁ = w₁ + Pi.single i 1) (h₄ : p₁ = p + (Pi.single j 1 + Pi.single j 1)) :
    EqUpToUnit k (S.rightSplit.dot h₁ ≫ S.leftSplit.death h₂)
      (S.leftSplit.death h₃ ≫ (M.soloSplit k P.right_le).dot h₄) := by
  subst h₂ h₃
  obtain ⟨D₀, hD₀, e⟩ := exists_dot_before (M := M) (k := k) (j := j)
    (Q := M.soloPairs m j c c (M.lastStep j))
    (Q' := M.leftPairs i a a (M.runTurn j c c (M.lastStep j)) 0)
    (M.isTurnOn_soloPairs P.right_le P.right_le _)
    (M.isTurnOn_leftPairs P.left_le P.left_le (M.isTurnOn_runTurn P.right_le P.right_le _) 0)
    (by funext s; simp [leftPairs, turnMultiplicity, turnExtra, runTurn])
    (fun σ => (M.turnTower_swap (by simp [leftPairs, runTurn]) rfl σ).symm) (A := c)
    (Nat.lt_of_succ_lt ((isRunParallel_left P.right_le (M.isTurnOn_absentTurn j m)
      (fun _ => ⟨P.right_le, P.right_le⟩) (Or.inl rfl)).lt _ (Nat.succ_ne_zero _)))
    (isDotStep_of_eq h₄) (isFirstDot_soloSplit P.right_le h₄)
  have key := (S.passes_left (isDotStep_of_eq h₁) (S.isFirstDot_rightSplit h₁)).2 D₀ hD₀
  obtain ⟨-, e'⟩ := e
  exact key.conj_death e'

/-- **The dot of the left turn passes the birth of the right one.** -/
theorem dot_birth_right {p₁ p w₁ w : Fin r → ℤ}
    (h₁ : p₁ = p + (Pi.single i 1 + Pi.single i 1)) (h₂ : w = p + Pi.single j 1)
    (h₃ : w₁ = p₁ + Pi.single j 1) (h₄ : w₁ = w + (Pi.single i 1 + Pi.single i 1)) :
    EqUpToUnit k ((M.soloSplit k P.left_le).dot h₁ ≫ S.rightSplit.birth h₂)
      (S.rightSplit.birth h₃ ≫ S.leftSplit.dot h₄) := by
  obtain rfl : p = w - Pi.single j 1 := eq_sub_of_add_eq h₂.symm
  obtain rfl : p₁ = w₁ - Pi.single j 1 := eq_sub_of_add_eq h₃.symm
  obtain ⟨D₀, hD₀, e, -⟩ := exists_dot_before (M := M) (k := k) (j := i)
    (Q := M.soloPairs m i a a (M.lastStep i))
    (Q' := M.rightPairs j c c (M.runTurn i a a (M.lastStep i)) 0)
    (M.isTurnOn_soloPairs P.left_le P.left_le _)
    (M.isTurnOn_rightPairs P.right_le P.right_le (M.isTurnOn_runTurn P.left_le P.left_le _) 0)
    (by funext s; simp [leftPairs, rightPairs, turnMultiplicity, turnExtra, runTurn])
    (fun σ => (M.turnTower_swap (α := absentTurn i m) (γ := absentTurn i m) rfl rfl σ).symm.trans
      (M.turnTower_swap (α := absentTurn i m) (γ := M.runTurn j c c 0) rfl (by simp [runTurn]) σ))
    (A := a) (Nat.lt_of_succ_lt ((isRunParallel_left P.left_le (M.isTurnOn_absentTurn i m)
      (fun _ => ⟨P.left_le, P.left_le⟩) (Or.inl rfl)).lt _ (Nat.succ_ne_zero _)))
    (isDotStep_of_eq h₁) (isFirstDot_soloSplit P.left_le h₁)
  have key := (S.passes_right (isDotStep_of_eq h₄) (S.isFirstDot_leftSplit h₄)).1 D₀ hD₀
  exact key.conj_birth e

/-- **The dot of the left turn passes the death of the right one.** -/
theorem dot_death_right {w₁ w p₁ p : Fin r → ℤ}
    (h₁ : w₁ = w + (Pi.single i 1 + Pi.single i 1)) (h₂ : p = w + Pi.single j 1)
    (h₃ : p₁ = w₁ + Pi.single j 1) (h₄ : p₁ = p + (Pi.single i 1 + Pi.single i 1)) :
    EqUpToUnit k (S.leftSplit.dot h₁ ≫ S.rightSplit.death h₂)
      (S.rightSplit.death h₃ ≫ (M.soloSplit k P.left_le).dot h₄) := by
  subst h₂ h₃
  obtain ⟨D₀, hD₀, -, e'⟩ := exists_dot_before (M := M) (k := k) (j := i)
    (Q := M.soloPairs m i a a (M.lastStep i))
    (Q' := M.rightPairs j c c (M.runTurn i a a (M.lastStep i)) 0)
    (M.isTurnOn_soloPairs P.left_le P.left_le _)
    (M.isTurnOn_rightPairs P.right_le P.right_le (M.isTurnOn_runTurn P.left_le P.left_le _) 0)
    (by funext s; simp [leftPairs, rightPairs, turnMultiplicity, turnExtra, runTurn])
    (fun σ => (M.turnTower_swap (α := absentTurn i m) (γ := absentTurn i m) rfl rfl σ).symm.trans
      (M.turnTower_swap (α := absentTurn i m) (γ := M.runTurn j c c 0) rfl (by simp [runTurn]) σ))
    (A := a) (Nat.lt_of_succ_lt ((isRunParallel_left P.left_le (M.isTurnOn_absentTurn i m)
      (fun _ => ⟨P.left_le, P.left_le⟩) (Or.inl rfl)).lt _ (Nat.succ_ne_zero _)))
    (isDotStep_of_eq h₄) (isFirstDot_soloSplit P.left_le h₄)
  have key := (S.passes_right (isDotStep_of_eq h₁) (S.isFirstDot_leftSplit h₁)).2 D₀ hD₀
  exact key.conj_death e'

/-- **The dot of the right turn passes the saddle up of the left one.** -/
theorem dot_up_left {w₁ w l₁ l : Fin r → ℤ}
    (h₁ : w₁ = w + (Pi.single j 1 + Pi.single j 1)) (h₂ : w = l + Pi.single i 1)
    (h₃ : w₁ = l₁ + Pi.single i 1) (h₄ : l₁ = l + (Pi.single j 1 + Pi.single j 1)) :
    S.rightSplit.dot h₁ ≫ S.leftSteps.up h₂ =
      S.leftSteps.up h₃ ≫ (M.soloSplit k (m := m₁) P.right_le').dot h₄ := by
  refine (S.isTopMove_left h₃).1.comm_dot (S.isTopMove_left h₂).1 (S.isFirstDot_rightSplit h₁) ?_
  rw [junctionPlace_cables (m' := m₁) (turnMultiplicity_left P)]
  exact isFirstDot_soloSplit P.right_le' h₄

/-- **The dot of the right turn passes the saddle down of the left one.** -/
theorem dot_down_left {w₁ w l₁ l : Fin r → ℤ}
    (h₁ : w₁ = w + (Pi.single j 1 + Pi.single j 1)) (h₂ : w = l + Pi.single i 1)
    (h₃ : w₁ = l₁ + Pi.single i 1) (h₄ : l₁ = l + (Pi.single j 1 + Pi.single j 1)) :
    (M.soloSplit k (m := m₁) P.right_le').dot h₁ ≫ S.leftSteps.down h₂ =
      S.leftSteps.down h₃ ≫ S.rightSplit.dot h₄ := by
  refine (S.isTopMove_left h₃).2.comm_dot (S.isTopMove_left h₂).2
    (isFirstDot_soloSplit P.right_le' h₁) ?_
  dsimp only [soloPairs, leftPairs]
  rw [← junctionPlace_cables (m := m) (turnMultiplicity_left P)]
  exact S.isFirstDot_rightSplit h₄

/-- The multiplicities at the two sides of the saddle of the right turn. -/
theorem turnMultiplicity_right (P : GenFamily.TurnPair i j a c c' m m₁ m₂ m₃) :
    M.turnMultiplicity m (M.runTurn i a a (M.lastStep i)) (M.runTurn j c c (M.lastStep j)) =
      M.turnMultiplicity m₂ (M.runTurn i a a (M.lastStep i)) (absentTurn i m₂) := by
  obtain rfl := P.right.eq_addTwo
  refine Eq.trans ?_ (turnMultiplicity_beside (α := M.runTurn j c c (M.lastStep j))
    (β := M.runTurn i a a (M.lastStep i)) (reach_last j c) rfl rfl rfl)
  funext s
  simp only [turnMultiplicity]
  omega

/-- **The dot of the left turn passes the saddle up of the right one.** -/
theorem dot_up_right {w₁ w l₁ l : Fin r → ℤ}
    (h₁ : w₁ = w + (Pi.single i 1 + Pi.single i 1)) (h₂ : w = l + Pi.single j 1)
    (h₃ : w₁ = l₁ + Pi.single j 1) (h₄ : l₁ = l + (Pi.single i 1 + Pi.single i 1)) :
    S.leftSplit.dot h₁ ≫ S.rightSteps.up h₂ =
      S.rightSteps.up h₃ ≫ (M.soloSplit k (m := m₂) P.left_le').dot h₄ := by
  refine (S.isTopMove_right h₃).1.comm_dot (S.isTopMove_right h₂).1 (S.isFirstDot_leftSplit h₁) ?_
  rw [junctionPlace_cables (m' := m₂) (turnMultiplicity_right P)]
  exact isFirstDot_soloSplit P.left_le' h₄

/-- **The dot of the left turn passes the saddle down of the right one.** -/
theorem dot_down_right {w₁ w l₁ l : Fin r → ℤ}
    (h₁ : w₁ = w + (Pi.single i 1 + Pi.single i 1)) (h₂ : w = l + Pi.single j 1)
    (h₃ : w₁ = l₁ + Pi.single j 1) (h₄ : l₁ = l + (Pi.single i 1 + Pi.single i 1)) :
    (M.soloSplit k (m := m₂) P.left_le').dot h₁ ≫ S.rightSteps.down h₂ =
      S.rightSteps.down h₃ ≫ S.leftSplit.dot h₄ := by
  refine (S.isTopMove_right h₃).2.comm_dot (S.isTopMove_right h₂).2
    (isFirstDot_soloSplit P.left_le' h₁) ?_
  dsimp only [soloPairs, leftPairs]
  rw [← junctionPlace_cables (m := m) (turnMultiplicity_right P)]
  exact S.isFirstDot_leftSplit h₄

end PairMoves

end TangleMarking

end FoamCat

end
