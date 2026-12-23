/-
The birth of one of two turns passes the saddles of the other.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.PairBirthSteps
import Canon.Lemmas.FoamCategories.Kirby.Windows.TopStep

/-!
# Births beside saddles

A turn born and carried round passes the saddle at the mark of a turn that has gone all the way
round: each of its steps does.

## Main results

* `FoamCat.TangleMarking.TurnRun.topMove_passes`: each step passes moves at a mark.
* `FoamCat.TangleMarking.PairMoves.birth_up_left`,
  `FoamCat.TangleMarking.PairMoves.birth_down_left`: the right birth, the left saddles.
* `FoamCat.TangleMarking.PairMoves.birth_up_right`,
  `FoamCat.TangleMarking.PairMoves.birth_down_right`: the left birth, the right saddles.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T} {k : Type}
  [Field k] {m m' : Fin r → ℕ} {i j x : Fin r}

/-- **Each step of a run passes the moves at a mark** between its pairs and those of another
run. -/
theorem TurnRun.topMove_passes {pr pr' : ℕ → Turn r × Turn r}
    {hp : ∀ n, M.IsTurnOn m (pr n).1 ∧ M.IsTurnOn m (pr n).2}
    {hp' : ∀ n, M.IsTurnOn m' (pr' n).1 ∧ M.IsTurnOn m' (pr' n).2}
    {F : M.TurnRun k m i pr hp} {G : M.TurnRun k m' i pr' hp'} (hF : F.IsRun) (hG : G.IsRun)
    (hstep : ∀ n (hn : n < (M.path i).length), M.IsTurnStepData m i n hn (pr n) (pr (n + 1)))
    (hstep' : ∀ n (hn : n < (M.path i).length), M.IsTurnStepData m' i n hn (pr' n) (pr' (n + 1)))
    (hfree : ∀ n, n < (M.path i).length → ∀ t, t = (pr n).1 ∨ t = (pr n).2 →
      t.comp = i ∧ t.reach = n ∨ t.reach = 0 ∨ t.reach = (M.path t.comp).length)
    (hfree' : ∀ n, n < (M.path i).length → ∀ t, t = (pr' n).1 ∨ t = (pr' n).2 →
      t.comp = i ∧ t.reach = n ∨ t.reach = 0 ∨ t.reach = (M.path t.comp).length)
    (hpar : ∀ c, Odd (cableBase m c) ↔ Odd (cableBase m' c))
    (hν : ∀ n, M.turnMultiplicity m (pr n).1 (pr n).2 =
      M.turnMultiplicity m' (pr' n).1 (pr' n).2)
    (hoff : ∀ n Q, Q ≠ M.point x →
      M.turnWords (pr n).1 (pr n).2 Q = M.turnWords (pr' n).1 (pr' n).2 Q)
    {w l : Fin r → ℤ} (hl : l = w - Pi.single x 1) :
    (∀ s₀ s₁, IsTopMove (2 * (M.point x).1) s₀ → IsTopMove (2 * (M.point x).1) s₁ →
      EqUpToUnit k (F.birth w ≫ s₁) (s₀ ≫ G.birth l)) ∧
    ∀ n, n + 1 < (M.path i).length → ∀ s s',
      IsTopMove (2 * (M.point x).1) s → IsTopMove (2 * (M.point x).1) s' →
      EqUpToUnit k (F.slide n w ≫ s') (s ≫ G.slide n l) := by
  subst hl
  have hL : 0 < (M.path i).length := Nat.zero_lt_of_lt (M.one_lt_length_path i)
  exact ⟨fun s₀ s₁ h₀ h₁ =>
      (M.topMove_step (hp 0) (hp 1) (hp' 0) (hp' 1) hL (hstep 0 hL) (hstep' 0 hL)
        (hfree 0 hL) (hfree' 0 hL) (hν 0) (hν 1) hpar (hoff 0) (hoff 1) (x := x)
        (τ := w - Pi.single i 1) (τ' := w) (by simp) (sub_right_comm _ _ _) rfl
        (hF.birth_move w) (hG.birth_move _) h₀ h₁).1,
    fun n hn s s' h h' =>
      (M.topMove_step (hp (n + 1)) (hp (n + 2)) (hp' (n + 1)) (hp' (n + 2)) (n := n + 1)
        hn (hstep _ hn) (hstep' _ hn) (hfree _ hn)
        (hfree' _ hn) (hν _) (hν _) hpar (hoff _) (hoff _) (x := x)
        (by simp) rfl rfl (hF.slide_move n w hn) (hG.slide_move n _ hn) h h').1⟩

variable {a c : ℕ} {α β : Turn r}

/-- A turn all the way round on the left is two parallels, off its mark. -/
theorem leftFull_spec (hβ : M.IsTurnOn m β) (hi : α.comp = i)
    (hp : α.reach = (M.path α.comp).length) {β' γ : Turn r}
    (hβ' : β' = β.shifted (if i = β.comp then 2 else 0)) (hγ : γ.reach = 0) :
    M.turnMultiplicity m α β = M.turnMultiplicity (addTwo m i) β' γ ∧
      ∀ Q, Q ≠ M.point i → M.turnWords α β Q = M.turnWords β' γ Q := by
  subst hi hβ'
  obtain ⟨-, hoff, -⟩ := M.turnTower_full_left (m := m) hβ.reach_le hp 0
  refine ⟨?_, fun Q hQ => (hoff Q hQ).trans ?_⟩
  · funext s
    simp [turnMultiplicity, turnExtra, hp, hγ, addTwo,
      ← M.segmentBase_full (m := m) α.comp s]
  · exact congrFun (M.turnWords_swap γ _ (α := { α with reach := 0 }) rfl hγ) Q

/-- A turn all the way round on the right is two parallels, off its mark. -/
theorem rightFull_spec (hα : M.IsTurnOn m α) (hj : β.comp = j)
    (hq : β.reach = (M.path β.comp).length) {γ : Turn r} (hγ : γ.reach = 0) :
    M.turnMultiplicity m α β = M.turnMultiplicity (addTwo m j) α γ ∧
      ∀ Q, Q ≠ M.point j → M.turnWords α β Q = M.turnWords α γ Q := by
  subst hj
  obtain ⟨-, hoff, -⟩ := M.turnTower_full_right (m := m) hα.reach_le hq 0
  refine ⟨?_, fun Q hQ => (hoff Q hQ).trans ?_⟩
  · funext s
    have h := M.segmentBase_full (m := m) β.comp s
    simp [turnMultiplicity, turnExtra, hq, hγ, addTwo]
    omega
  · simp [turnWords, turnCap, turnCup, hγ]

/-- Two sequences of pairs of turns along the path of `i` that step alike and differ at the mark
of `x` alone. -/
def IsLadderBeside (M : TangleMarking T) (m' : Fin r → ℕ) (m : Fin r → ℕ) (i x : Fin r)
    (pr pr' : ℕ → Turn r × Turn r) : Prop :=
  (∀ n (hn : n < (M.path i).length), M.IsTurnStepData m i n hn (pr n) (pr (n + 1))) ∧
    (∀ n (hn : n < (M.path i).length), M.IsTurnStepData m' i n hn (pr' n) (pr' (n + 1))) ∧
    (∀ n, n < (M.path i).length → ∀ t, t = (pr n).1 ∨ t = (pr n).2 →
      t.comp = i ∧ t.reach = n ∨ t.reach = 0 ∨ t.reach = (M.path t.comp).length) ∧
    (∀ n, n < (M.path i).length → ∀ t, t = (pr' n).1 ∨ t = (pr' n).2 →
      t.comp = i ∧ t.reach = n ∨ t.reach = 0 ∨ t.reach = (M.path t.comp).length) ∧
    (∀ c, Odd (cableBase m c) ↔ Odd (cableBase m' c)) ∧
    (∀ n, M.turnMultiplicity m (pr n).1 (pr n).2 =
      M.turnMultiplicity m' (pr' n).1 (pr' n).2) ∧
    ∀ n Q, Q ≠ M.point x →
      M.turnWords (pr n).1 (pr n).2 Q = M.turnWords (pr' n).1 (pr' n).2 Q

namespace PairMoves

variable {c' : ℕ} {m₁ m₂ m₃ : Fin r → ℕ}

/-- The pairs of the right turn beside the left one and alone are a ladder. -/
theorem ladder_left (P : GenFamily.TurnPair i j a c c' m m₁ m₂ m₃) :
    IsLadderBeside M m₁ m j i (M.rightPairs j c c (M.runTurn i a a (M.lastStep i)))
      (M.soloPairs m₁ j c' c') := by
  obtain rfl := P.left.eq_addTwo
  have hα := M.isTurnOn_runTurn P.left_le P.left_le (M.lastStep i)
  have hp : (M.runTurn i a a (M.lastStep i)).reach = (M.path i).length := by
    simp [runTurn, M.lastStep_eq i]
  have spec := fun n => leftFull_spec (β' := (M.soloPairs (addTwo m i) j c' c' n).1)
    (γ := (M.soloPairs (addTwo m i) j c' c' n).2)
    (M.isTurnOn_runTurn P.right_le P.right_le n (i := j)) rfl hp
    (by simp [leftPairs, runTurn, P.moved]; split_ifs <;> simp [*]) rfl
  refine ⟨fun n hn => M.isTurnStepData_right P.right_le P.right_le hα (fun e => P.order e) hn
      fun _ => rfl,
    fun n hn => M.isTurnStepData_left P.right_le' P.right_le'
      (M.isTurnOn_absentTurn j (addTwo m i)) (fun _ => ⟨P.right_le', P.right_le'⟩) hn fun _ => rfl,
    fun n hn t ht => ?_, fun n hn t ht => ?_, odd_cableBase_update i,
    fun n => (spec n).1, fun n => (spec n).2⟩
  · rcases ht with rfl | rfl
    · exact Or.inr (Or.inr hp)
    · exact Or.inl ⟨rfl, min_eq_left hn.le⟩
  · rcases ht with rfl | rfl
    · exact Or.inl ⟨rfl, min_eq_left hn.le⟩
    · exact Or.inr (Or.inl rfl)

/-- The pairs of the left turn beside the right one and alone are a ladder. -/
theorem ladder_right (P : GenFamily.TurnPair i j a c c' m m₁ m₂ m₃) :
    IsLadderBeside M m₂ m i j (M.leftPairs i a a (M.runTurn j c c (M.lastStep j)))
      (M.soloPairs m₂ i a a) := by
  obtain rfl := P.right.eq_addTwo
  have hβ := M.isTurnOn_runTurn P.right_le P.right_le (M.lastStep j)
  have hq : (M.runTurn j c c (M.lastStep j)).reach = (M.path j).length := by
    simp [runTurn, M.lastStep_eq j]
  have spec := fun n => rightFull_spec (γ := absentTurn i (addTwo m j))
    (M.isTurnOn_runTurn P.left_le P.left_le n (i := i))
    (β := M.runTurn j c c (M.lastStep j)) rfl hq rfl
  refine ⟨fun n hn => M.isTurnStepData_left P.left_le P.left_le hβ
      (fun e => ⟨P.order e, P.order e⟩) hn fun _ => rfl,
    fun n hn => M.isTurnStepData_left P.left_le' P.left_le'
      (M.isTurnOn_absentTurn i (addTwo m j)) (fun _ => ⟨P.left_le', P.left_le'⟩) hn fun _ => rfl,
    fun n hn t ht => ?_, fun n hn t ht => ?_, odd_cableBase_update j,
    fun n => (spec n).1, fun n => (spec n).2⟩
  · rcases ht with rfl | rfl
    · exact Or.inl ⟨rfl, min_eq_left hn.le⟩
    · exact Or.inr (Or.inr hq)
  · rcases ht with rfl | rfl
    · exact Or.inl ⟨rfl, min_eq_left hn.le⟩
    · exact Or.inr (Or.inl rfl)

variable {P : GenFamily.TurnPair i j a c c' m m₁ m₂ m₃} (S : M.PairMoves k P)

/-- **The birth of the right turn passes the saddle up of the left one.** -/
theorem birth_up_left {p w y l : Fin r → ℤ} (h₁ : w = p + Pi.single j 1)
    (h₂ : w = l + Pi.single i 1) (h₃ : p = y + Pi.single i 1) (h₄ : l = y + Pi.single j 1) :
    EqUpToUnit k (S.rightSplit.birth h₁ ≫ S.leftSteps.up h₂)
      ((M.soloStepsTo k P.left_le P.left).up h₃ ≫ (M.soloSplit k P.right_le').birth h₄) :=
  have ⟨st, st', fr, fr', hpar, hν, hoff⟩ := ladder_left P
  have h := TurnRun.topMove_passes S.isRun_right (M.soloChoice k m₁ j c' P.right_le').isRun
    st st' fr fr' hpar hν hoff (x := i) (eq_sub_of_add_eq h₂.symm)
  S.birth_up_left_of_steps h₁ h₂ h₃ h₄ h.1 h.2

/-- **The birth of the right turn passes the saddle down of the left one.** -/
theorem birth_down_left {p w y l : Fin r → ℤ} (h₁ : w = p + Pi.single j 1)
    (h₂ : w = l + Pi.single i 1) (h₃ : p = y + Pi.single i 1) (h₄ : l = y + Pi.single j 1) :
    EqUpToUnit k ((M.soloSplit k P.right_le').birth h₁ ≫ S.leftSteps.down h₂)
      ((M.soloStepsTo k P.left_le P.left).down h₃ ≫ S.rightSplit.birth h₄) :=
  have ⟨st, st', fr, fr', hpar, hν, hoff⟩ := ladder_left P
  have h := TurnRun.topMove_passes (M.soloChoice k m₁ j c' P.right_le').isRun S.isRun_right
    st' st fr' fr (fun c => (hpar c).symm) (fun n => (hν n).symm)
    (fun n Q hQ => (hoff n Q hQ).symm) (x := i) (eq_sub_of_add_eq h₂.symm)
  S.birth_down_left_of_steps h₁ h₂ h₃ h₄ h.1 h.2

/-- **The birth of the left turn passes the saddle up of the right one.** -/
theorem birth_up_right {p w y l : Fin r → ℤ} (h₁ : w = p + Pi.single i 1)
    (h₂ : w = l + Pi.single j 1) (h₃ : p = y + Pi.single j 1) (h₄ : l = y + Pi.single i 1) :
    EqUpToUnit k (S.leftSplit.birth h₁ ≫ S.rightSteps.up h₂)
      ((M.soloStepsTo k P.right_le P.right).up h₃ ≫ (M.soloSplit k P.left_le').birth h₄) :=
  have ⟨st, st', fr, fr', hpar, hν, hoff⟩ := ladder_right P
  have h := TurnRun.topMove_passes S.isRun_left (M.soloChoice k m₂ i a P.left_le').isRun
    st st' fr fr' hpar hν hoff (x := j) (eq_sub_of_add_eq h₂.symm)
  S.birth_up_right_of_steps h₁ h₂ h₃ h₄ h.1 h.2

/-- **The birth of the left turn passes the saddle down of the right one.** -/
theorem birth_down_right {p w y l : Fin r → ℤ} (h₁ : w = p + Pi.single i 1)
    (h₂ : w = l + Pi.single j 1) (h₃ : p = y + Pi.single j 1) (h₄ : l = y + Pi.single i 1) :
    EqUpToUnit k ((M.soloSplit k P.left_le').birth h₁ ≫ S.rightSteps.down h₂)
      ((M.soloStepsTo k P.right_le P.right).down h₃ ≫ S.leftSplit.birth h₄) :=
  have ⟨st, st', fr, fr', hpar, hν, hoff⟩ := ladder_right P
  have h := TurnRun.topMove_passes (M.soloChoice k m₂ i a P.left_le').isRun S.isRun_left
    st' st fr' fr (fun c => (hpar c).symm) (fun n => (hν n).symm)
    (fun n Q hQ => (hoff n Q hQ).symm) (x := j) (eq_sub_of_add_eq h₂.symm)
  S.birth_down_right_of_steps h₁ h₂ h₃ h₄ h.1 h.2

end PairMoves

end TangleMarking

end FoamCat

end
