/-
Moves at a mark carried along a run.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.PairMarks
import Canon.Lemmas.FoamCategories.Kirby.Windows.PairSplits
import Canon.Lemmas.FoamCategories.Kirby.Windows.RunDot

/-!
# A saddle beside a run

A turn runs beside another one that becomes two parallels at its mark.  If at every step the
saddle passes the birth or the slide up to a unit, it passes the whole birth of the turn up to a
unit, as a move at a place is unique.

## Main results

* `FoamCat.TangleMarking.TurnRun.eqUpToUnit_cupPart_steps`: maps that pass every step.
* `FoamCat.TangleMarking.eqUpToUnit_runBirth_moves`: moves that pass the birth of a turn.
* `FoamCat.TangleMarking.PairMoves.birth_up_left_of_steps` and three more: the births of two
  turns pass their saddles if every step does.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T} {k : Type}
  [Field k] {m m' : Fin r → ℕ} {j : Fin r} {pr pr' : ℕ → Turn r × Turn r}
  {hp : ∀ n, M.IsTurnOn m (pr n).1 ∧ M.IsTurnOn m (pr n).2}
  {hp' : ∀ n, M.IsTurnOn m' (pr' n).1 ∧ M.IsTurnOn m' (pr' n).2}

/-- **Maps that pass every step of two runs pass their halves of cups**, up to units. -/
theorem TurnRun.eqUpToUnit_cupPart_steps {F : M.TurnRun k m j pr hp}
    {G : M.TurnRun k m' j pr' hp'} {τ τ' : Fin r → ℤ}
    (s₀ : M.turnObj k (hp 0).1 (hp 0).2 (τ - Pi.single j 1) ⟶
      M.turnObj k (hp' 0).1 (hp' 0).2 (τ' - Pi.single j 1))
    (s : ∀ n, M.turnObj k (hp (n + 1)).1 (hp (n + 1)).2 τ ⟶
      M.turnObj k (hp' (n + 1)).1 (hp' (n + 1)).2 τ')
    (h₀ : EqUpToUnit k (F.birth τ ≫ s 0) (s₀ ≫ G.birth τ'))
    (hs : ∀ n, n + 1 < (M.path j).length →
      EqUpToUnit k (F.slide n τ ≫ s (n + 1)) (s n ≫ G.slide n τ')) :
    EqUpToUnit k (F.cupPart τ ≫ s ((M.path j).length - 1)) (s₀ ≫ G.cupPart τ') := by
  have h₁ : EqUpToUnit k (F.carry τ ≫ s ((M.path j).length - 1)) (s 0 ≫ G.carry τ') :=
    (eqUpToUnit_seqComp_comm (X := fun n => M.turnObj k (hp (n + 1)).1 (hp (n + 1)).2 τ)
      (Y := fun n => M.turnObj k (hp' (n + 1)).1 (hp' (n + 1)).2 τ') s _
      fun n hn => (hs n (by omega)).symm).symm
  have h₂ := h₁.comp_left (F.birth τ)
  have h₃ := h₀.comp_right (G.carry τ')
  rw [Category.assoc, Category.assoc] at h₃
  rw [TurnRun.cupPart, TurnRun.cupPart, Category.assoc]
  exact h₂.trans h₃

variable {TX TY : (Fin r → ℤ) → List TowerStage}
  {hTX : ∀ τ, towerAfter u.length (TX τ) = v.length}
  {hTY : ∀ τ, towerAfter u.length (TY τ) = v.length}

/-- **A move passes the birth of a turn** if moves at that place exist at every step and pass
every birth and slide. -/
theorem eqUpToUnit_runBirth_moves (eX : ∀ τ, TX τ = M.turnTower (pr 0).1 (pr 0).2 m τ)
    (eY : ∀ τ, TY τ = M.turnTower (pr' 0).1 (pr' 0).2 m' τ) (F : M.TurnRun k m j pr hp)
    (G : M.TurnRun k m' j pr' hp') (pos : ℕ) {p w y l : Fin r → ℤ}
    (hw : w = p + Pi.single j 1) (hl : l = y + Pi.single j 1)
    (hex : ∀ n, n + 1 ≤ (M.path j).length →
      ∃ s : M.turnObj k (hp (n + 1)).1 (hp (n + 1)).2 w ⟶
          M.turnObj k (hp' (n + 1)).1 (hp' (n + 1)).2 l, IsTopMove pos s)
    (hbirth : ∀ (s₀ : M.turnObj k (hp 0).1 (hp 0).2 (w - Pi.single j 1) ⟶
        M.turnObj k (hp' 0).1 (hp' 0).2 (l - Pi.single j 1))
      (s₁ : M.turnObj k (hp 1).1 (hp 1).2 w ⟶ M.turnObj k (hp' 1).1 (hp' 1).2 l),
      IsTopMove pos s₀ → IsTopMove pos s₁ → EqUpToUnit k (F.birth w ≫ s₁) (s₀ ≫ G.birth l))
    (hslide : ∀ n, n + 1 < (M.path j).length →
      ∀ (s : M.turnObj k (hp (n + 1)).1 (hp (n + 1)).2 w ⟶
          M.turnObj k (hp' (n + 1)).1 (hp' (n + 1)).2 l)
        (s' : M.turnObj k (hp (n + 2)).1 (hp (n + 2)).2 w ⟶
          M.turnObj k (hp' (n + 2)).1 (hp' (n + 2)).2 l),
      IsTopMove pos s → IsTopMove pos s' →
        EqUpToUnit k (F.slide n w ≫ s') (s ≫ G.slide n l))
    {Φ : M.turnObj k (hp (M.lastStep j)).1 (hp (M.lastStep j)).2 w ⟶
      M.turnObj k (hp' (M.lastStep j)).1 (hp' (M.lastStep j)).2 l}
    {φ : towerArrow k u.length (TX p) (hTX p) ⟶ towerArrow k u.length (TY y) (hTY y)}
    (hΦ : IsTopMove pos Φ) (hφ : IsTopMove pos φ) :
    EqUpToUnit k
      (runBirth F (X := fun τ => towerArrow k u.length (TX τ) (hTX τ))
        (fun τ => towerArrow_congr (eX τ) _ _) hw ≫ Φ)
      (φ ≫ runBirth G (X := fun τ => towerArrow k u.length (TY τ) (hTY τ))
        (fun τ => towerArrow_congr (eY τ) _ _) hl) := by
  classical
  obtain rfl : TX = fun τ => M.turnTower (pr 0).1 (pr 0).2 m τ := funext eX
  obtain rfl : TY = fun τ => M.turnTower (pr' 0).1 (pr' 0).2 m' τ := funext eY
  obtain rfl : p = w - Pi.single j 1 := by rw [hw, add_sub_cancel_right]
  obtain rfl : y = l - Pi.single j 1 := by rw [hl, add_sub_cancel_right]
  choose s hs using hex
  let s' : ∀ n, M.turnObj k (hp (n + 1)).1 (hp (n + 1)).2 w ⟶
      M.turnObj k (hp' (n + 1)).1 (hp' (n + 1)).2 l :=
    fun n => if h : n + 1 ≤ (M.path j).length then s n h else 0
  have hs' : ∀ n, n + 1 ≤ (M.path j).length → IsTopMove pos (s' n) := fun n hn => by
    simp only [s', dif_pos hn]
    exact hs n hn
  have hL := M.one_lt_length_path j
  have key := TurnRun.eqUpToUnit_cupPart_steps (F := F) (G := G) φ s'
    (hbirth φ (s' 0) hφ (hs' 0 (by omega)))
    fun n hn => hslide n hn _ _ (hs' n (by omega)) (hs' (n + 1) (by omega))
  rw [(hs' ((M.path j).length - 1) (by omega)).eq hΦ] at key
  simp only [runBirth, eqToHom_refl, Category.id_comp]
  exact key

variable {i : Fin r} {a c c' : ℕ} {m₁ m₂ m₃ : Fin r → ℕ}

/-- Beside a turn all the way round, a turn at any step of its way has a saddle at the mark of
the former to the same step alone, both ways. -/
theorem exists_isTopMove_step_left (P : GenFamily.TurnPair i j a c c' m m₁ m₂ m₃) (n : ℕ)
    {τ τ' : Fin r → ℤ} (hτ : τ' = τ - Pi.single i 1) :
    (∃ f : M.turnObj k (M.isTurnOn_runTurn P.left_le P.left_le (M.lastStep i))
          (M.isTurnOn_runTurn P.right_le P.right_le n) τ ⟶
        M.turnObj k (M.isTurnOn_soloPairs (m := m₁) (i := j) P.right_le' P.right_le' n).1
          (M.isTurnOn_soloPairs (m := m₁) (i := j) P.right_le' P.right_le' n).2 τ',
      IsTopMove (2 * (M.point i).1) f) ∧
    ∃ f : M.turnObj k (M.isTurnOn_soloPairs (m := m₁) (i := j) P.right_le' P.right_le' n).1
          (M.isTurnOn_soloPairs (m := m₁) (i := j) P.right_le' P.right_le' n).2 τ ⟶
        M.turnObj k (M.isTurnOn_runTurn P.left_le P.left_le (M.lastStep i))
          (M.isTurnOn_runTurn P.right_le P.right_le n) τ',
      IsTopMove (2 * (M.point i).1) f := by
  obtain rfl := P.left.eq_addTwo
  have hαL : (M.runTurn i a a (M.lastStep i)).reach = (M.path i).length := by
    simp [runTurn, M.lastStep_eq i]
  have e : ∀ σ, M.turnTower { M.runTurn i a a (M.lastStep i) with reach := 0 }
      ((M.runTurn j c c n).shifted (if i = j then 2 else 0)) (addTwo m i) σ =
      M.turnTower (M.runTurn j c' c' n) (absentTurn j (addTwo m i)) (addTwo m i) σ :=
    fun σ => by
      rw [M.turnTower_swap (γ := absentTurn j (addTwo m i)) rfl rfl σ]
      congr 1
      rw [P.moved]
      split_ifs <;> rfl
  obtain ⟨⟨f, hf⟩, g, hg⟩ := M.exists_isTopMove_left (k := k) (i := i)
    (M.isTurnOn_runTurn P.left_le P.left_le (M.lastStep i))
    (M.isTurnOn_runTurn P.right_le P.right_le n) rfl hαL rfl rfl P.order τ τ' hτ
  exact ⟨hf.exists_of_target (e τ') _, hg.exists_of_source (e τ) _⟩

/-- Beside a turn all the way round, a turn at any step of its way has a saddle at the mark of
the former to the same step alone, both ways, also if the former is on the right. -/
theorem exists_isTopMove_step_right (P : GenFamily.TurnPair i j a c c' m m₁ m₂ m₃) (n : ℕ)
    {τ τ' : Fin r → ℤ} (hτ : τ' = τ - Pi.single j 1) :
    (∃ f : M.turnObj k (M.isTurnOn_runTurn P.left_le P.left_le n)
          (M.isTurnOn_runTurn P.right_le P.right_le (M.lastStep j)) τ ⟶
        M.turnObj k (M.isTurnOn_soloPairs (m := m₂) (i := i) P.left_le' P.left_le' n).1
          (M.isTurnOn_soloPairs (m := m₂) (i := i) P.left_le' P.left_le' n).2 τ',
      IsTopMove (2 * (M.point j).1) f) ∧
    ∃ f : M.turnObj k (M.isTurnOn_soloPairs (m := m₂) (i := i) P.left_le' P.left_le' n).1
          (M.isTurnOn_soloPairs (m := m₂) (i := i) P.left_le' P.left_le' n).2 τ ⟶
        M.turnObj k (M.isTurnOn_runTurn P.left_le P.left_le n)
          (M.isTurnOn_runTurn P.right_le P.right_le (M.lastStep j)) τ',
      IsTopMove (2 * (M.point j).1) f := by
  obtain rfl := P.right.eq_addTwo
  have hβL : (M.runTurn j c c (M.lastStep j)).reach = (M.path j).length := by
    simp [runTurn, M.lastStep_eq j]
  have e : ∀ σ, M.turnTower (M.runTurn i a a n)
      { M.runTurn j c c (M.lastStep j) with reach := 0 } (addTwo m j) σ =
      M.turnTower (M.runTurn i a a n) (absentTurn i (addTwo m j)) (addTwo m j) σ :=
    fun σ => (M.turnTower_swap (α := absentTurn i (addTwo m j))
      (γ := { M.runTurn j c c (M.lastStep j) with reach := 0 }) rfl rfl σ).symm.trans
      (M.turnTower_swap (α := absentTurn i (addTwo m j)) (γ := absentTurn i (addTwo m j)) rfl rfl σ)
  obtain ⟨⟨f, hf⟩, g, hg⟩ := M.exists_isTopMove_right (k := k) (i := j)
    (M.isTurnOn_runTurn P.left_le P.left_le n)
    (M.isTurnOn_runTurn P.right_le P.right_le (M.lastStep j)) rfl hβL rfl rfl P.order τ τ' hτ
  exact ⟨hf.exists_of_target (e τ') _, hg.exists_of_source (e τ) _⟩

namespace PairMoves

variable {P : GenFamily.TurnPair i j a c c' m m₁ m₂ m₃} (S : M.PairMoves k P)

/-- **The birth of the right turn passes the saddle up of the left one**, if every step does. -/
theorem birth_up_left_of_steps {p w y l : Fin r → ℤ} (h₁ : w = p + Pi.single j 1)
    (h₂ : w = l + Pi.single i 1) (h₃ : p = y + Pi.single i 1) (h₄ : l = y + Pi.single j 1)
    (hbirth : ∀ s₀ s₁, IsTopMove (2 * (M.point i).1) s₀ → IsTopMove (2 * (M.point i).1) s₁ →
      EqUpToUnit k (S.right.birth w ≫ s₁)
        (s₀ ≫ (M.soloChoice k m₁ j c' P.right_le').run.birth l))
    (hslide : ∀ n, n + 1 < (M.path j).length → ∀ s s',
      IsTopMove (2 * (M.point i).1) s → IsTopMove (2 * (M.point i).1) s' →
      EqUpToUnit k (S.right.slide n w ≫ s')
        (s ≫ (M.soloChoice k m₁ j c' P.right_le').run.slide n l)) :
    EqUpToUnit k (S.rightSplit.birth h₁ ≫ S.leftSteps.up h₂)
      ((M.soloStepsTo k P.left_le P.left).up h₃ ≫ (M.soloSplit k P.right_le').birth h₄) := by
  simp only [rightSplit, soloSplit, splitTurn]
  exact eqUpToUnit_runBirth_moves (pr := M.rightPairs j c c (M.runTurn i a a (M.lastStep i)))
    (pr' := M.soloPairs m₁ j c' c')
    (TX := fun τ => M.turnTower (M.soloPairs m i a a (M.lastStep i)).1
      (M.soloPairs m i a a (M.lastStep i)).2 m τ)
    (TY := fun τ => M.colourTower τ m₁)
    (hTX := fun τ => M.towerAfter_turnTower (M.isTurnOn_soloPairs P.left_le P.left_le _).1
      (M.isTurnOn_soloPairs P.left_le P.left_le _).2 τ)
    (hTY := fun τ => M.towerAfter_colourTower τ m₁)
    (fun σ => (M.turnTower_swap (α := absentTurn i m) (γ := absentTurn i m) rfl rfl σ).symm.trans
      (M.turnTower_swap (α := absentTurn i m) (γ := M.runTurn j c c 0) rfl (by simp [runTurn]) σ))
    (fun σ => (M.turnTower_colour (by simp [leftPairs, runTurn]) rfl σ).symm)
    S.right
    (M.soloChoice k m₁ j c' P.right_le').run _ h₁ h₄
    (fun n _ => (exists_isTopMove_step_left P (n + 1) (by rw [h₂, add_sub_cancel_right])).1)
    hbirth hslide (Φ := S.leftSteps.up h₂)
    (φ := (M.soloStepsTo k P.left_le P.left).up h₃) (S.isTopMove_left h₂).1
    (isTopMove_soloStepsTo _ _ h₃).1

/-- **The birth of the right turn passes the saddle down of the left one**, if every step does. -/
theorem birth_down_left_of_steps {p w y l : Fin r → ℤ} (h₁ : w = p + Pi.single j 1)
    (h₂ : w = l + Pi.single i 1) (h₃ : p = y + Pi.single i 1) (h₄ : l = y + Pi.single j 1)
    (hbirth : ∀ s₀ s₁, IsTopMove (2 * (M.point i).1) s₀ → IsTopMove (2 * (M.point i).1) s₁ →
      EqUpToUnit k ((M.soloChoice k m₁ j c' P.right_le').run.birth w ≫ s₁)
        (s₀ ≫ S.right.birth l))
    (hslide : ∀ n, n + 1 < (M.path j).length → ∀ s s',
      IsTopMove (2 * (M.point i).1) s → IsTopMove (2 * (M.point i).1) s' →
      EqUpToUnit k ((M.soloChoice k m₁ j c' P.right_le').run.slide n w ≫ s')
        (s ≫ S.right.slide n l)) :
    EqUpToUnit k ((M.soloSplit k P.right_le').birth h₁ ≫ S.leftSteps.down h₂)
      ((M.soloStepsTo k P.left_le P.left).down h₃ ≫ S.rightSplit.birth h₄) := by
  simp only [rightSplit, soloSplit, splitTurn]
  exact eqUpToUnit_runBirth_moves (pr := M.soloPairs m₁ j c' c')
    (pr' := M.rightPairs j c c (M.runTurn i a a (M.lastStep i)))
    (TX := fun τ => M.colourTower τ m₁)
    (TY := fun τ => M.turnTower (M.soloPairs m i a a (M.lastStep i)).1
      (M.soloPairs m i a a (M.lastStep i)).2 m τ)
    (hTX := fun τ => M.towerAfter_colourTower τ m₁)
    (hTY := fun τ => M.towerAfter_turnTower (M.isTurnOn_soloPairs P.left_le P.left_le _).1
      (M.isTurnOn_soloPairs P.left_le P.left_le _).2 τ)
    (fun σ => (M.turnTower_colour (by simp [leftPairs, runTurn]) rfl σ).symm)
    (fun σ => (M.turnTower_swap (α := absentTurn i m) (γ := absentTurn i m) rfl rfl σ).symm.trans
      (M.turnTower_swap (α := absentTurn i m) (γ := M.runTurn j c c 0) rfl (by simp [runTurn]) σ))
    (M.soloChoice k m₁ j c' P.right_le').run S.right _ h₁ h₄
    (fun n _ => (exists_isTopMove_step_left P (n + 1) (by rw [h₂, add_sub_cancel_right])).2)
    hbirth hslide (Φ := S.leftSteps.down h₂)
    (φ := (M.soloStepsTo k P.left_le P.left).down h₃) (S.isTopMove_left h₂).2
    (isTopMove_soloStepsTo _ _ h₃).2

/-- **The birth of the left turn passes the saddle up of the right one**, if every step does. -/
theorem birth_up_right_of_steps {p w y l : Fin r → ℤ} (h₁ : w = p + Pi.single i 1)
    (h₂ : w = l + Pi.single j 1) (h₃ : p = y + Pi.single j 1) (h₄ : l = y + Pi.single i 1)
    (hbirth : ∀ s₀ s₁, IsTopMove (2 * (M.point j).1) s₀ → IsTopMove (2 * (M.point j).1) s₁ →
      EqUpToUnit k (S.left.birth w ≫ s₁)
        (s₀ ≫ (M.soloChoice k m₂ i a P.left_le').run.birth l))
    (hslide : ∀ n, n + 1 < (M.path i).length → ∀ s s',
      IsTopMove (2 * (M.point j).1) s → IsTopMove (2 * (M.point j).1) s' →
      EqUpToUnit k (S.left.slide n w ≫ s')
        (s ≫ (M.soloChoice k m₂ i a P.left_le').run.slide n l)) :
    EqUpToUnit k (S.leftSplit.birth h₁ ≫ S.rightSteps.up h₂)
      ((M.soloStepsTo k P.right_le P.right).up h₃ ≫ (M.soloSplit k P.left_le').birth h₄) := by
  simp only [leftSplit, soloSplit, splitTurn]
  exact eqUpToUnit_runBirth_moves (pr := M.leftPairs i a a (M.runTurn j c c (M.lastStep j)))
    (pr' := M.soloPairs m₂ i a a)
    (TX := fun τ => M.turnTower (M.soloPairs m j c c (M.lastStep j)).1
      (M.soloPairs m j c c (M.lastStep j)).2 m τ)
    (TY := fun τ => M.colourTower τ m₂)
    (hTX := fun τ => M.towerAfter_turnTower (M.isTurnOn_soloPairs P.right_le P.right_le _).1
      (M.isTurnOn_soloPairs P.right_le P.right_le _).2 τ)
    (hTY := fun τ => M.towerAfter_colourTower τ m₂)
    (fun σ => (M.turnTower_swap (by simp [leftPairs, runTurn]) rfl σ).symm)
    (fun σ => (M.turnTower_colour (by simp [leftPairs, runTurn]) rfl σ).symm)
    S.left
    (M.soloChoice k m₂ i a P.left_le').run _ h₁ h₄
    (fun n _ => (exists_isTopMove_step_right P (n + 1) (by rw [h₂, add_sub_cancel_right])).1)
    hbirth hslide (Φ := S.rightSteps.up h₂)
    (φ := (M.soloStepsTo k P.right_le P.right).up h₃) (S.isTopMove_right h₂).1
    (isTopMove_soloStepsTo _ _ h₃).1

/-- **The birth of the left turn passes the saddle down of the right one**, if every step does. -/
theorem birth_down_right_of_steps {p w y l : Fin r → ℤ} (h₁ : w = p + Pi.single i 1)
    (h₂ : w = l + Pi.single j 1) (h₃ : p = y + Pi.single j 1) (h₄ : l = y + Pi.single i 1)
    (hbirth : ∀ s₀ s₁, IsTopMove (2 * (M.point j).1) s₀ → IsTopMove (2 * (M.point j).1) s₁ →
      EqUpToUnit k ((M.soloChoice k m₂ i a P.left_le').run.birth w ≫ s₁)
        (s₀ ≫ S.left.birth l))
    (hslide : ∀ n, n + 1 < (M.path i).length → ∀ s s',
      IsTopMove (2 * (M.point j).1) s → IsTopMove (2 * (M.point j).1) s' →
      EqUpToUnit k ((M.soloChoice k m₂ i a P.left_le').run.slide n w ≫ s')
        (s ≫ S.left.slide n l)) :
    EqUpToUnit k ((M.soloSplit k P.left_le').birth h₁ ≫ S.rightSteps.down h₂)
      ((M.soloStepsTo k P.right_le P.right).down h₃ ≫ S.leftSplit.birth h₄) := by
  simp only [leftSplit, soloSplit, splitTurn]
  exact eqUpToUnit_runBirth_moves (pr := M.soloPairs m₂ i a a)
    (pr' := M.leftPairs i a a (M.runTurn j c c (M.lastStep j)))
    (TX := fun τ => M.colourTower τ m₂)
    (TY := fun τ => M.turnTower (M.soloPairs m j c c (M.lastStep j)).1
      (M.soloPairs m j c c (M.lastStep j)).2 m τ)
    (hTX := fun τ => M.towerAfter_colourTower τ m₂)
    (hTY := fun τ => M.towerAfter_turnTower (M.isTurnOn_soloPairs P.right_le P.right_le _).1
      (M.isTurnOn_soloPairs P.right_le P.right_le _).2 τ)
    (fun σ => (M.turnTower_colour (by simp [leftPairs, runTurn]) rfl σ).symm)
    (fun σ => (M.turnTower_swap (by simp [leftPairs, runTurn]) rfl σ).symm)
    (M.soloChoice k m₂ i a P.left_le').run S.left _ h₁ h₄
    (fun n _ => (exists_isTopMove_step_right P (n + 1) (by rw [h₂, add_sub_cancel_right])).2)
    hbirth hslide (Φ := S.rightSteps.down h₂)
    (φ := (M.soloStepsTo k P.right_le P.right).down h₃) (S.isTopMove_right h₂).2
    (isTopMove_soloStepsTo _ _ h₃).2

end PairMoves

end TangleMarking

end FoamCat

end
