/-
Turnbacks of the family of turns alone commute up to units.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.PairMarks
import Canon.Lemmas.FoamCategories.Kirby.Windows.PairSplits

/-!
# Two turnbacks of the family of turns alone

A cup of the family is a birth and a saddle, a cap a saddle and a death, so two of them commute up
to a unit by the laws of two turns.

## Main definitions

* `FoamCat.TangleMarking.PairMoves.twoTurns`: the two turns.

## Main results

* `FoamCat.TangleMarking.hasPairLaws_soloFamily`: the laws of named pairs.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T} {k : Type}
  [Field k] {i j : Fin r} {a c c' : ℕ} {m m₁ m₂ m₃ : Fin r → ℕ}
  {P : GenFamily.TurnPair i j a c c' m m₁ m₂ m₃}

variable (S : M.PairMoves k P)

/-- The squares of births that two turns need. -/
structure PairMoves.HasBirthSquares : Prop where
  /-- The two births commute. -/
  births : ∀ {t p q w : Fin r → ℤ} (h₁ : p = t + Pi.single i 1) (h₂ : w = p + Pi.single j 1)
    (h₃ : q = t + Pi.single j 1) (h₄ : w = q + Pi.single i 1),
    EqUpToUnit k ((M.soloSplit k P.left_le).birth h₁ ≫ S.rightSplit.birth h₂)
      ((M.soloSplit k P.right_le).birth h₃ ≫ S.leftSplit.birth h₄)
  /-- The second birth passes the saddle up of the first. -/
  birth_up_left : ∀ {p w y l : Fin r → ℤ} (h₁ : w = p + Pi.single j 1)
    (h₂ : w = l + Pi.single i 1) (h₃ : p = y + Pi.single i 1) (h₄ : l = y + Pi.single j 1),
    EqUpToUnit k (S.rightSplit.birth h₁ ≫ S.leftSteps.up h₂)
      ((M.soloStepsTo k P.left_le P.left).up h₃ ≫ (M.soloSplit k P.right_le').birth h₄)
  /-- The second birth passes the saddle down of the first. -/
  birth_down_left : ∀ {p w y l : Fin r → ℤ} (h₁ : w = p + Pi.single j 1)
    (h₂ : w = l + Pi.single i 1) (h₃ : p = y + Pi.single i 1) (h₄ : l = y + Pi.single j 1),
    EqUpToUnit k ((M.soloSplit k P.right_le').birth h₁ ≫ S.leftSteps.down h₂)
      ((M.soloStepsTo k P.left_le P.left).down h₃ ≫ S.rightSplit.birth h₄)
  /-- The first birth passes the saddle up of the second. -/
  birth_up_right : ∀ {p w y l : Fin r → ℤ} (h₁ : w = p + Pi.single i 1)
    (h₂ : w = l + Pi.single j 1) (h₃ : p = y + Pi.single j 1) (h₄ : l = y + Pi.single i 1),
    EqUpToUnit k (S.leftSplit.birth h₁ ≫ S.rightSteps.up h₂)
      ((M.soloStepsTo k P.right_le P.right).up h₃ ≫ (M.soloSplit k P.left_le').birth h₄)
  /-- The first birth passes the saddle down of the second. -/
  birth_down_right : ∀ {p w y l : Fin r → ℤ} (h₁ : w = p + Pi.single i 1)
    (h₂ : w = l + Pi.single j 1) (h₃ : p = y + Pi.single j 1) (h₄ : l = y + Pi.single i 1),
    EqUpToUnit k ((M.soloSplit k P.left_le').birth h₁ ≫ S.rightSteps.down h₂)
      ((M.soloStepsTo k P.right_le P.right).down h₃ ≫ S.leftSplit.birth h₄)

/-- **The two turns.** -/
def PairMoves.twoTurns (h : S.HasBirthSquares) :
    TwoTurns k (Pi.single i 1) (Pi.single j 1)
      (fun τ => M.colourArrow k τ m) (fun τ => M.colourArrow k τ m₁)
      (fun τ => M.colourArrow k τ m₂) (fun τ => M.colourArrow k τ m₃)
      (fun τ => M.fullObj k P.left_le τ) (fun τ => M.fullObj k P.right_le τ)
      (fun τ => M.fullObj k (m := m₂) (i := i) P.left_le' τ)
      (fun τ => M.fullObj k (m := m₁) (i := j) P.right_le' τ)
      (fun τ => M.pairObj k P.left_le P.right_le τ) where
  a := M.soloSplit k P.left_le
  b := M.soloSplit k P.right_le
  a' := M.soloSplit k P.left_le'
  b' := M.soloSplit k P.right_le'
  aW := S.leftSplit
  bW := S.rightSplit
  γa := M.soloStepsTo k P.left_le P.left
  γb := M.soloStepsTo k P.right_le P.right
  γa' := M.soloStepsTo k P.left_le' P.left'
  γb' := M.soloStepsTo k P.right_le' P.right'
  σa := S.leftSteps
  σb := S.rightSteps
  births := h.births
  birth_up_a := h.birth_up_left
  birth_down_a := h.birth_down_left
  birth_up_b := h.birth_up_right
  birth_down_b := h.birth_down_right
  dot_birth_a := S.dot_birth_left
  dot_birth_b := S.dot_birth_right
  dot_death_a := S.dot_death_left
  dot_death_b := S.dot_death_right
  dot_up_a h₁ h₂ h₃ h₄ := .of_eq (S.dot_up_left h₁ h₂ h₃ h₄)
  dot_down_a h₁ h₂ h₃ h₄ := .of_eq (S.dot_down_left h₁ h₂ h₃ h₄)
  dot_up_b h₁ h₂ h₃ h₄ := .of_eq (S.dot_up_right h₁ h₂ h₃ h₄)
  dot_down_b h₁ h₂ h₃ h₄ := .of_eq (S.dot_down_right h₁ h₂ h₃ h₄)
  up_up := S.up_up
  down_down := S.down_down
  up_down_a := S.up_down_left
  up_down_b := S.up_down_right

variable {m' : Fin r → ℕ}

theorem soloFamily_cup_eq (t : Fin r → ℤ) (ha : a ≤ m i) (hs : IsTurnStep i m m') :
    (M.soloFamily k).cup t ha hs =
      (M.soloSplit k ha).birth (s := t) rfl ≫ (M.soloStepsTo k ha hs).up rfl := by
  rw [M.soloFamily_cup, soloCup_eq]
  rfl

theorem soloFamily_cap_eq (t : Fin r → ℤ) (ha : a ≤ m i) (hs : IsTurnStep i m m') :
    (M.soloFamily k).cap t ha hs =
      (M.soloStepsTo k ha hs).down (sub_add_cancel t (Pi.single i 1)).symm ≫
        (M.soloSplit k ha).death (sub_add_cancel t (Pi.single i 1)).symm := by
  rw [M.soloFamily_cap, soloCap_eq]
  exact (Category.assoc _ _ _).symm

/-- **The laws of named pairs hold for the family of turns alone.** -/
theorem hasPairLaws_soloFamily (M : TangleMarking T)
    (hsq : ∀ {i j : Fin r} {a c c' : ℕ} {m m₁ m₂ m₃ : Fin r → ℕ}
      (P : GenFamily.TurnPair i j a c c' m m₁ m₂ m₃),
      ∃ S : M.PairMoves k P, S.HasBirthSquares) :
    (M.soloFamily k).HasPairLaws k where
  cup_cup t {i j a c c' m m₁ m₂ m₃} P := by
    obtain ⟨S, h⟩ := hsq P
    rw [soloFamily_cup_eq, soloFamily_cup_eq, soloFamily_cup_eq, soloFamily_cup_eq]
    exact (S.twoTurns h).cup_cup rfl rfl rfl rfl
  cup_cap t {i j a c c' m m₁ m₂ m₃} P := by
    obtain ⟨S, h⟩ := hsq P
    rw [soloFamily_cup_eq, soloFamily_cup_eq, soloFamily_cap_eq, soloFamily_cap_eq]
    exact (S.twoTurns h).cup_cap rfl _ _ rfl
  cap_cup t {i j a c c' m m₁ m₂ m₃} P := by
    obtain ⟨S, h⟩ := hsq P
    rw [soloFamily_cap_eq, soloFamily_cup_eq, soloFamily_cup_eq, soloFamily_cap_eq]
    exact (S.twoTurns h).cap_cup _ rfl rfl _
  cap_cap t {i j a c c' m m₁ m₂ m₃} P := by
    obtain ⟨S, h⟩ := hsq P
    rw [soloFamily_cap_eq, soloFamily_cap_eq, soloFamily_cap_eq, soloFamily_cap_eq]
    exact (S.twoTurns h).cap_cap _ _ _ _
  dot_dot h h' hd hd₁ hd' hd₂ := M.soloFamily_dot_dot k h h' hd hd₁ hd' hd₂
  dot_cup e h hs hp hp' hd := M.soloFamily_dot_cup k e h hs hp hp' hd
  cap_dot e h hs hp hp' hd := M.soloFamily_cap_dot k e h hs hp hp' hd

end TangleMarking

end FoamCat

end
