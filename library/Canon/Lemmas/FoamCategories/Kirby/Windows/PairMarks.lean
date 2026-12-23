/-
The saddles of two turns at their marks commute.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.MarkSquares
import Canon.Lemmas.FoamCategories.Kirby.Windows.PairTurns

/-!
# Saddles of two turns

Two turns all the way round become parallels one after the other, in either order, and parallels
become turns alike; the turn alone on the parallels of the other has its saddles into the cable
with four parallels more.

## Main definitions

* `FoamCat.TangleMarking.soloStepsTo`: the saddles of a turn alone, into a given cable.

## Main results

* `FoamCat.TangleMarking.PairMoves.up_up`, `FoamCat.TangleMarking.PairMoves.down_down`,
  `FoamCat.TangleMarking.PairMoves.up_down_left`, `FoamCat.TangleMarking.PairMoves.up_down_right`:
  the squares of saddles.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T) (k : Type)
  [Field k] {i j : Fin r} {a c c' : ℕ} {m m' m₁ m₂ m₃ : Fin r → ℕ}

/-- The saddles of a turn alone, into a cable `m'` with two parallels more. -/
def soloStepsTo (ha : a ≤ m i) (hs : IsTurnStep i m m') :
    MarkSteps (fun τ => M.fullObj k ha τ) (fun τ => M.colourArrow k τ m') (Pi.single i 1) where
  up h := (M.soloSteps k ha).up h ≫ eqToHom (by rw [hs.eq_addTwo])
  down h := eqToHom (by rw [hs.eq_addTwo]) ≫ (M.soloSteps k ha).down h

variable {M k}

theorem isTopMove_soloStepsTo (ha : a ≤ m i) (hs : IsTurnStep i m m') {t s : Fin r → ℤ}
    (h : t = s + Pi.single i 1) :
    IsTopMove (2 * (M.point i).1) ((M.soloStepsTo k ha hs).up h) ∧
      IsTopMove (2 * (M.point i).1) ((M.soloStepsTo k ha hs).down h) :=
  ⟨(M.isTopMove_soloSteps_up k ha h).comp_eqToHom (U := fun μ => M.colourTower s μ)
      (hU := fun μ => M.towerAfter_colourTower s μ) hs.eq_addTwo.symm,
    (M.isTopMove_soloSteps_down k ha h).eqToHom_comp (U := fun μ => M.colourTower t μ)
      (hU := fun μ => M.towerAfter_colourTower t μ) hs.eq_addTwo⟩

variable {P : GenFamily.TurnPair i j a c c' m m₁ m₂ m₃}

/-- The towers of two turns with one of them on parallels. -/
theorem turnTower_solo_of_pair (P : GenFamily.TurnPair i j a c c' m m₁ m₂ m₃) (τ : Fin r → ℤ) :
    M.turnTower (M.soloPairs m₂ i a a (M.lastStep i)).1 (M.soloPairs m₂ i a a (M.lastStep i)).2
        m₂ τ =
      M.turnTower (M.runTurn i a a (M.lastStep i))
        { M.runTurn j c c (M.lastStep j) with reach := 0 } (addTwo m j) τ ∧
    M.turnTower (M.soloPairs m₁ j c' c' (M.lastStep j)).1
        (M.soloPairs m₁ j c' c' (M.lastStep j)).2 m₁ τ =
      M.turnTower { M.runTurn i a a (M.lastStep i) with reach := 0 }
        ((M.runTurn j c c (M.lastStep j)).shifted (if i = j then 2 else 0)) (addTwo m i) τ ∧
    M.colourTower τ m₃ = M.colourTower τ (addTwo (addTwo m i) j) := by
  obtain rfl := P.left.eq_addTwo
  obtain rfl := P.right.eq_addTwo
  refine ⟨?_, ?_, by rw [P.right'.eq_addTwo]⟩
  · exact ((M.turnTower_swap (α := absentTurn i (addTwo m j))
      (γ := { M.runTurn j c c (M.lastStep j) with reach := 0 }) rfl rfl τ).symm.trans
      (M.turnTower_swap (α := absentTurn i (addTwo m j)) (γ := absentTurn i (addTwo m j)) rfl rfl
        τ)).symm
  · rw [M.turnTower_swap (α := { M.runTurn i a a (M.lastStep i) with reach := 0 })
      (γ := absentTurn j (addTwo m i)) rfl rfl τ]
    congr 1
    rw [P.moved]
    split_ifs <;> rfl

namespace PairMoves

variable (S : M.PairMoves k P)

/-- **Both turns become parallels** in either order. -/
theorem up_up {w l q v : Fin r → ℤ} (h₁ : w = l + Pi.single i 1) (h₂ : l = v + Pi.single j 1)
    (h₃ : w = q + Pi.single j 1) (h₄ : q = v + Pi.single i 1) :
    EqUpToUnit k (S.leftSteps.up h₁ ≫ (M.soloStepsTo k P.right_le' P.right').up h₂)
      (S.rightSteps.up h₃ ≫ (M.soloStepsTo k P.left_le' P.left').up h₄) :=
  .of_eq (markSquare_down (i := i) (j := j) (M.isTurnOn_runTurn P.left_le P.left_le (M.lastStep i))
    (M.isTurnOn_runTurn P.right_le P.right_le (M.lastStep j)) rfl rfl
    (by simp [runTurn, M.lastStep_eq i]) (by simp [runTurn, M.lastStep_eq j]) rfl
    (turnTower_solo_of_pair P q).1 (turnTower_solo_of_pair P l).2.1
    (turnTower_solo_of_pair P v).2.2 (by rw [h₃, add_sub_cancel_right])
    (by rw [h₁, add_sub_cancel_right])
    (by rw [h₃, h₄, add_sub_cancel_right, add_sub_cancel_right]) (S.isTopMove_right h₃).1
    (isTopMove_soloStepsTo _ _ h₄).1 (S.isTopMove_left h₁).1
    (isTopMove_soloStepsTo _ _ h₂).1).symm

/-- **Parallels become two turns** in either order. -/
theorem down_down {w l q v : Fin r → ℤ} (h₁ : v = l + Pi.single j 1) (h₂ : l = w + Pi.single i 1)
    (h₃ : v = q + Pi.single i 1) (h₄ : q = w + Pi.single j 1) :
    EqUpToUnit k ((M.soloStepsTo k P.right_le' P.right').down h₁ ≫ S.leftSteps.down h₂)
      ((M.soloStepsTo k P.left_le' P.left').down h₃ ≫ S.rightSteps.down h₄) :=
  .of_eq (markSquare_up (i := i) (j := j) (M.isTurnOn_runTurn P.left_le P.left_le (M.lastStep i))
    (M.isTurnOn_runTurn P.right_le P.right_le (M.lastStep j)) rfl rfl
    (by simp [runTurn, M.lastStep_eq i]) (by simp [runTurn, M.lastStep_eq j]) rfl
    (turnTower_solo_of_pair P q).1 (turnTower_solo_of_pair P l).2.1
    (turnTower_solo_of_pair P v).2.2 (by rw [h₃, add_sub_cancel_right])
    (by rw [h₁, add_sub_cancel_right])
    (by rw [h₃, h₄, add_sub_cancel_right, add_sub_cancel_right])
    (isTopMove_soloStepsTo _ _ h₃).2 (S.isTopMove_right h₄).2
    (isTopMove_soloStepsTo _ _ h₁).2 (S.isTopMove_left h₂).2).symm

/-- **The left turn becomes parallels, the right one is made of them.** -/
theorem up_down_left {w l q v : Fin r → ℤ} (h₁ : q = v + Pi.single i 1)
    (h₂ : v = l + Pi.single j 1) (h₃ : q = w + Pi.single j 1) (h₄ : w = l + Pi.single i 1) :
    EqUpToUnit k ((M.soloStepsTo k P.left_le' P.left').up h₁ ≫
        (M.soloStepsTo k P.right_le' P.right').down h₂)
      (S.rightSteps.down h₃ ≫ S.leftSteps.up h₄) :=
  .of_eq (markSquare_mixed (i := i) (j := j) (M.isTurnOn_runTurn P.left_le P.left_le (M.lastStep i))
    (M.isTurnOn_runTurn P.right_le P.right_le (M.lastStep j)) rfl rfl
    (by simp [runTurn, M.lastStep_eq i]) (by simp [runTurn, M.lastStep_eq j]) P.order rfl
    (turnTower_solo_of_pair P q).1 (turnTower_solo_of_pair P l).2.1
    (turnTower_solo_of_pair P v).2.2 (by rw [h₁, add_sub_cancel_right])
    (by rw [h₃, add_sub_cancel_right])
    (by rw [h₁, h₂, add_sub_cancel_right, add_sub_cancel_right])
    (isTopMove_soloStepsTo _ _ h₁).1 (isTopMove_soloStepsTo _ _ h₂).2
    (S.isTopMove_right h₃).2 (S.isTopMove_left h₄).1)

/-- **The right turn becomes parallels, the left one is made of them.** -/
theorem up_down_right {w l q v : Fin r → ℤ} (h₁ : q = v + Pi.single j 1)
    (h₂ : v = l + Pi.single i 1) (h₃ : q = w + Pi.single i 1) (h₄ : w = l + Pi.single j 1) :
    EqUpToUnit k ((M.soloStepsTo k P.right_le' P.right').up h₁ ≫
        (M.soloStepsTo k P.left_le' P.left').down h₂)
      (S.leftSteps.down h₃ ≫ S.rightSteps.up h₄) :=
  .of_eq (markSquare_mixed_swap (i := i) (j := j)
    (M.isTurnOn_runTurn P.left_le P.left_le (M.lastStep i))
    (M.isTurnOn_runTurn P.right_le P.right_le (M.lastStep j)) rfl rfl
    (by simp [runTurn, M.lastStep_eq i]) (by simp [runTurn, M.lastStep_eq j]) P.order rfl
    (turnTower_solo_of_pair P l).1 (turnTower_solo_of_pair P q).2.1
    (turnTower_solo_of_pair P v).2.2 (by rw [h₁, add_sub_cancel_right])
    (by rw [h₃, add_sub_cancel_right])
    (by rw [h₁, h₂, add_sub_cancel_right, add_sub_cancel_right])
    (isTopMove_soloStepsTo _ _ h₁).1 (isTopMove_soloStepsTo _ _ h₂).2
    (S.isTopMove_left h₃).2 (S.isTopMove_right h₄).1)

end PairMoves

end TangleMarking

end FoamCat

end
