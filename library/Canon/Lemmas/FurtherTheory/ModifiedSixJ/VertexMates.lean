/-
The mates of a trivalent vertex that three rotations give back.
-/
import Canon.Lemmas.Center.Mate
import Canon.Lemmas.Pivotal.VertexCalculus

/-!
# The mates of a trivalent vertex

Let `x : 𝟙 ⟶ A ⊗ (B ⊗ D)` be a vector that three rotations give back, in a monoidal category with
two-sided duals of `A`, `B` and `D`. Then the two mates of the vertex `D' ⟶ A ⊗ B` with its last
leg bent down agree (`Pivotal.matesAgree_splitLast`). No pivotal structure on the category is
assumed.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A vector is its first leg bent down and up again. -/
theorem coevaluation_splitFirst {A W : C} (A' : C) [ExactPairing A A'] (x : 𝟙_ C ⟶ A ⊗ W) :
    η_ A A' ≫ A ◁ splitFirst A' x = x := by
  dsimp only [splitFirst]
  calc
    _ = 𝟙 _ ⊗≫ (η_ A A' ▷ 𝟙_ C ≫ (A ⊗ A') ◁ x) ⊗≫ A ◁ ε_ A A' ▷ W ⊗≫ 𝟙 _ := by monoidal
    _ = x ⊗≫ (η_ A A' ▷ A ⊗≫ A ◁ ε_ A A') ▷ W ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
    _ = x := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- A vector is its last leg bent down and up again. -/
theorem coevaluation_splitLast {A B D : C} (D' : C) [ExactPairing D' D]
    (x : 𝟙_ C ⟶ A ⊗ (B ⊗ D)) : η_ D' D ≫ splitLast D' x ▷ D = x ≫ (α_ A B D).inv := by
  dsimp only [splitLast]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ D' D ≫ (x ≫ (α_ A B D).inv) ▷ (D' ⊗ D)) ⊗≫
          (A ⊗ B) ◁ (ε_ D' D ▷ D) ⊗≫ 𝟙 _ := by monoidal
    _ = x ⊗≫ (A ⊗ B) ◁ (D ◁ η_ D' D ⊗≫ ε_ D' D ▷ D) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- Two rotations carry the first two legs round together. -/
theorem rotateFirst_rotateFirst {A B D : C} (A' B' : C) [ExactPairing A A'] [ExactPairing A' A]
    [ExactPairing B B'] [ExactPairing B' B] (x : 𝟙_ C ⟶ A ⊗ (B ⊗ D)) :
    rotateFirst B' (rotateFirst A' x) = η_ (B' ⊗ A') (A ⊗ B) ≫
      splitFirst (B' ⊗ A') (x ≫ (α_ A B D).inv) ▷ (A ⊗ B) := by
  dsimp only [rotateFirst, splitFirst]
  rw [ExactPairing.tensor_coevaluation, ExactPairing.tensor_evaluation]
  monoidal

/-- The two mates of a vertex with its last leg bent down agree when three rotations give the
vertex back. -/
theorem matesAgree_splitLast {A B D : C} (A' B' D' : C) [ExactPairing A A'] [ExactPairing A' A]
    [ExactPairing B B'] [ExactPairing B' B] [ExactPairing D D'] [ExactPairing D' D]
    (x : 𝟙_ C ⟶ A ⊗ (B ⊗ D)) (hx : rotateFirst D' (rotateFirst B' (rotateFirst A' x)) = x) :
    MatesAgree D' D (A ⊗ B) (B' ⊗ A') (splitLast D' x) := by
  have hr : splitFirst (B' ⊗ A') (x ≫ (α_ A B D).inv) =
      rightMate D' D (A ⊗ B) (B' ⊗ A') (splitLast D' x) := by
    apply CenterInduction.eq_rightMate_of_coevaluation
    rw [coevaluation_splitFirst, coevaluation_splitLast]
  have hl : splitFirst (B' ⊗ A') (x ≫ (α_ A B D).inv) =
      leftMate D' D (A ⊗ B) (B' ⊗ A') (splitLast D' x) := by
    apply CenterInduction.eq_leftMate_of_coevaluation
    rw [← rotateFirst_rotateFirst]
    conv_rhs => rw [← hx, splitLast_rotateFirst, coevaluation_splitFirst]
  exact hr.symm.trans hl

end Pivotal
