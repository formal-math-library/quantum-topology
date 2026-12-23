/-
The inverse crossing of a BP Hopf algebra.
-/
import Canon.Lemmas.FurtherTheory.BPHopf.CopairingInverse
import Canon.Lemmas.FurtherTheory.BPHopf.Symmetry

/-!
# The inverse crossing of a BP Hopf algebra

The last axiom of a BP Hopf algebra writes the crossing through the inverse crossing and four
copairings.  As copairings are invertible under nesting, the inverse crossing is a like composite
of the crossing, and the two formulas are equivalent.

## Main results

* `FurtherTheory.BP.braidingComposite_iff`: the two formulas.
* `FurtherTheory.BP.braiding_inv_eq`: `(p13)`.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace FurtherTheory.BP

open BPHopfObj HandleCalculus HandleCalculus.BP
open RibbonCopairing (monodromy_comp)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y Z W : C} [MonObj X]

/-- The two elements of a pair multiply the first factor from the left, one before and one after a
morphism. -/
def leftAround (p : 𝟙_ C ⟶ X ⊗ X) (F : X ⊗ Y ⟶ X ⊗ Z) : X ⊗ Y ⟶ X ⊗ Z :=
  leftCoaction p ▷ Y ≫ (α_ X X Y).hom ≫ X ◁ F ≫ (α_ X X Z).inv ≫ μ[X] ▷ Z

/-- The two elements of a pair multiply the second factor from the right, one before and one after a
morphism. -/
def rightAround (p : 𝟙_ C ⟶ X ⊗ X) (F : Y ⊗ X ⟶ Z ⊗ X) : Y ⊗ X ⟶ Z ⊗ X :=
  Y ◁ rightCoaction p ≫ (α_ Y X X).inv ≫ F ▷ X ≫ (α_ Z X X).hom ≫ Z ◁ μ[X]

/-- Two left coactions, one inside the other, are that of one pair nested in the other. -/
theorem leftCoaction_comp (p q : 𝟙_ C ⟶ X ⊗ X) :
    leftCoaction p ≫ X ◁ leftCoaction q ≫ (α_ X X X).inv ≫ μ[X] ▷ X =
      leftCoaction (p ≫ monodromy q) := by
  have m : X ◁ μ[X] ≫ μ[X] = (α_ X X X).inv ≫ μ[X] ▷ X ≫ μ[X] := by simp
  calc _ = 𝟙 _ ⊗≫ p ▷ X ⊗≫ X ◁ (𝟙_ C ◁ μ[X] ≫ q ▷ X) ⊗≫ X ◁ X ◁ μ[X] ⊗≫ μ[X] ▷ X := by
        simp only [leftCoaction]
        monoidal
    _ = 𝟙 _ ⊗≫ p ▷ X ⊗≫ X ◁ q ▷ (X ⊗ X) ⊗≫ ((X ⊗ X) ◁ (X ◁ μ[X] ≫ μ[X]) ≫ μ[X] ▷ X) := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ p ▷ X ⊗≫ X ◁ q ▷ (X ⊗ X) ⊗≫ μ[X] ▷ (X ⊗ X ⊗ X) ⊗≫ X ◁ (μ[X] ▷ X ≫ μ[X]) := by
        rw [whisker_exchange, m]
        monoidal
    _ = _ := by
        rw [leftCoaction, monodromy, insertCopairing, tensorHom_def]
        monoidal

/-- Two pairs around a morphism on the left are one pair nested in the other. -/
theorem leftAround_leftAround (p q : 𝟙_ C ⟶ X ⊗ X) (F : X ⊗ Y ⟶ X ⊗ Z) :
    leftAround p (leftAround q F) = leftAround (p ≫ monodromy q) F := by
  have m : X ◁ μ[X] ≫ μ[X] = (α_ X X X).inv ≫ μ[X] ▷ X ≫ μ[X] := by simp
  calc _ = 𝟙 _ ⊗≫ (leftCoaction p ≫ X ◁ leftCoaction q) ▷ Y ⊗≫ X ◁ X ◁ F ⊗≫
        (X ◁ μ[X] ≫ μ[X]) ▷ Z := by
        simp only [leftAround]
        monoidal
    _ = 𝟙 _ ⊗≫ (leftCoaction p ≫ X ◁ leftCoaction q) ▷ Y ⊗≫ ((X ⊗ X) ◁ F ≫ μ[X] ▷ (X ⊗ Z)) ⊗≫
        μ[X] ▷ Z := by
        rw [m]
        monoidal
    _ = _ := by
        rw [whisker_exchange, leftAround, ← leftCoaction_comp]
        monoidal

/-- The pair of units does nothing on the left. -/
theorem leftAround_one (F : X ⊗ Y ⟶ X ⊗ Z) :
    leftAround ((λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[X])) F = F := by
  calc _ = 𝟙 _ ⊗≫ η[X] ▷ (X ⊗ Y) ⊗≫ X ◁ (η[X] ▷ X ≫ μ[X]) ▷ Y ⊗≫ X ◁ F ⊗≫ μ[X] ▷ Z := by
        rw [leftAround, leftCoaction, tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ (η[X] ▷ (X ⊗ Y) ≫ X ◁ F) ⊗≫ μ[X] ▷ Z := by
        rw [MonObj.one_mul]
        monoidal
    _ = 𝟙 _ ⊗≫ F ⊗≫ (η[X] ▷ X ≫ μ[X]) ▷ Z := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [MonObj.one_mul]
        monoidal

/-- A monodromy before a morphism leaves a pair around it on the left. -/
theorem monodromy_leftAround (p q : 𝟙_ C ⟶ X ⊗ X) (F : X ⊗ X ⟶ X ⊗ Z) :
    leftAround p (monodromy q ≫ F) = monodromy q ≫ leftAround p F := by
  have h : leftCoaction p ▷ X ≫ (α_ X X X).hom ≫ X ◁ monodromy q =
      monodromy q ≫ leftCoaction p ▷ X ≫ (α_ X X X).hom := by
    let T : X ⊗ X ⟶ (X ⊗ X) ⊗ X := ((ρ_ X).inv ≫ X ◁ q) ▷ X ⊗≫ (X ⊗ X) ◁ μ[X]
    calc _ = 𝟙 _ ⊗≫ p ▷ (X ⊗ X) ⊗≫ X ◁ (μ[X] ▷ (𝟙_ C ⊗ X) ≫ X ◁ q ▷ X) ⊗≫
          X ◁ X ◁ X ◁ μ[X] ⊗≫ X ◁ μ[X] ▷ X := by
          rw [leftCoaction, monodromy, insertCopairing, tensorHom_def']
          monoidal
      _ = 𝟙 _ ⊗≫ p ▷ (X ⊗ X) ⊗≫ X ◁ X ◁ X ◁ q ▷ X ⊗≫
          X ◁ (μ[X] ▷ (X ⊗ (X ⊗ X)) ≫ X ◁ X ◁ μ[X]) ⊗≫ X ◁ μ[X] ▷ X := by
          rw [← whisker_exchange]
          monoidal
      _ = 𝟙 _ ⊗≫ (p ▷ (X ⊗ X) ≫ (X ⊗ X) ◁ T) ⊗≫ X ◁ (μ[X] ▷ X ≫ μ[X]) ▷ X := by
          rw [← whisker_exchange]
          monoidal
      _ = 𝟙 _ ⊗≫ T ⊗≫ p ▷ ((X ⊗ X) ⊗ X) ⊗≫ X ◁ (X ◁ μ[X] ≫ μ[X]) ▷ X := by
          rw [← whisker_exchange, MonObj.mul_assoc]
          monoidal
      _ = 𝟙 _ ⊗≫ T ⊗≫ (𝟙_ C ◁ μ[X] ≫ p ▷ X) ▷ X ⊗≫ X ◁ μ[X] ▷ X := by
          rw [whisker_exchange]
          monoidal
      _ = _ := by
          rw [leftCoaction, monodromy, insertCopairing, tensorHom_def']
          monoidal
  rw [leftAround, whiskerLeft_comp, Category.assoc, reassoc_of% h]
  simp [leftAround]

/-- A monodromy after a morphism leaves a pair around it on the left. -/
theorem leftAround_monodromy (p q : 𝟙_ C ⟶ X ⊗ X) (F : X ⊗ Y ⟶ X ⊗ X) :
    leftAround p (F ≫ monodromy q) = leftAround p F ≫ monodromy q := by
  have m : X ◁ μ[X] ≫ μ[X] = (α_ X X X).inv ≫ μ[X] ▷ X ≫ μ[X] := by simp
  have h : X ◁ monodromy q ≫ (α_ X X X).inv ≫ μ[X] ▷ X =
      (α_ X X X).inv ≫ μ[X] ▷ X ≫ monodromy q := by
    symm
    calc _ = 𝟙 _ ⊗≫ (μ[X] ▷ (𝟙_ C ⊗ X) ≫ X ◁ q ▷ X) ⊗≫ X ◁ X ◁ μ[X] ⊗≫ μ[X] ▷ X := by
          rw [monodromy, insertCopairing, tensorHom_def']
          monoidal
      _ = 𝟙 _ ⊗≫ X ◁ X ◁ q ▷ X ⊗≫ (μ[X] ▷ (X ⊗ (X ⊗ X)) ≫ X ◁ X ◁ μ[X]) ⊗≫ μ[X] ▷ X := by
          rw [← whisker_exchange]
          monoidal
      _ = 𝟙 _ ⊗≫ X ◁ X ◁ q ▷ X ⊗≫ X ◁ X ◁ X ◁ μ[X] ⊗≫ (μ[X] ▷ X ≫ μ[X]) ▷ X := by
          rw [← whisker_exchange]
          monoidal
      _ = _ := by
          rw [MonObj.mul_assoc, monodromy, insertCopairing, tensorHom_def']
          monoidal
  rw [leftAround, whiskerLeft_comp, Category.assoc, h]
  simp [leftAround]

/-- Pairs around a morphism on the left and on the right are independent. -/
theorem leftAround_rightAround (p q : 𝟙_ C ⟶ X ⊗ X) (F : X ⊗ X ⟶ X ⊗ X) :
    leftAround p (rightAround q F) = rightAround q (leftAround p F) := by
  calc _ = 𝟙 _ ⊗≫ (leftCoaction p ▷ X ≫ (X ⊗ X) ◁ rightCoaction q) ⊗≫ X ◁ F ▷ X ⊗≫
        ((X ⊗ X) ◁ μ[X] ≫ μ[X] ▷ X) := by
        rw [leftAround, rightAround]
        monoidal
    _ = _ := by
        rw [← whisker_exchange (leftCoaction p), whisker_exchange μ[X] μ[X], leftAround,
          rightAround]
        monoidal

/-- Pairs around a morphism on both sides, through the coactions. -/
theorem leftAround_rightAround_eq (p q : 𝟙_ C ⟶ X ⊗ X) (F : X ⊗ X ⟶ X ⊗ X) :
    leftAround p (rightAround q F) = (leftCoaction p ⊗ₘ rightCoaction q) ≫
      (α_ X X (X ⊗ X)).hom ≫ X ◁ (α_ X X X).inv ≫ X ◁ F ▷ X ≫ X ◁ (α_ X X X).hom ≫
        (α_ X X (X ⊗ X)).inv ≫ (μ[X] ⊗ₘ μ[X]) := by
  rw [leftAround, rightAround, tensorHom_def (leftCoaction p), tensorHom_def' μ[X]]
  monoidal

section Right

open MonoidalOpposite

/-- A pair around a morphism on the right is the mirror image of one on the left. -/
theorem rightAround_eq (p : 𝟙_ C ⟶ X ⊗ X) (F : Y ⊗ X ⟶ Z ⊗ X) :
    rightAround p F = (leftAround (X := mop X) (Y := mop Y) (Z := mop Z) p.mop F.mop).unmop :=
  rfl

/-- Two pairs around a morphism on the right are one pair nested in the other. -/
theorem rightAround_rightAround (p q : 𝟙_ C ⟶ X ⊗ X) (F : Y ⊗ X ⟶ Z ⊗ X) :
    rightAround p (rightAround q F) = rightAround (p ≫ monodromy q) F := by
  refine (congrArg Quiver.Hom.unmop (leftAround_leftAround (X := mop X) p.mop q.mop F.mop)).trans ?_
  rw [rightAround_eq, ← unmop_monodromy]
  rfl

/-- The pair of units does nothing on the right. -/
theorem rightAround_one (F : Y ⊗ X ⟶ Z ⊗ X) :
    rightAround ((λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[X])) F = F := by
  refine Eq.trans ?_ (congrArg Quiver.Hom.unmop (leftAround_one (X := mop X) F.mop))
  rw [unitors_inv_equal]
  rfl

/-- A monodromy before a morphism leaves a pair around it on the right. -/
theorem monodromy_rightAround (p q : 𝟙_ C ⟶ X ⊗ X) (F : X ⊗ X ⟶ Z ⊗ X) :
    rightAround p (monodromy q ≫ F) = monodromy q ≫ rightAround p F := by
  rw [← unmop_monodromy]
  exact congrArg Quiver.Hom.unmop (monodromy_leftAround (X := mop X) p.mop q.mop F.mop)

/-- A monodromy after a morphism leaves a pair around it on the right. -/
theorem rightAround_monodromy (p q : 𝟙_ C ⟶ X ⊗ X) (F : Y ⊗ X ⟶ X ⊗ X) :
    rightAround p (F ≫ monodromy q) = rightAround p F ≫ monodromy q := by
  rw [← unmop_monodromy]
  exact congrArg Quiver.Hom.unmop (leftAround_monodromy (X := mop X) p.mop q.mop F.mop)

end Right

section Braided

variable [BraidedCategory C]

/-- The right side of the last axiom, with the antipodes moved to the copairings. -/
theorem braidingComposite_eq (S : X ⟶ X) (w : 𝟙_ C ⟶ X ⊗ X) :
    braidingComposite S w = leftAround (w ≫ S ▷ X) (rightAround (w ≫ X ◁ S)
      (monodromy w ≫ (β_ X X).inv ≫ monodromy w)) := by
  have hl : leftCoaction (w ≫ S ▷ X) = leftCoaction w ≫ S ▷ X := by
    calc _ = 𝟙 _ ⊗≫ w ▷ X ⊗≫ (S ▷ (X ⊗ X) ≫ X ◁ μ[X]) := by
          rw [leftCoaction]
          monoidal
      _ = _ := by
          rw [← whisker_exchange, leftCoaction]
          monoidal
  have hr : rightCoaction (w ≫ X ◁ S) = rightCoaction w ≫ X ◁ S := by
    calc _ = 𝟙 _ ⊗≫ X ◁ w ⊗≫ ((X ⊗ X) ◁ S ≫ μ[X] ▷ X) := by
          rw [rightCoaction]
          monoidal
      _ = _ := by
          rw [whisker_exchange, rightCoaction]
          monoidal
  set B := monodromy w ≫ (β_ X X).inv ≫ monodromy w with hB
  calc _ = 𝟙 _ ⊗≫ leftCoaction w ▷ X ⊗≫ (X ◁ (X ◁ rightCoaction w) ≫ S ▷ (X ⊗ (X ⊗ X))) ⊗≫
        X ◁ (B ▷ X ≫ (X ⊗ X) ◁ S) ⊗≫ X ◁ X ◁ μ[X] ⊗≫ μ[X] ▷ X := by
        rw [braidingComposite, ← hB, tensorHom_def (leftCoaction w), tensorHom_def S,
          tensorHom_def B, tensorHom_def' μ[X]]
        monoidal
    _ = _ := by
        rw [whisker_exchange, ← whisker_exchange B, leftAround, rightAround, hl, hr]
        monoidal

/-- The formula for the crossing and that for the inverse crossing, for a pair with an inverse under
nesting. -/
theorem braidingComposite_iff {S : X ⟶ X} {w : 𝟙_ C ⟶ X ⊗ X} (hS : w ≫ S ▷ X = w ≫ X ◁ S)
    (h₁ : w ≫ monodromy (w ≫ X ◁ S) = (λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[X]))
    (h₂ : (w ≫ X ◁ S) ≫ monodromy w = (λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[X])) :
    braidingComposite S w = (β_ X X).hom ↔
      leftAround w (rightAround w (monodromy (w ≫ X ◁ S) ≫ (β_ X X).hom ≫
        monodromy (w ≫ X ◁ S))) = (β_ X X).inv := by
  rw [braidingComposite_eq, hS]
  set w' := w ≫ X ◁ S
  have c (F : X ⊗ X ⟶ X ⊗ X) :
      leftAround w (rightAround w (leftAround w' (rightAround w' F))) = F := by
    rw [← leftAround_rightAround, leftAround_leftAround, rightAround_rightAround, h₁,
      leftAround_one, rightAround_one]
  have c' (F : X ⊗ X ⟶ X ⊗ X) :
      leftAround w' (rightAround w' (leftAround w (rightAround w F))) = F := by
    rw [← leftAround_rightAround, leftAround_leftAround, rightAround_rightAround, h₂,
      leftAround_one, rightAround_one]
  have m₁ : monodromy w ≫ monodromy w' = 𝟙 (X ⊗ X) := by rw [monodromy_comp, h₁, monodromy_one]
  have m₂ : monodromy w' ≫ monodromy w = 𝟙 (X ⊗ X) := by rw [monodromy_comp, h₂, monodromy_one]
  constructor
  · intro h
    rw [← h, monodromy_rightAround, monodromy_leftAround, rightAround_monodromy,
      leftAround_monodromy, c]
    simp only [Category.assoc, m₁, reassoc_of% m₂, Category.comp_id]
  · intro h
    rw [← h, monodromy_rightAround, monodromy_leftAround, rightAround_monodromy,
      leftAround_monodromy, c']
    simp only [Category.assoc, m₂, reassoc_of% m₁, Category.comp_id]

/-- `(p13)`: the inverse crossing of a BP Hopf algebra by its crossing and four copairings. -/
theorem braiding_inv_eq {A : C} (H : BPHopfObj A) : letI := H.hopf
    (leftCoaction H.copairing ⊗ₘ rightCoaction H.copairing) ≫ (α_ A A (A ⊗ A)).hom ≫
      A ◁ (α_ A A A).inv ≫ A ◁ (monodromy (H.copairing ≫ A ◁ 𝒮[A]) ≫ (β_ A A).hom ≫
        monodromy (H.copairing ≫ A ◁ 𝒮[A])) ▷ A ≫ A ◁ (α_ A A A).hom ≫
          (α_ A A (A ⊗ A)).inv ≫ (μ[A] ⊗ₘ μ[A]) = (β_ A A).inv := by
  let := H.hopf
  rw [← leftAround_rightAround_eq]
  exact (braidingComposite_iff (copairing_antipode H)
    (monodromy_antipode H.copairing_comul (copairing_counit_right H))
    (HopfPairing.antipode_monodromy_right _ H.copairing_comul (copairing_counit_right H))).1
    H.braiding_eq

end Braided

end FurtherTheory.BP
