/-
A circle through a ring acts on bundles as the family from which it is bent.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.LoopTurn

/-!
# Elimination of a circle and a ring

Let `r A` be an endomorphism of every object `A` of a monoidal category, the dotted unknot around
the bundle `A`.  When a small circle through a dotted unknot together with any bundle can be erased,
and bundles which fill a dotted unknot leave a family of parallels, then a bundle which runs through
a dotted unknot together with a closed member of the family is a member of the family itself.  The
slide over the closed member follows.

## Main results

* `FurtherNotions.KirbyLocal.loopAct_eq`: the elimination.
* `FurtherNotions.KirbyLocal.circle_right`: small circles on the right of a bundle.
* `FurtherNotions.KirbyLocal.closing_whiskerRight_eq`: the slide.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace FurtherNotions.KirbyLocal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C} [ExactPairing X X]
  {r : ∀ A : C, A ⟶ A} {L M : C} {Ψ : ∀ A : C, L ⊗ A ⟶ M ⊗ A}

/-- A bundle which runs through a dotted unknot together with a closed member of a family is a
member of the family. -/
theorem loopAct_eq
    (hE : ∀ A, η_ X X ▷ A ≫ LoopTurn.act (r (X ⊗ A)) = (λ_ A).hom)
    (hleave : ∀ A, L ◁ X ◁ r A ≫ Ψ (X ⊗ A) =
      (α_ L X A).inv ≫ Ψ X ▷ A ≫ (α_ M X A).hom ≫ M ◁ X ◁ r A)
    (hcap : ∀ A, L ◁ (ε_ X X ▷ A ≫ (λ_ A).hom) ≫ Ψ A =
      Ψ ((X ⊗ X) ⊗ A) ≫ M ◁ (ε_ X X ▷ A ≫ (λ_ A).hom))
    (hassoc : ∀ A, L ◁ (α_ X X A).inv ≫ Ψ ((X ⊗ X) ⊗ A) =
      Ψ (X ⊗ (X ⊗ A)) ≫ M ◁ (α_ X X A).inv) (A : C) :
    LoopTurn.loopAct (Ψ X) (r (X ⊗ A)) = Ψ A := by
  symm
  calc Ψ A = L ◁ ((λ_ A).inv ≫ η_ X X ▷ A ≫ LoopTurn.act (r (X ⊗ A))) ≫ Ψ A := by
        rw [hE]
        simp
    _ = L ◁ ((λ_ A).inv ≫ η_ X X ▷ A ≫ (α_ X X A).hom) ≫ L ◁ X ◁ r (X ⊗ A) ≫
        L ◁ (α_ X X A).inv ≫ L ◁ (ε_ X X ▷ A ≫ (λ_ A).hom) ≫ Ψ A := by
        simp only [LoopTurn.act]
        monoidal
    _ = L ◁ ((λ_ A).inv ≫ η_ X X ▷ A ≫ (α_ X X A).hom) ≫ (L ◁ X ◁ r (X ⊗ A) ≫
        Ψ (X ⊗ (X ⊗ A))) ≫ M ◁ (α_ X X A).inv ≫ M ◁ (ε_ X X ▷ A ≫ (λ_ A).hom) := by
        rw [hcap, reassoc_of% hassoc]
        simp only [Category.assoc]
    _ = _ := by
        rw [hleave]
        simp only [LoopTurn.loopAct, LoopTurn.bendAt, LoopTurn.act]
        monoidal

/-- Two morphisms with the same mate are equal. -/
theorem eq_of_whiskerRight_evaluation {D D' : C} [ExactPairing D D'] {f g : D' ⟶ D'}
    (h : f ▷ D ≫ ε_ D D' = g ▷ D ≫ ε_ D D') : f = g := by
  have e : ∀ k : D' ⟶ D', k = 𝟙 _ ⊗≫ D' ◁ η_ D D' ⊗≫ (k ▷ D ≫ ε_ D D') ▷ D' ⊗≫ 𝟙 _ := fun k => by
    symm
    calc _ = 𝟙 _ ⊗≫ (D' ◁ η_ D D' ≫ k ▷ (D ⊗ D')) ⊗≫ ε_ D D' ▷ D' ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ k ⊗≫ (D' ◁ η_ D D' ⊗≫ ε_ D D' ▷ D') ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
          monoidal
      _ = _ := by
          rw [ExactPairing.coevaluation_evaluation'']
          monoidal
  rw [e f, e g, h]

/-- The evaluation of `X` inside that of `D`. -/
def nestedEvaluation (X D : C) [ExactPairing X X] [ExactPairing D D] :
    (D ⊗ X) ⊗ (X ⊗ D) ⟶ 𝟙_ C :=
  (α_ D X (X ⊗ D)).hom ≫ D ◁ (α_ X X D).inv ≫ D ◁ ε_ X X ▷ D ≫ D ◁ (λ_ D).hom ≫ ε_ D D

/-- A small circle on the right of a bundle is erased when it can be erased on the left. -/
theorem circle_right {D : C} [ExactPairing D D]
    (hE : η_ X X ▷ D ≫ LoopTurn.act (r (X ⊗ D)) = (λ_ D).hom)
    (ht : r (D ⊗ X) ▷ (X ⊗ D) ≫ nestedEvaluation X D = (D ⊗ X) ◁ r (X ⊗ D) ≫ nestedEvaluation X D) :
    LoopTurn.closing (r (D ⊗ X)) = 𝟙 D := by
  refine eq_of_whiskerRight_evaluation (D := D) ?_
  calc _ = 𝟙 _ ⊗≫ D ◁ η_ X X ▷ D ⊗≫ (r (D ⊗ X) ▷ (X ⊗ D) ≫ nestedEvaluation X D) := by
        simp only [nestedEvaluation, LoopTurn.closing, LoopTurn.bendAt]
        monoidal
    _ = 𝟙 _ ⊗≫ D ◁ (η_ X X ▷ D ≫ LoopTurn.act (r (X ⊗ D))) ⊗≫ ε_ D D := by
        rw [ht]
        simp only [LoopTurn.act, nestedEvaluation]
        monoidal
    _ = _ := by
        rw [hE]
        monoidal

/-- The slide of a strand over a closed member of a family. -/
theorem closing_whiskerRight_eq
    (hloop : LoopTurn.loopAct (Ψ X) (r (X ⊗ (X ⊗ X))) = Ψ (X ⊗ X))
    (hassoc : r (X ⊗ (X ⊗ X)) = (α_ X X X).inv ≫ r ((X ⊗ X) ⊗ X) ≫ (α_ X X X).hom)
    (hright : LoopTurn.closing (r ((X ⊗ X) ⊗ X)) = 𝟙 (X ⊗ X)) :
    LoopTurn.closing (Ψ X) ▷ X = LoopTurn.slidForm (Ψ (X ⊗ X)) := by
  rw [LoopTurn.slidForm_eq, ← hloop, hassoc]
  simp only [LoopTurn.loopAct, LoopTurn.act]
  symm
  calc _ = 𝟙 _ ⊗≫ ((L ⊗ X) ◁ η_ X X ≫ (LoopTurn.bendAt (Ψ X) ▷ X) ▷ (X ⊗ X)) ⊗≫
        M ◁ X ◁ r ((X ⊗ X) ⊗ X) ▷ X ⊗≫
          M ◁ (ε_ X X ▷ (X ⊗ X ⊗ X) ≫ 𝟙_ C ◁ X ◁ ε_ X X) ⊗≫ 𝟙 (M ⊗ X) := by monoidal
    _ = 𝟙 _ ⊗≫ LoopTurn.bendAt (Ψ X) ▷ X ⊗≫
        M ◁ X ◁ LoopTurn.closing (r ((X ⊗ X) ⊗ X)) ⊗≫ M ◁ ε_ X X ▷ X ⊗≫ 𝟙 (M ⊗ X) := by
        rw [whisker_exchange, ← whisker_exchange (ε_ X X) (X ◁ ε_ X X)]
        simp only [LoopTurn.closing, LoopTurn.bendAt]
        monoidal
    _ = _ := by
        rw [hright]
        simp only [LoopTurn.closing]
        monoidal

end FurtherNotions.KirbyLocal
