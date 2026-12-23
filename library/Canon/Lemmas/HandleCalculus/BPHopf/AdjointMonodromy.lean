/-
The inverse crossing of a BP Hopf algebra through the adjoint action.
-/
import Canon.Lemmas.HandleCalculus.BPHopf.Cocommutative
import Canon.StatementNotions.HabiroHopf

/-!
# The crossing and the adjoint action

When both parts of the copairing of a BP Hopf algebra act by the adjoint action on two objects, the
double crossing is undone.  The first part of the copairing is a coproduct, so that the pair splits
in two: one inserted to the left of both objects and one, with an antipode, in the middle.  The
double crossing carries the first to the middle, and there the two cancel.

## Main results

* `HandleCalculus.BP.braiding_inv_eq_copairing_adjointAction`: the inverse crossing is the crossing
  followed by the adjoint action of the copairing.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.BP

open CategoryTheory.BPHopfObj StatementNotions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}

section

variable [HopfObj X] (a : X ⊗ X ⟶ X) (w : 𝟙_ C ⟶ X ⊗ X)

/-- A pair is put to the left of two objects: the antipode of its first element stays, and the
second acts on the second object after the first. -/
def antipodeAct : X ⊗ X ⟶ X ⊗ X :=
  (λ_ (X ⊗ X)).inv ≫ w ▷ (X ⊗ X) ⊗≫ 𝒮[X] ▷ (X ⊗ (X ⊗ X)) ⊗≫ X ◁ (X ◁ a ≫ a)

/-- A middle insertion after a product and an action. -/
theorem mul_act_midAct : (μ[X] ⊗ₘ a) ≫ midAct a (w ≫ 𝒮[X] ▷ X) =
    𝟙 _ ⊗≫ (X ⊗ X) ◁ antipodeAct a w ⊗≫ (μ[X] ▷ X ≫ μ[X]) ▷ X := by
  have e : a ≫ (λ_ X).inv ≫ w ▷ X = (λ_ (X ⊗ X)).inv ≫ w ▷ (X ⊗ X) ≫ (X ⊗ X) ◁ a := by
    rw [← whisker_exchange]; simp
  calc _ = 𝟙 _ ⊗≫ μ[X] ▷ (X ⊗ X) ⊗≫ X ◁ (a ≫ (λ_ X).inv ≫ w ▷ X) ⊗≫
        X ◁ 𝒮[X] ▷ (X ⊗ X) ⊗≫ μ[X] ▷ (X ⊗ X) ⊗≫ X ◁ a := by
        simp only [midAct, insertCopairing, tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ μ[X] ▷ (X ⊗ X) ⊗≫ X ◁ w ▷ (X ⊗ X) ⊗≫
        X ◁ (X ◁ (X ◁ a) ≫ 𝒮[X] ▷ (X ⊗ X)) ⊗≫ (μ[X] ▷ (X ⊗ X) ≫ X ◁ a) := by
        rw [e]; monoidal
    _ = 𝟙 _ ⊗≫ (μ[X] ▷ (X ⊗ X) ≫ X ◁ antipodeAct a w) ⊗≫ μ[X] ▷ X := by
        rw [whisker_exchange 𝒮[X] (X ◁ a), ← whisker_exchange μ[X] a]
        simp only [antipodeAct]
        monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

variable {a w}

/-- Middle insertions of a pair and of its antipode cancel, when the first element of the pair has
the coproduct of a copairing. -/
theorem midAct_midAct_antipode (ha : μ[X] ▷ X ≫ a = (α_ X X X).hom ≫ X ◁ a ≫ a)
    (h1 : η[X] ▷ X ≫ a = (λ_ X).hom)
    (hw : w ≫ Δ[X] ▷ X ≫ (α_ X X X).hom = w ≫ ((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv) ▷ X ≫
      (α_ (X ⊗ X) X X).hom ≫ (α_ X X (X ⊗ X)).hom ≫ X ◁ X ◁ μ[X])
    (hε : w ≫ ε[X] ▷ X ≫ (λ_ X).hom = η[X]) :
    midAct a w ≫ midAct a (w ≫ 𝒮[X] ▷ X) = 𝟙 (X ⊗ X) := by
  have hf : w ▷ X ⊗≫ X ◁ antipodeAct a w ⊗≫ μ[X] ▷ X = η[X] ▷ X := by
    calc _ = (w ≫ ((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv) ▷ X ≫ (α_ (X ⊗ X) X X).hom ≫
          (α_ X X (X ⊗ X)).hom) ▷ X ⊗≫ X ◁ (𝒮[X] ▷ ((X ⊗ X) ⊗ X) ≫ X ◁ (μ[X] ▷ X)) ⊗≫
          ((X ⊗ X) ◁ a ≫ μ[X] ▷ X) := by
          simp only [antipodeAct, ((Iso.inv_comp_eq _).2 ha).symm]
          monoidal
      _ = (w ≫ Δ[X] ▷ X ≫ (α_ X X X).hom) ▷ X ⊗≫ X ◁ 𝒮[X] ▷ (X ⊗ X) ⊗≫
          μ[X] ▷ (X ⊗ X) ⊗≫ X ◁ a := by
          rw [← whisker_exchange, whisker_exchange μ[X] a, hw]
          monoidal
      _ = (w ≫ (Δ[X] ≫ X ◁ 𝒮[X] ≫ μ[X]) ▷ X) ▷ X ⊗≫ X ◁ a := by monoidal
      _ = (w ≫ ε[X] ▷ X ≫ (λ_ X).hom) ▷ X ⊗≫ (η[X] ▷ (X ⊗ X) ≫ X ◁ a) := by
          rw [HopfObj.antipode_right]
          monoidal
      _ = 𝟙 _ ⊗≫ (η[X] ▷ X ≫ a) ⊗≫ η[X] ▷ X := by
          rw [hε, ← whisker_exchange]
          monoidal
      _ = _ := by rw [h1]; monoidal
  calc _ = 𝟙 _ ⊗≫ X ◁ (w ▷ X ⊗≫ X ◁ antipodeAct a w ⊗≫ μ[X] ▷ X) ⊗≫ μ[X] ▷ X := by
        rw [midAct, Category.assoc, mul_act_midAct, MonObj.mul_assoc, insertCopairing]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ η[X] ≫ μ[X]) ▷ X := by rw [hf]; monoidal
    _ = 𝟙 _ := by rw [MonObj.mul_one]; monoidal

/-- A pair whose elements act by the adjoint action and by `a` is inserted to the left of both
objects and, with an antipode, in the middle. -/
theorem adjointAction_act (ha : μ[X] ▷ X ≫ a = (α_ X X X).hom ≫ X ◁ a ≫ a)
    (hw : w ≫ Δ[X] ▷ X ≫ (α_ X X X).hom = w ≫ ((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv) ▷ X ≫
      (α_ (X ⊗ X) X X).hom ≫ (α_ X X (X ⊗ X)).hom ≫ X ◁ X ◁ μ[X]) :
    (λ_ (X ⊗ X)).inv ≫ w ▷ (X ⊗ X) ≫ tensorμ X X X X ≫ (adjointAction X ⊗ₘ a) =
      overAct a w ≫ midAct a (w ≫ 𝒮[X] ▷ X) := by
  have hβ : (β_ (X ⊗ X) X).hom = 𝟙 _ ⊗≫ X ◁ (β_ X X).hom ⊗≫ (β_ X X).hom ▷ X ⊗≫ 𝟙 _ := by
    rw [BraidedCategory.braiding_tensor_left_hom]; monoidal
  calc _ = 𝟙 _ ⊗≫ w ▷ (X ⊗ X) ⊗≫ (X ◁ ((β_ X X).hom ▷ X) ≫ Δ[X] ▷ ((X ⊗ X) ⊗ X)) ⊗≫
        X ◁ (β_ X X).hom ▷ (X ⊗ X) ⊗≫ (μ[X] ▷ X ≫ X ◁ 𝒮[X]) ▷ (X ⊗ X) ⊗≫ μ[X] ▷ (X ⊗ X) ⊗≫
        X ◁ a := by
        simp only [adjointAction, tensorμ, tensorHom_def]
        monoidal
    _ = (λ_ (X ⊗ X)).inv ≫ (w ≫ Δ[X] ▷ X ≫ (α_ X X X).hom) ▷ (X ⊗ X) ⊗≫
        (X ⊗ X) ◁ ((β_ X X).hom ▷ X) ⊗≫ X ◁ (β_ X X).hom ▷ (X ⊗ X) ⊗≫
        ((X ⊗ X) ◁ 𝒮[X] ≫ μ[X] ▷ X) ▷ (X ⊗ X) ⊗≫ μ[X] ▷ (X ⊗ X) ⊗≫ X ◁ a := by
        rw [whisker_exchange, whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ w ▷ (X ⊗ X) ⊗≫ X ◁ w ▷ (X ⊗ (X ⊗ X)) ⊗≫
        (X ⊗ X) ◁ ((μ[X] ▷ X ≫ (β_ X X).hom) ▷ X) ⊗≫ X ◁ (β_ X X).hom ▷ (X ⊗ X) ⊗≫
        ((X ⊗ X) ◁ 𝒮[X] ≫ μ[X] ▷ X) ▷ (X ⊗ X) ⊗≫ μ[X] ▷ (X ⊗ X) ⊗≫ X ◁ a := by
        rw [hw]
        monoidal
    _ = 𝟙 _ ⊗≫ w ▷ (X ⊗ X) ⊗≫ X ◁ (w ▷ (X ⊗ X) ≫ (X ⊗ X) ◁ (β_ X X).hom) ▷ X ⊗≫
        (X ⊗ X) ◁ (β_ X X).hom ▷ (X ⊗ X) ⊗≫
        X ◁ ((X ⊗ X) ◁ (μ[X] ▷ X) ≫ (β_ X X).hom ▷ (X ⊗ X)) ⊗≫
        ((X ⊗ X) ◁ 𝒮[X] ≫ μ[X] ▷ X) ▷ (X ⊗ X) ⊗≫ μ[X] ▷ (X ⊗ X) ⊗≫ X ◁ a := by
        rw [BraidedCategory.braiding_naturality_left, hβ]
        monoidal
    _ = 𝟙 _ ⊗≫ w ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).hom ▷ X ⊗≫
        X ◁ (w ▷ X ≫ (β_ (X ⊗ X) X).hom) ▷ (X ⊗ X) ⊗≫ (X ⊗ X) ◁ (X ◁ (μ[X] ▷ X)) ⊗≫
        ((X ⊗ X) ◁ 𝒮[X] ≫ μ[X] ▷ X) ▷ (X ⊗ X) ⊗≫ μ[X] ▷ (X ⊗ X) ⊗≫ X ◁ a := by
        rw [← whisker_exchange w (β_ X X).hom, whisker_exchange (β_ X X).hom (μ[X] ▷ X), hβ]
        monoidal
    _ = 𝟙 _ ⊗≫ w ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).hom ▷ X ⊗≫ (X ⊗ X) ◁ (w ▷ (X ⊗ X)) ⊗≫
        (X ⊗ X) ◁ (X ◁ (μ[X] ▷ X) ≫ 𝒮[X] ▷ (X ⊗ X)) ⊗≫
        ((μ[X] ▷ X ≫ μ[X]) ▷ (X ⊗ X) ≫ X ◁ a) := by
        rw [BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left]
        monoidal
    _ = (λ_ (X ⊗ X)).inv ≫ w ▷ (X ⊗ X) ≫ tensorμ X X X X ≫
        (𝟙 _ ⊗≫ (X ⊗ X) ◁ antipodeAct a w ⊗≫ (μ[X] ▷ X ≫ μ[X]) ▷ X) := by
        rw [← whisker_exchange (μ[X] ▷ X ≫ μ[X]) a, whisker_exchange 𝒮[X] (μ[X] ▷ X)]
        simp only [antipodeAct, ((Iso.inv_comp_eq _).2 ha).symm, tensorμ]
        monoidal
    _ = _ := by simp only [← mul_act_midAct, overAct, Category.assoc]

end

/-- The inverse crossing of a BP Hopf algebra is the crossing, followed by the adjoint action of
the two parts of the copairing. -/
theorem braiding_inv_eq_copairing_adjointAction (H : BPHopfObj X) : letI := H.hopf
    (β_ X X).inv = (β_ X X).hom ≫ (λ_ (X ⊗ X)).inv ≫ H.copairing ▷ (X ⊗ X) ≫
      tensorμ X X X X ≫ (adjointAction X ⊗ₘ adjointAction X) := by
  let := H.hopf
  have e : adjointAction X = (integrals H).adOp := by
    rw [adOp_eq, adjointAction, tensorHom_def', Category.assoc, MonObj.mul_assoc]
    monoidal
  have h := adjointAction_act (integrals H).mul_adOp (copairing_comul' H)
  rw [← e] at h
  rw [h, ← cancel_epi (β_ X X).hom, Iso.hom_inv_id, e, ← Category.assoc, ← Category.assoc,
    doubleCrossing_overAct, midAct_midAct_antipode (integrals H).mul_adOp (integrals H).one_adOp
      (copairing_comul' H) (copairing_counit_left H)]

end HandleCalculus.BP
