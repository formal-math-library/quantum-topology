/-
The crossing of a BP Hopf algebra through the adjoint action.
-/
import Canon.Lemmas.HandleCalculus.BPHopf.Copairing
import Canon.Lemmas.HandleCalculus.BPHopf.OppositeAdjoint

/-!
# The crossing through the adjoint action

Axiom `(r9)` factors the crossing as an insertion of the copairing that multiplies on the right
and acts adjointly, the inverse crossing, and an insertion of the antipode of the copairing from
the left.  The last insertion is undone by the reversed copairing, so the double crossing turns
one of the two insertions of the copairing into the other.

## Main definitions

* `HandleCalculus.BP.overAct`, `underAct`, `midAct`: a pair of elements acting on two objects.

## Main results

* `HandleCalculus.BP.midAct_underAct`: `(r9)` in this form.
* `HandleCalculus.BP.doubleCrossing_overAct`: the effect of the double crossing.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.BP

open CategoryTheory.BPHopfObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}

section

variable [MonObj X] (a : X ⊗ X ⟶ X) (u : 𝟙_ C ⟶ X ⊗ X)

/-- The first element multiplies on the left, the second passes over the first object and acts on
the second. -/
def overAct : X ⊗ X ⟶ X ⊗ X :=
  (λ_ (X ⊗ X)).inv ≫ u ▷ (X ⊗ X) ≫ tensorμ X X X X ≫ (μ[X] ⊗ₘ a)

/-- The first element acts on the first object, the second passes under it and multiplies the
second from the left. -/
def underAct : X ⊗ X ⟶ X ⊗ X :=
  (λ_ (X ⊗ X)).inv ≫ u ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).inv ▷ X ⊗≫ (a ⊗ₘ μ[X])

/-- The first element multiplies the first object from the right, the second acts on the second. -/
def midAct : X ⊗ X ⟶ X ⊗ X :=
  insertCopairing u ≫ (μ[X] ⊗ₘ a)

/-- A crossing carries the under insertion to the over insertion of the crossed pair. -/
theorem underAct_braiding :
    underAct a u ≫ (β_ X X).hom = (β_ X X).hom ≫ overAct a (u ≫ (β_ X X).hom) := by
  calc _ = 𝟙 _ ⊗≫ u ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).inv ▷ X ⊗≫
        ((β_ (X ⊗ X) (X ⊗ X)).hom ≫ (μ[X] ⊗ₘ a)) := by
        rw [← BraidedCategory.braiding_naturality]
        simp only [underAct]
        monoidal
    _ = 𝟙 _ ⊗≫ u ▷ (X ⊗ X) ⊗≫ X ◁ ((β_ X X).inv ≫ (β_ X X).hom) ▷ X ⊗≫
        ((X ⊗ X) ◁ (β_ X X).hom ≫ (β_ X X).hom ▷ (X ⊗ X)) ⊗≫
        X ◁ (β_ X X).hom ▷ X ⊗≫ (μ[X] ⊗ₘ a) := by
        rw [BraidedCategory.braiding_tensor_left_hom,
          BraidedCategory.braiding_tensor_right_hom]
        monoidal
    _ = 𝟙 _ ⊗≫ (u ≫ (β_ X X).hom) ▷ (X ⊗ X) ⊗≫ ((X ⊗ X) ◁ (β_ X X).hom) ⊗≫
        X ◁ (β_ X X).hom ▷ X ⊗≫ (μ[X] ⊗ₘ a) := by
        rw [Iso.inv_hom_id, whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ ((𝟙_ C) ◁ (β_ X X).hom ≫ (u ≫ (β_ X X).hom) ▷ (X ⊗ X)) ⊗≫
        X ◁ (β_ X X).hom ▷ X ⊗≫ (μ[X] ⊗ₘ a) := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        simp only [overAct, tensorμ]
        monoidal

/-- Two under insertions act as the product, the inner pair passing under. -/
theorem underAct_underAct (ha : μ[X] ▷ X ≫ a = (α_ X X X).hom ≫ X ◁ a ≫ a)
    (f g : 𝟙_ C ⟶ X ⊗ X) :
    underAct a g ≫ underAct a f =
      underAct a ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ⊗≫ X ◁ (β_ X X).inv ▷ X ⊗≫ (μ[X] ⊗ₘ μ[X])) := by
  have n := BraidedCategory.braiding_inv_naturality_left (f := a) X
  have k : (β_ X (X ⊗ X)).inv = 𝟙 _ ⊗≫ X ◁ (β_ X X).inv ⊗≫ (β_ X X).inv ▷ X ⊗≫ 𝟙 _ := by
    rw [BraidedCategory.braiding_tensor_right_inv]; monoidal
  have m : X ◁ μ[X] ≫ μ[X] = (α_ X X X).inv ≫ μ[X] ▷ X ≫ μ[X] := by simp
  calc _ = 𝟙 _ ⊗≫ g ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).inv ▷ X ⊗≫
        ((a ⊗ₘ μ[X]) ≫ (λ_ (X ⊗ X)).inv ≫ f ▷ (X ⊗ X)) ⊗≫
        X ◁ (β_ X X).inv ▷ X ⊗≫ (a ⊗ₘ μ[X]) := by
        simp only [underAct]
        monoidal
    _ = 𝟙 _ ⊗≫ g ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).inv ▷ X ⊗≫
        ((𝟙_ C) ◁ (a ⊗ₘ μ[X]) ≫ f ▷ (X ⊗ X)) ⊗≫
        X ◁ (β_ X X).inv ▷ X ⊗≫ (a ⊗ₘ μ[X]) := by monoidal
    _ = 𝟙 _ ⊗≫ g ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).inv ▷ X ⊗≫ f ▷ ((X ⊗ X) ⊗ (X ⊗ X)) ⊗≫
        X ◁ (X ◁ a ≫ (β_ X X).inv) ▷ (X ⊗ X) ⊗≫ (X ⊗ X) ◁ (X ◁ μ[X]) ⊗≫ (a ⊗ₘ μ[X]) := by
        rw [whisker_exchange]
        calc _ = 𝟙 _ ⊗≫ g ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).inv ▷ X ⊗≫
              f ▷ ((X ⊗ X) ⊗ (X ⊗ X)) ⊗≫ (X ⊗ X) ◁ (a ▷ (X ⊗ X)) ⊗≫
              X ◁ ((X ⊗ X) ◁ μ[X] ≫ (β_ X X).inv ▷ X) ⊗≫ (a ⊗ₘ μ[X]) := by
              rw [tensorHom_def a μ[X]]
              monoidal
          _ = _ := by
              rw [whisker_exchange]
              monoidal
    _ = 𝟙 _ ⊗≫ g ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).inv ▷ X ⊗≫ f ▷ ((X ⊗ X) ⊗ (X ⊗ X)) ⊗≫
        X ◁ (β_ X X).inv ▷ (X ⊗ (X ⊗ X)) ⊗≫ X ◁ X ◁ (β_ X X).inv ▷ (X ⊗ X) ⊗≫
        X ◁ a ▷ (X ⊗ X ⊗ X) ⊗≫ (X ⊗ X) ◁ (X ◁ μ[X]) ⊗≫ (a ⊗ₘ μ[X]) := by
        rw [BraidedCategory.braiding_inv_naturality_right,
          BraidedCategory.braiding_tensor_left_inv]
        monoidal
    _ = 𝟙 _ ⊗≫ (g ≫ (λ_ _).inv ≫ f ▷ (X ⊗ X)) ▷ (X ⊗ X) ⊗≫
        X ◁ ((X ⊗ X) ◁ (β_ X X).inv ≫ (β_ X X).inv ▷ (X ⊗ X)) ▷ X ⊗≫
        X ◁ X ◁ (β_ X X).inv ▷ (X ⊗ X) ⊗≫ X ◁ a ▷ (X ⊗ X ⊗ X) ⊗≫
        (X ⊗ X) ◁ (X ◁ μ[X]) ⊗≫ (a ⊗ₘ μ[X]) := by
        symm
        calc _ = 𝟙 _ ⊗≫ g ▷ (X ⊗ X) ⊗≫ (f ▷ ((X ⊗ X) ⊗ (X ⊗ X)) ≫
              (X ⊗ X) ◁ (𝟙 _ ⊗≫ X ◁ (β_ X X).inv ▷ X ⊗≫ 𝟙 ((X ⊗ X) ⊗ (X ⊗ X)))) ⊗≫
              X ◁ (β_ X X).inv ▷ (X ⊗ (X ⊗ X)) ⊗≫ X ◁ X ◁ (β_ X X).inv ▷ (X ⊗ X) ⊗≫
              X ◁ a ▷ (X ⊗ X ⊗ X) ⊗≫ (X ⊗ X) ◁ (X ◁ μ[X]) ⊗≫ (a ⊗ₘ μ[X]) := by monoidal
          _ = _ := by
              rw [← whisker_exchange]
              monoidal
    _ = _ := by
        symm
        calc underAct a ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ⊗≫ X ◁ (β_ X X).inv ▷ X ⊗≫
              (μ[X] ⊗ₘ μ[X]))
          _ = 𝟙 _ ⊗≫ ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g)) ▷ (X ⊗ X) ⊗≫
              X ◁ (β_ X X).inv ▷ (X ⊗ (X ⊗ X)) ⊗≫ μ[X] ▷ ((X ⊗ X) ⊗ (X ⊗ X)) ⊗≫
              X ◁ (μ[X] ▷ X ≫ (β_ X X).inv) ▷ X ⊗≫ (a ⊗ₘ μ[X]) := by
              simp only [underAct, tensorHom_def μ[X] μ[X]]
              monoidal
          _ = 𝟙 _ ⊗≫ ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g)) ▷ (X ⊗ X) ⊗≫
              X ◁ (β_ X X).inv ▷ (X ⊗ (X ⊗ X)) ⊗≫
              (μ[X] ▷ (((X ⊗ X) ⊗ X) ⊗ X) ≫
                X ◁ (𝟙 _ ⊗≫ X ◁ (β_ X X).inv ⊗≫ (β_ X X).inv ▷ X ⊗≫ X ◁ μ[X]) ▷ X) ⊗≫
              (a ▷ (X ⊗ X) ≫ X ◁ μ[X]) := by
              rw [BraidedCategory.braiding_inv_naturality_left, k, tensorHom_def a μ[X]]
              monoidal
          _ = 𝟙 _ ⊗≫ ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g)) ▷ (X ⊗ X) ⊗≫
              X ◁ (β_ X X).inv ▷ (X ⊗ (X ⊗ X)) ⊗≫
              (X ⊗ X) ◁ (X ◁ (β_ X X).inv ⊗≫ (β_ X X).inv ▷ X) ▷ X ⊗≫
              (X ⊗ X) ◁ (X ◁ μ[X] ▷ X) ⊗≫
              ((μ[X] ▷ X ≫ a) ▷ (X ⊗ X) ≫ X ◁ μ[X]) := by
              rw [← whisker_exchange]
              monoidal
          _ = 𝟙 _ ⊗≫ ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g)) ▷ (X ⊗ X) ⊗≫
              X ◁ (β_ X X).inv ▷ (X ⊗ (X ⊗ X)) ⊗≫
              (X ⊗ X) ◁ (X ◁ (β_ X X).inv ⊗≫ (β_ X X).inv ▷ X) ▷ X ⊗≫
              (X ⊗ X) ◁ (X ◁ μ[X] ▷ X) ⊗≫
              X ◁ (a ▷ (X ⊗ X) ≫ X ◁ μ[X]) ⊗≫ a ▷ X := by
              rw [ha]
              simp only [comp_whiskerRight, Category.assoc]
              conv_lhs => rw [← whisker_exchange a μ[X]]
              monoidal
          _ = 𝟙 _ ⊗≫ ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g)) ▷ (X ⊗ X) ⊗≫
              X ◁ (β_ X X).inv ▷ (X ⊗ (X ⊗ X)) ⊗≫
              (X ⊗ X) ◁ (X ◁ (β_ X X).inv ⊗≫ (β_ X X).inv ▷ X) ▷ X ⊗≫
              X ◁ ((X ⊗ X) ◁ (μ[X] ▷ X ≫ μ[X]) ≫ a ▷ X) ⊗≫ a ▷ X := by
              rw [← whisker_exchange a μ[X]]
              monoidal
          _ = _ := by
              rw [whisker_exchange a (μ[X] ▷ X ≫ μ[X]),
                whisker_exchange (β_ X X).inv (β_ X X).inv, MonObj.mul_assoc, tensorHom_def' f g,
                tensorHom_def' a μ[X]]
              monoidal

end

variable (H : BPHopfObj X)

/-- The reversed copairing times the antipode of the copairing on the left leg is the unit. -/
theorem reversed_mul_antipode : letI := H.hopf
    (λ_ (𝟙_ C)).inv ≫ ((H.copairing ≫ (𝒮[X] ⊗ₘ 𝒮[X])) ⊗ₘ (H.copairing ≫ 𝒮[X] ▷ X)) ⊗≫
        X ◁ (β_ X X).inv ▷ X ⊗≫ (μ[X] ⊗ₘ μ[X]) =
      (λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[X]) := by
  let := H.hopf
  set w := H.copairing with hw
  have hs : (𝒮[X] ⊗ₘ 𝒮[X]) ≫ μ[X] = (β_ X X).inv ≫ μ[X] ≫ 𝒮[X] := by
    rw [HopfObj.mul_antipode, BraidedCategory.braiding_naturality_assoc, Iso.inv_hom_id_assoc]
  have hl : w ≫ insertCopairing w ≫ (μ[X] ⊗ₘ (𝒮[X] ▷ X ≫ μ[X])) =
      (λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[X]) := by
    have h := congrArg (· ≫ X ◁ (𝒮[X] ▷ X ≫ μ[X])) H.copairing_comul
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← hw] at h
    rw [HopfObj.antipode_left, MonoidalCategory.whiskerLeft_comp] at h
    rw [tensorHom_def]
    refine h.symm.trans ?_
    calc w ≫ X ◁ ε[X] ≫ X ◁ η[X]
      _ = (w ≫ X ◁ ε[X] ≫ (ρ_ X).hom) ≫ (ρ_ X).inv ≫ X ◁ η[X] := by simp
      _ = _ := by
          rw [copairing_counit_right, tensorHom_def]
          monoidal
  have hn : (λ_ X).inv ≫ w ▷ X ≫ (β_ X (X ⊗ X)).inv = (ρ_ X).inv ≫ X ◁ w := by
    rw [BraidedCategory.braiding_inv_naturality_left, braiding_inv_tensorUnit_right]
    simp
  have mid : ∀ a b c d : X ⟶ X,
      ((a ⊗ₘ b) ⊗ₘ (c ⊗ₘ d)) ≫ (α_ X X (X ⊗ X)).hom ≫ X ◁ (α_ X X X).inv ≫
          X ◁ (β_ X X).inv ▷ X ≫ X ◁ (α_ X X X).hom ≫ (α_ X X (X ⊗ X)).inv =
        ((α_ X X (X ⊗ X)).hom ≫ X ◁ (α_ X X X).inv ≫ X ◁ (β_ X X).inv ▷ X ≫
          X ◁ (α_ X X X).hom ≫ (α_ X X (X ⊗ X)).inv) ≫ ((a ⊗ₘ c) ⊗ₘ (b ⊗ₘ d)) := by
    intro a b c d
    simp only [← id_tensorHom, ← tensorHom_id, Category.assoc]
    rw [associator_naturality_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id,
      associator_inv_naturality, tensorHom_comp_tensorHom_assoc, Category.comp_id,
      Category.assoc, tensorHom_comp_tensorHom, Category.comp_id,
      BraidedCategory.braiding_inv_naturality, ← associator_inv_naturality]
    simp only [tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id,
      Category.assoc, ← associator_naturality]
  calc _ = 𝟙 _ ⊗≫ (w ⊗ₘ w) ⊗≫ (((𝒮[X] ⊗ₘ 𝒮[X]) ⊗ₘ (𝒮[X] ⊗ₘ 𝟙 X)) ≫
        (α_ X X (X ⊗ X)).hom ≫ X ◁ (α_ X X X).inv ≫ X ◁ (β_ X X).inv ▷ X ≫
          X ◁ (α_ X X X).hom ≫ (α_ X X (X ⊗ X)).inv) ⊗≫ (μ[X] ⊗ₘ μ[X]) := by
        rw [← tensorHom_comp_tensorHom, tensorHom_id 𝒮[X] X]
        monoidal
    _ = 𝟙 _ ⊗≫ (w ⊗ₘ w) ⊗≫ X ◁ (β_ X X).inv ▷ X ⊗≫
        (((𝒮[X] ⊗ₘ 𝒮[X]) ≫ μ[X]) ⊗ₘ (𝒮[X] ▷ X ≫ μ[X])) := by
        rw [mid, ← tensorHom_comp_tensorHom, tensorHom_id 𝒮[X] X]
        monoidal
    _ = 𝟙 _ ⊗≫ w ⊗≫ ((λ_ X).inv ≫ w ▷ X ≫ (β_ X (X ⊗ X)).inv) ▷ X ⊗≫
        ((μ[X] ≫ 𝒮[X]) ⊗ₘ (𝒮[X] ▷ X ≫ μ[X])) := by
        rw [hs, tensorHom_def' w w, BraidedCategory.braiding_tensor_right_inv,
          ← Category.id_comp (𝒮[X] ▷ X ≫ μ[X]), ← tensorHom_comp_tensorHom]
        monoidal
    _ = (w ≫ insertCopairing w ≫ (μ[X] ⊗ₘ (𝒮[X] ▷ X ≫ μ[X]))) ≫ 𝒮[X] ▷ X := by
        rw [hn, ← Category.comp_id (𝒮[X] ▷ X ≫ μ[X]), ← tensorHom_comp_tensorHom,
          tensorHom_id, Category.comp_id, insertCopairing]
        monoidal
    _ = _ := by
        rw [hl, Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id,
          HopfObj.one_antipode]

omit [BraidedCategory C] in
/-- Morphisms on the two factors pass the insertion of a pair between them. -/
theorem tensorHom_insertCopairing {A B : C} (f : A ⟶ X) (g : B ⟶ X) (u : 𝟙_ C ⟶ X ⊗ X) :
    (f ⊗ₘ g) ≫ insertCopairing u = ((ρ_ A).inv ≫ A ◁ u ≫ (α_ A X X).inv) ▷ B ≫
      (α_ (A ⊗ X) X B).hom ≫ (f ▷ X ⊗ₘ X ◁ g) := by
  calc _ = 𝟙 _ ⊗≫ f ▷ B ⊗≫ (X ◁ g ≫ ((ρ_ X).inv ≫ X ◁ u ≫ (α_ X X X).inv) ▷ X) ⊗≫ 𝟙 _ := by
        simp only [insertCopairing, tensorHom_def f g]
        monoidal
    _ = 𝟙 _ ⊗≫ (f ▷ (𝟙_ C) ≫ X ◁ u) ▷ B ⊗≫ (X ⊗ X) ◁ (X ◁ g) := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [← whisker_exchange, tensorHom_def (f ▷ X) (X ◁ g)]
        monoidal

section

variable [MonObj X]

omit [BraidedCategory C] in
/-- The monodromy commutes with products from the outside. -/
theorem mul_monodromy (u : 𝟙_ C ⟶ X ⊗ X) :
    (μ[X] ⊗ₘ μ[X]) ≫ monodromy u = (α_ X X (X ⊗ X)).hom ≫ X ◁ ((α_ X X X).inv ≫
      monodromy u ▷ X ≫ (α_ X X X).hom) ≫ (α_ X X (X ⊗ X)).inv ≫ (μ[X] ⊗ₘ μ[X]) := by
  calc _ = 𝟙 _ ⊗≫ μ[X] ▷ (X ⊗ X) ⊗≫
        (X ◁ μ[X] ≫ ((ρ_ X).inv ≫ X ◁ u ≫ (α_ X X X).inv) ▷ X) ⊗≫ (μ[X] ⊗ₘ μ[X]) := by
        simp only [monodromy, insertCopairing, tensorHom_def μ[X] μ[X]]
        monoidal
    _ = 𝟙 _ ⊗≫ (μ[X] ▷ (X ⊗ X) ≫ ((ρ_ X).inv ≫ X ◁ u ≫ (α_ X X X).inv) ▷ (X ⊗ X)) ⊗≫
        (X ⊗ X) ◁ (X ◁ μ[X]) ⊗≫ (μ[X] ⊗ₘ μ[X]) := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ ((ρ_ (X ⊗ X)).inv ≫ ((X ⊗ X) ◁ u ≫ μ[X] ▷ (X ⊗ X))) ▷ (X ⊗ X) ⊗≫
        (X ⊗ X) ◁ (X ◁ μ[X]) ⊗≫ (μ[X] ⊗ₘ μ[X]) := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ ((X ⊗ X) ◁ u) ▷ (X ⊗ X) ⊗≫
        (μ[X] ▷ ((X ⊗ X) ⊗ (X ⊗ X)) ≫ X ◁ ((X ⊗ X) ◁ μ[X])) ⊗≫
        (μ[X] ▷ (X ⊗ X) ≫ X ◁ μ[X]) := by
        rw [tensorHom_def μ[X] μ[X]]
        monoidal
    _ = 𝟙 _ ⊗≫ ((X ⊗ X) ◁ u) ▷ (X ⊗ X) ⊗≫ ((μ[X] ▷ X ≫ μ[X]) ▷ (X ⊗ (X ⊗ X))) ⊗≫
        X ◁ (X ◁ μ[X] ≫ μ[X]) := by
        calc _ = 𝟙 _ ⊗≫ ((X ⊗ X) ◁ u) ▷ (X ⊗ X) ⊗≫ μ[X] ▷ ((X ⊗ X) ⊗ (X ⊗ X)) ⊗≫
              ((X ⊗ X) ◁ (X ◁ μ[X]) ≫ μ[X] ▷ (X ⊗ X)) ⊗≫ X ◁ μ[X] := by monoidal
          _ = _ := by
              rw [whisker_exchange]
              monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (X ◁ u ▷ (X ⊗ X)) ⊗≫
        ((X ◁ μ[X] ≫ μ[X]) ▷ (X ⊗ (X ⊗ X))) ⊗≫ X ◁ (μ[X] ▷ X ≫ μ[X]) := by
        rw [MonObj.mul_assoc]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (X ◁ u ▷ (X ⊗ X)) ⊗≫ X ◁ μ[X] ▷ (X ⊗ (X ⊗ X)) ⊗≫
        (μ[X] ▷ ((X ⊗ X) ⊗ X) ≫ X ◁ (μ[X] ▷ X)) ⊗≫ X ◁ μ[X] := by monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp only [monodromy, insertCopairing, tensorHom_def μ[X] μ[X]]
        monoidal

/-- A pair inserted from the left, its second element passing under. -/
def leftPair (u : 𝟙_ C ⟶ X ⊗ X) (S : X ⟶ X) : X ⊗ X ⟶ X ⊗ X :=
  (λ_ (X ⊗ X)).inv ≫ u ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).inv ▷ X ⊗≫ ((S ▷ X ≫ μ[X]) ⊗ₘ μ[X])

/-- The inverse crossing followed by a pair inserted from the right. -/
def rightPair (u : 𝟙_ C ⟶ X ⊗ X) (S : X ⟶ X) : X ⊗ X ⟶ X ⊗ X :=
  (ρ_ (X ⊗ X)).inv ≫ (X ⊗ X) ◁ u ⊗≫ X ◁ μ[X] ▷ X ⊗≫ (β_ X X).inv ▷ X ⊗≫
    X ◁ (X ◁ S ≫ μ[X])

/-- The composite of the last axiom, its two monodromies split off. -/
theorem braidingComposite_split (u : 𝟙_ C ⟶ X ⊗ X) (S : X ⟶ X) :
    braidingComposite S u = monodromy u ≫ (rightPair u S ≫ leftPair u S) ≫ monodromy u := by
  have m : X ◁ μ[X] ≫ μ[X] = (α_ X X X).inv ≫ μ[X] ▷ X ≫ μ[X] := by simp
  have k : (β_ X (X ⊗ X)).inv = 𝟙 _ ⊗≫ X ◁ (β_ X X).inv ⊗≫ (β_ X X).inv ▷ X ⊗≫ 𝟙 _ := by
    rw [BraidedCategory.braiding_tensor_right_inv]; monoidal
  have e : (leftCoaction u ⊗ₘ rightCoaction u) = 𝟙 _ ⊗≫ u ▷ (X ⊗ X) ⊗≫
      ((X ⊗ X) ⊗ (X ⊗ X)) ◁ u ⊗≫ X ◁ (μ[X] ⊗ₘ μ[X]) ▷ X ⊗≫ 𝟙 _ := by
    have e₁ : leftCoaction u = ((λ_ X).inv ≫ u ▷ X ≫ (α_ X X X).hom) ≫ X ◁ μ[X] := by
      simp [leftCoaction]
    have e₂ : rightCoaction u = ((ρ_ X).inv ≫ X ◁ u ≫ (α_ X X X).inv) ≫ μ[X] ▷ X := by
      simp [rightCoaction]
    rw [e₁, e₂, ← tensorHom_comp_tensorHom]
    simp only [tensorHom_def]
    monoidal
  have hin : (leftCoaction u ⊗ₘ rightCoaction u) ⊗≫ X ◁ monodromy u ▷ X =
      monodromy u ≫ (leftCoaction u ⊗ₘ rightCoaction u) ⊗≫ 𝟙 _ := by
    calc _ = 𝟙 _ ⊗≫ u ▷ (X ⊗ X) ⊗≫ ((X ⊗ X) ⊗ (X ⊗ X)) ◁ u ⊗≫
          X ◁ ((μ[X] ⊗ₘ μ[X]) ≫ monodromy u) ▷ X ⊗≫ 𝟙 _ := by
          rw [e]
          monoidal
      _ = 𝟙 _ ⊗≫ u ▷ (X ⊗ X) ⊗≫ (((X ⊗ X) ⊗ (X ⊗ X)) ◁ u ≫
          ((X ⊗ X) ◁ monodromy u) ▷ (X ⊗ X)) ⊗≫ X ◁ (μ[X] ⊗ₘ μ[X]) ▷ X ⊗≫ 𝟙 _ := by
          rw [mul_monodromy]
          monoidal
      _ = 𝟙 _ ⊗≫ (u ▷ (X ⊗ X) ≫ (X ⊗ X) ◁ monodromy u) ⊗≫
          ((X ⊗ X) ⊗ (X ⊗ X)) ◁ u ⊗≫ X ◁ (μ[X] ⊗ₘ μ[X]) ▷ X ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
          monoidal
      _ = _ := by
          rw [← whisker_exchange, e]
          monoidal
  have hmid : (leftCoaction u ⊗ₘ rightCoaction u) ⊗≫ S ▷ ((X ⊗ X) ⊗ X) ⊗≫
      X ◁ (β_ X X).inv ▷ X ⊗≫ (X ⊗ (X ⊗ X)) ◁ S ⊗≫ (μ[X] ⊗ₘ μ[X]) =
        rightPair u S ≫ leftPair u S := by
    calc _ = 𝟙 _ ⊗≫ u ▷ (X ⊗ X) ⊗≫ ((X ⊗ X) ⊗ (X ⊗ X)) ◁ u ⊗≫
          X ◁ (X ◁ (X ◁ μ[X])) ▷ X ⊗≫ ((X ◁ μ[X]) ▷ (X ⊗ X) ≫ S ▷ X ▷ (X ⊗ X)) ⊗≫
          X ◁ (β_ X X).inv ▷ X ⊗≫ (X ⊗ (X ⊗ X)) ◁ S ⊗≫ (μ[X] ⊗ₘ μ[X]) := by
          rw [e, tensorHom_def' μ[X] μ[X]]
          monoidal
      _ = 𝟙 _ ⊗≫ u ▷ (X ⊗ X) ⊗≫ ((X ⊗ X) ⊗ (X ⊗ X)) ◁ u ⊗≫
          X ◁ (X ◁ (X ◁ μ[X])) ▷ X ⊗≫ (S ▷ ((X ⊗ X) ⊗ (X ⊗ X))) ⊗≫
          X ◁ (μ[X] ▷ X ≫ (β_ X X).inv) ▷ X ⊗≫ (X ⊗ (X ⊗ X)) ◁ S ⊗≫ (μ[X] ⊗ₘ μ[X]) := by
          rw [← comp_whiskerRight, whisker_exchange]
          monoidal
      _ = 𝟙 _ ⊗≫ u ▷ (X ⊗ X) ⊗≫ ((X ⊗ X) ⊗ (X ⊗ X)) ◁ u ⊗≫
          X ◁ (X ◁ (X ◁ μ[X])) ▷ X ⊗≫
          (S ▷ (((X ⊗ X) ⊗ X) ⊗ X) ≫ X ◁ ((β_ X (X ⊗ X)).inv ▷ X)) ⊗≫
          (X ⊗ X) ◁ (μ[X] ▷ X ≫ X ◁ S) ⊗≫ (μ[X] ▷ (X ⊗ X) ≫ X ◁ μ[X]) := by
          rw [BraidedCategory.braiding_inv_naturality_left, tensorHom_def μ[X] μ[X]]
          monoidal
      _ = 𝟙 _ ⊗≫ u ▷ (X ⊗ X) ⊗≫ ((X ⊗ X) ⊗ (X ⊗ X)) ◁ u ⊗≫
          X ◁ (X ◁ (X ◁ μ[X])) ▷ X ⊗≫ X ◁ ((β_ X (X ⊗ X)).inv ▷ X) ⊗≫
          S ▷ (X ⊗ (X ⊗ X) ⊗ X) ⊗≫ (X ⊗ X ⊗ X ⊗ X) ◁ S ⊗≫
          ((X ⊗ X) ◁ (μ[X] ▷ X) ≫ μ[X] ▷ (X ⊗ X)) ⊗≫ X ◁ μ[X] := by
          rw [← whisker_exchange, ← whisker_exchange μ[X] S]
          monoidal
      _ = 𝟙 _ ⊗≫ u ▷ (X ⊗ X) ⊗≫ ((X ⊗ X) ⊗ (X ⊗ X)) ◁ u ⊗≫
          X ◁ (X ◁ (X ◁ μ[X])) ▷ X ⊗≫ X ◁ (X ◁ (β_ X X).inv) ▷ X ⊗≫
          X ◁ ((β_ X X).inv ▷ (X ⊗ X) ≫ (X ⊗ X) ◁ (X ◁ S ≫ μ[X])) ⊗≫
          (S ▷ X ≫ μ[X]) ▷ (X ⊗ X) ⊗≫ X ◁ μ[X] := by
          calc _ = 𝟙 _ ⊗≫ u ▷ (X ⊗ X) ⊗≫ ((X ⊗ X) ⊗ (X ⊗ X)) ◁ u ⊗≫
                X ◁ (X ◁ (X ◁ μ[X])) ▷ X ⊗≫ X ◁ ((β_ X (X ⊗ X)).inv ▷ X) ⊗≫
                S ▷ (X ⊗ (X ⊗ X) ⊗ X) ⊗≫ (X ⊗ X ⊗ X ⊗ X) ◁ S ⊗≫
                μ[X] ▷ ((X ⊗ X) ⊗ X) ⊗≫ X ◁ (μ[X] ▷ X ≫ μ[X]) := by
                rw [whisker_exchange μ[X] (μ[X] ▷ X)]
                monoidal
            _ = _ := ?_
          rw [MonObj.mul_assoc, k]
          calc _ = 𝟙 _ ⊗≫ u ▷ (X ⊗ X) ⊗≫ ((X ⊗ X) ⊗ (X ⊗ X)) ◁ u ⊗≫
                X ◁ (X ◁ (X ◁ μ[X])) ▷ X ⊗≫ X ◁ (X ◁ (β_ X X).inv) ▷ X ⊗≫
                X ◁ (β_ X X).inv ▷ (X ⊗ X) ⊗≫ (S ▷ X) ▷ (X ⊗ (X ⊗ X)) ⊗≫
                ((X ⊗ X) ◁ (X ◁ (X ◁ S)) ≫ μ[X] ▷ (X ⊗ (X ⊗ X))) ⊗≫
                X ◁ (X ◁ μ[X] ≫ μ[X]) := by monoidal
            _ = 𝟙 _ ⊗≫ u ▷ (X ⊗ X) ⊗≫ ((X ⊗ X) ⊗ (X ⊗ X)) ◁ u ⊗≫
                X ◁ (X ◁ (X ◁ μ[X])) ▷ X ⊗≫ X ◁ (X ◁ (β_ X X).inv) ▷ X ⊗≫
                X ◁ (β_ X X).inv ▷ (X ⊗ X) ⊗≫
                ((S ▷ X ≫ μ[X]) ▷ (X ⊗ (X ⊗ X)) ≫ X ◁ (X ◁ (X ◁ S ≫ μ[X]))) ⊗≫
                X ◁ μ[X] := by
                rw [whisker_exchange]
                monoidal
            _ = _ := by
                rw [← whisker_exchange]
                monoidal
      _ = _ := by
          rw [← whisker_exchange]
          symm
          calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ rightPair u S ≫ u ▷ (X ⊗ X)) ⊗≫ X ◁ (β_ X X).inv ▷ X ⊗≫
                ((S ▷ X ≫ μ[X]) ⊗ₘ μ[X]) := by
                simp only [leftPair]
                monoidal
            _ = _ := by
                rw [whisker_exchange, tensorHom_def]
                simp only [rightPair]
                monoidal
  calc braidingComposite S u
    _ = (leftCoaction u ⊗ₘ rightCoaction u) ⊗≫ (S ▷ ((X ⊗ X) ⊗ X) ≫
        X ◁ (monodromy u ▷ X)) ⊗≫ X ◁ (β_ X X).inv ▷ X ⊗≫
        X ◁ (monodromy u ▷ X ≫ (X ⊗ X) ◁ S) ⊗≫ (μ[X] ⊗ₘ μ[X]) := by
        simp only [braidingComposite, tensorHom_def S, tensorHom_def _ S]
        monoidal
    _ = ((leftCoaction u ⊗ₘ rightCoaction u) ⊗≫ X ◁ monodromy u ▷ X) ⊗≫
        S ▷ ((X ⊗ X) ⊗ X) ⊗≫ X ◁ (β_ X X).inv ▷ X ⊗≫ (X ⊗ (X ⊗ X)) ◁ S ⊗≫
        ((α_ X X (X ⊗ X)).hom ≫ X ◁ ((α_ X X X).inv ≫ monodromy u ▷ X ≫ (α_ X X X).hom) ≫
          (α_ X X (X ⊗ X)).inv ≫ (μ[X] ⊗ₘ μ[X])) := by
        rw [← whisker_exchange, ← whisker_exchange (monodromy u) S]
        monoidal
    _ = monodromy u ≫ ((leftCoaction u ⊗ₘ rightCoaction u) ⊗≫ S ▷ ((X ⊗ X) ⊗ X) ⊗≫
        X ◁ (β_ X X).inv ▷ X ⊗≫ (X ⊗ (X ⊗ X)) ◁ S ⊗≫ (μ[X] ⊗ₘ μ[X])) ≫ monodromy u := by
        rw [hin, ← mul_monodromy]
        monoidal
    _ = _ := by rw [hmid]

end

section

variable [HopfObj X] (I : Integrals X) {w : 𝟙_ C ⟶ X ⊗ X}

/-- The middle insertion is the monodromy followed by an insertion on the right. -/
theorem midAct_adOp (hw : w ≫ X ◁ Δ[X] = w ≫ insertCopairing w ≫ μ[X] ▷ (X ⊗ X)) :
    midAct I.adOp w = monodromy w ≫ insertCopairing w ≫ (μ[X] ⊗ₘ I.rightUnder) := by
  calc _ = 𝟙 _ ⊗≫ X ◁ w ▷ X ⊗≫
        (μ[X] ▷ (X ⊗ X) ≫ X ◁ (Δ[X] ▷ X)) ⊗≫ X ◁ X ◁ μ[X] ⊗≫ X ◁ I.rightUnder := by
        simp only [midAct, insertCopairing, Integrals.adOp, tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (w ≫ X ◁ Δ[X]) ▷ X ⊗≫ μ[X] ▷ ((X ⊗ X) ⊗ X) ⊗≫ X ◁ X ◁ μ[X] ⊗≫
        X ◁ I.rightUnder := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (w ≫ insertCopairing w) ▷ X ⊗≫
        (X ◁ μ[X] ≫ μ[X]) ▷ (X ⊗ (X ⊗ X)) ⊗≫ X ◁ X ◁ μ[X] ⊗≫ X ◁ I.rightUnder := by
        rw [hw]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ w ▷ X ⊗≫ ((X ⊗ X) ◁ (w ▷ (X ⊗ X)) ≫ μ[X] ▷ ((X ⊗ X) ⊗ (X ⊗ X))) ⊗≫
        (μ[X] ▷ (X ⊗ (X ⊗ X)) ≫ X ◁ X ◁ μ[X]) ⊗≫ X ◁ I.rightUnder := by
        have m : X ◁ μ[X] ≫ μ[X] = (α_ X X X).inv ≫ μ[X] ▷ X ≫ μ[X] := by simp
        rw [m]
        simp only [insertCopairing]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ w ▷ X ⊗≫ (X ⊗ X) ◁ w ▷ (X ⊗ X) ⊗≫
        ((μ[X] ▷ X ≫ μ[X]) ⊗ₘ (X ◁ μ[X] ≫ I.rightUnder)) := by
        rw [tensorHom_def]
        monoidal
    _ = _ := by
        rw [monodromy, Category.assoc,
          reassoc_of% (tensorHom_insertCopairing μ[X] μ[X] w), tensorHom_comp_tensorHom]
        simp only [insertCopairing, tensorHom_def]
        monoidal

/-- The under insertion precomposed with the antipode is an insertion from the left followed by
the monodromy. -/
theorem underAct_adOp
    (hw : w ≫ Δ[X] ▷ X ≫ (α_ X X X).hom = w ≫ ((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv) ▷ X ≫
      (α_ (X ⊗ X) X X).hom ≫ (α_ X X (X ⊗ X)).hom ≫ X ◁ X ◁ μ[X]) :
    underAct I.adOp (w ≫ 𝒮[X] ▷ X) = leftPair w 𝒮[X] ≫ monodromy w := by
  have m : X ◁ μ[X] ≫ μ[X] = (α_ X X X).inv ≫ μ[X] ▷ X ≫ μ[X] := by simp
  have k : (β_ X (X ⊗ X)).inv = 𝟙 _ ⊗≫ X ◁ (β_ X X).inv ⊗≫ (β_ X X).inv ▷ X ⊗≫ 𝟙 _ := by
    rw [BraidedCategory.braiding_tensor_right_inv]; monoidal
  have hn : (λ_ X).inv ≫ w ▷ X ≫ (β_ X (X ⊗ X)).inv = (ρ_ X).inv ≫ X ◁ w := by
    rw [BraidedCategory.braiding_inv_naturality_left, braiding_inv_tensorUnit_right]
    simp
  calc _ = 𝟙 _ ⊗≫ w ▷ (X ⊗ X) ⊗≫ (𝒮[X] ▷ (X ⊗ X) ≫ X ◁ (β_ X X).inv) ▷ X ⊗≫
        (I.adOp ⊗ₘ μ[X]) := by
        simp only [underAct]
        monoidal
    _ = 𝟙 _ ⊗≫ w ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).inv ▷ X ⊗≫
        (((𝒮[X] ▷ X ≫ I.adOp)) ⊗ₘ μ[X]) := by
        rw [← whisker_exchange, tensorHom_def, tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ w ▷ (X ⊗ X) ⊗≫ (X ◁ ((β_ X X).inv ▷ X) ≫ Δ[X] ▷ ((X ⊗ X) ⊗ X)) ⊗≫
        X ◁ (β_ X X).inv ▷ (X ⊗ X) ⊗≫
        (((𝒮[X] ▷ X ≫ μ[X]) ▷ X ≫ μ[X]) ⊗ₘ μ[X]) := by
        rw [I.antipode_adOp, tensorHom_def, tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ (w ≫ Δ[X] ▷ X ≫ (α_ X X X).hom) ▷ (X ⊗ X) ⊗≫
        X ◁ X ◁ (β_ X X).inv ▷ X ⊗≫ X ◁ (β_ X X).inv ▷ (X ⊗ X) ⊗≫
        (((𝒮[X] ▷ X ≫ μ[X]) ▷ X ≫ μ[X]) ⊗ₘ μ[X]) := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ w ▷ (X ⊗ X) ⊗≫ X ◁ w ▷ (X ⊗ (X ⊗ X)) ⊗≫
        X ◁ X ◁ (μ[X] ▷ X ≫ (β_ X X).inv) ▷ X ⊗≫ X ◁ (β_ X X).inv ▷ (X ⊗ X) ⊗≫
        (((𝒮[X] ▷ X ≫ μ[X]) ▷ X ≫ μ[X]) ⊗ₘ μ[X]) := by
        rw [hw]
        monoidal
    _ = 𝟙 _ ⊗≫ w ▷ (X ⊗ X) ⊗≫ X ◁ w ▷ (X ⊗ (X ⊗ X)) ⊗≫
        (X ⊗ X) ◁ (X ◁ (β_ X X).inv) ▷ X ⊗≫ (X ⊗ X) ◁ (β_ X X).inv ▷ (X ⊗ X) ⊗≫
        X ◁ ((X ⊗ X) ◁ μ[X] ≫ (β_ X X).inv ▷ X) ▷ X ⊗≫
        (((𝒮[X] ▷ X ≫ μ[X]) ▷ X ≫ μ[X]) ⊗ₘ μ[X]) := by
        rw [BraidedCategory.braiding_inv_naturality_left, k]
        monoidal
    _ = 𝟙 _ ⊗≫ w ▷ (X ⊗ X) ⊗≫
        X ◁ (w ▷ (X ⊗ X) ≫ (X ⊗ X) ◁ (β_ X X).inv) ▷ X ⊗≫
        X ◁ (X ◁ (β_ X X).inv ⊗≫ (β_ X X).inv ▷ X) ▷ (X ⊗ X) ⊗≫
        X ◁ (X ◁ (X ◁ μ[X])) ▷ X ⊗≫
        (((𝒮[X] ▷ X ≫ μ[X]) ▷ X ≫ μ[X]) ⊗ₘ μ[X]) := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ w ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).inv ▷ X ⊗≫
        X ◁ ((λ_ X).inv ≫ w ▷ X ≫ (β_ X (X ⊗ X)).inv) ▷ (X ⊗ X) ⊗≫
        X ◁ (X ◁ (X ◁ μ[X])) ▷ X ⊗≫
        (((𝒮[X] ▷ X ≫ μ[X]) ▷ X ≫ μ[X]) ⊗ₘ μ[X]) := by
        rw [← whisker_exchange, k]
        monoidal
    _ = 𝟙 _ ⊗≫ w ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).inv ▷ X ⊗≫ (X ⊗ X) ◁ w ▷ (X ⊗ X) ⊗≫
        (((𝒮[X] ▷ X ≫ μ[X]) ▷ X ≫ μ[X]) ⊗ₘ (X ◁ μ[X] ≫ μ[X])) := by
        rw [hn, m, tensorHom_def', tensorHom_def']
        monoidal
    _ = _ := by
        rw [monodromy, leftPair]
        simp only [Category.assoc]
        rw [← tensorHom_comp_tensorHom]
        symm
        calc _ = 𝟙 _ ⊗≫ w ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).inv ▷ X ⊗≫
              (((𝒮[X] ▷ X ≫ μ[X]) ⊗ₘ μ[X]) ≫ insertCopairing w) ≫ (μ[X] ⊗ₘ μ[X]) := by monoidal
          _ = _ := by
              rw [tensorHom_insertCopairing, Category.assoc, Category.assoc,
                tensorHom_comp_tensorHom]
              simp only [tensorHom_def']
              monoidal

/-- An insertion on the right followed by the inverse crossing. -/
theorem insert_rightUnder_braiding (hw : w ≫ (𝒮[X] ⊗ₘ 𝒮[X]) ≫ (β_ X X).hom = w) :
    insertCopairing w ≫ (μ[X] ⊗ₘ I.rightUnder) ≫ (β_ X X).inv = rightPair w 𝒮[X] := by
  have hT : w ≫ (β_ X X).inv ≫ I.antiInv ▷ X = w ≫ X ◁ 𝒮[X] := by
    nth_rw 1 [← hw]
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← tensorHom_id,
      tensorHom_comp_tensorHom, I.antipode_antiInv, Category.comp_id, id_tensorHom]
  have hn : (λ_ X).inv ≫ w ▷ X = (ρ_ X).inv ≫ X ◁ w ≫ (β_ X (X ⊗ X)).hom := by
    rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
    simp
  calc _ = 𝟙 _ ⊗≫ X ◁ ((λ_ X).inv ≫ w ▷ X) ⊗≫ (X ⊗ X) ◁ (β_ X X).inv ⊗≫
        ((μ[X] ⊗ₘ (X ◁ I.antiInv ≫ μ[X])) ≫ (β_ X X).inv) := by
        simp only [insertCopairing, Integrals.rightUnder, tensorHom_def]
        calc _ = 𝟙 _ ⊗≫ X ◁ w ▷ X ⊗≫ (μ[X] ▷ (X ⊗ X) ≫ X ◁ (β_ X X).inv) ⊗≫
              X ◁ (X ◁ I.antiInv ≫ μ[X]) ≫ (β_ X X).inv := by monoidal
          _ = _ := by
              rw [← whisker_exchange]
              monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ w ⊗≫
        X ◁ ((β_ X X).hom ▷ X) ⊗≫ (β_ (X ⊗ X) (X ⊗ X)).inv ≫
        ((X ◁ I.antiInv ≫ μ[X]) ⊗ₘ μ[X]) := by
        rw [BraidedCategory.braiding_inv_naturality, hn,
          BraidedCategory.braiding_tensor_right_hom]
        calc _ = 𝟙 _ ⊗≫ X ◁ X ◁ w ⊗≫ X ◁ (β_ X X).hom ▷ X ⊗≫
              X ◁ X ◁ ((β_ X X).hom ≫ (β_ X X).inv) ⊗≫ (β_ (X ⊗ X) (X ⊗ X)).inv ≫
              ((X ◁ I.antiInv ≫ μ[X]) ⊗ₘ μ[X]) := by monoidal
          _ = _ := by
              rw [Iso.hom_inv_id]
              monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ w ⊗≫ X ◁ ((β_ X X).hom ≫ (β_ X X).inv) ▷ X ⊗≫
        ((β_ X X).inv ▷ (X ⊗ X) ≫ (X ⊗ X) ◁ (β_ X X).inv) ⊗≫
        X ◁ ((β_ X X).inv ≫ I.antiInv ▷ X) ▷ X ⊗≫ (μ[X] ⊗ₘ μ[X]) := by
        rw [BraidedCategory.braiding_tensor_left_inv, BraidedCategory.braiding_tensor_right_inv,
          tensorHom_def, tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ (w ≫ (β_ X X).inv) ⊗≫
        ((β_ X X).inv ▷ (X ⊗ X) ≫ (X ⊗ X) ◁ (I.antiInv ▷ X)) ⊗≫
        X ◁ (β_ X X).inv ▷ X ⊗≫ (μ[X] ⊗ₘ μ[X]) := by
        rw [Iso.hom_inv_id, ← whisker_exchange, ← BraidedCategory.braiding_inv_naturality_right]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ (w ≫ X ◁ 𝒮[X]) ⊗≫
        (β_ X X).inv ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).inv ▷ X ⊗≫ (μ[X] ⊗ₘ μ[X]) := by
        rw [← whisker_exchange, ← hT]
        monoidal
    _ = _ := by
        symm
        simp only [rightPair]
        calc _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ w ⊗≫ (X ◁ μ[X] ≫ (β_ X X).inv) ▷ X ⊗≫
              X ◁ (X ◁ 𝒮[X]) ⊗≫ X ◁ μ[X] := by monoidal
          _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ w ⊗≫ (β_ X X).inv ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).inv ▷ X ⊗≫
              (μ[X] ▷ (X ⊗ X) ≫ X ◁ (X ◁ 𝒮[X])) ⊗≫ X ◁ μ[X] := by
              rw [BraidedCategory.braiding_inv_naturality_right,
                BraidedCategory.braiding_tensor_left_inv]
              monoidal
          _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ w ⊗≫ (β_ X X).inv ▷ (X ⊗ X) ⊗≫
              ((X ◁ (β_ X X).inv) ▷ X ≫ (X ⊗ (X ⊗ X)) ◁ 𝒮[X]) ⊗≫
              (μ[X] ▷ (X ⊗ X) ≫ X ◁ μ[X]) := by
              rw [← whisker_exchange]
              monoidal
          _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ w ⊗≫
              ((β_ X X).inv ▷ (X ⊗ X) ≫ (X ⊗ X) ◁ (X ◁ 𝒮[X])) ⊗≫
              X ◁ (β_ X X).inv ▷ X ⊗≫ (μ[X] ▷ (X ⊗ X) ≫ X ◁ μ[X]) := by
              rw [← whisker_exchange]
              monoidal
          _ = _ := by
              rw [← whisker_exchange, tensorHom_def]
              monoidal

end

/-- `(r9)`: the crossing is a middle insertion, the inverse crossing and an under insertion. -/
theorem midAct_underAct : letI := H.hopf
    midAct (integrals H).adOp H.copairing ≫ (β_ X X).inv ≫
      underAct (integrals H).adOp (H.copairing ≫ 𝒮[X] ▷ X) = (β_ X X).hom := by
  let := H.hopf
  rw [midAct_adOp _ H.copairing_comul, underAct_adOp _ (copairing_comul' H), ← H.braiding_eq,
    braidingComposite_split, ← insert_rightUnder_braiding (integrals H) (copairing_reversal H)]
  simp only [Category.assoc]

/-- The double crossing carries the over insertion to the middle one. -/
theorem doubleCrossing_overAct : letI := H.hopf
    ((β_ X X).hom ≫ (β_ X X).hom) ≫ overAct (integrals H).adOp H.copairing =
      midAct (integrals H).adOp H.copairing := by
  let := H.hopf
  have hf : (H.copairing ≫ (𝒮[X] ⊗ₘ 𝒮[X])) ≫ (β_ X X).hom = H.copairing := by
    rw [Category.assoc, copairing_reversal]
  have hinv : underAct (integrals H).adOp (H.copairing ≫ 𝒮[X] ▷ X) ≫
      underAct (integrals H).adOp (H.copairing ≫ (𝒮[X] ⊗ₘ 𝒮[X])) = 𝟙 _ := by
    rw [underAct_underAct _ (integrals H).mul_adOp, reversed_mul_antipode]
    simp only [underAct]
    calc _ = 𝟙 _ ⊗≫ η[X] ▷ (𝟙_ C ⊗ (X ⊗ X)) ⊗≫ X ◁ (η[X] ▷ X ≫ (β_ X X).inv) ▷ X ⊗≫
          ((integrals H).adOp ⊗ₘ μ[X]) := by
          rw [tensorHom_def η[X] η[X]]
          monoidal
      _ = 𝟙 _ ⊗≫ (η[X] ▷ X ⊗ₘ η[X] ▷ X) ≫ ((integrals H).adOp ⊗ₘ μ[X]) := by
          simp only [BraidedCategory.braiding_inv_naturality_left, braiding_inv_tensorUnit_right,
            tensorHom_def]
          monoidal
      _ = _ := by
          rw [tensorHom_comp_tensorHom, MonObj.one_mul, Integrals.one_adOp]
          monoidal
  have hc : underAct (integrals H).adOp (H.copairing ≫ (𝒮[X] ⊗ₘ 𝒮[X])) ≫ (β_ X X).hom =
      (β_ X X).hom ≫ overAct (integrals H).adOp H.copairing := by
    rw [underAct_braiding, hf]
  rw [Category.assoc, ← hc, ← Category.assoc]
  nth_rw 1 [← midAct_underAct H]
  simp only [Category.assoc, reassoc_of% hinv, Iso.inv_hom_id, Category.comp_id]

end HandleCalculus.BP
