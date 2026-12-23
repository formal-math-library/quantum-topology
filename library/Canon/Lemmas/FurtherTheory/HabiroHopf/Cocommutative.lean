/-
Twisted cocommutativity of a Habiro Hopf algebra.
-/
import Canon.Lemmas.FurtherTheory.HabiroHopf.Copairing

/-!
# Twisted cocommutativity of a Habiro Hopf algebra

By braided cocommutativity of the adjoint action the product is braided commutative up to this
action.  On the legs of an invariant copairing this turns the coproduct into its inverse crossing
with the copairing acting on it, and an inverse pairing removes the copairing from the equation.

## Main results

* `StatementNotions.comul_braiding_of_copairing`: the crossed coproduct on the right leg of the
  copairing.
* `StatementNotions.HabiroHopfObj.comul_monodromy`: twisted cocommutativity.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.ActionAlgebra CategoryTheory.BPHopfObj
open HandleCalculus HandleCalculus.FreeBP HandleCalculus.BP
open RibbonCopairing (monodromy_comp)
open scoped MonObj ComonObj HopfObj

namespace StatementNotions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X Y Z : C}
  [HopfObj X]

/-- On an invariant pair an element acts on the right leg as its antipode on the left one. -/
theorem IsLinear.actRight_eq {a : X ⊗ Y ⟶ Y} {b : X ⊗ Z ⟶ Z} (ha : IsModule a) {w : 𝟙_ C ⟶ Y ⊗ Z}
    (hw : IsLinear (trivialAct X (𝟙_ C)) (tensorAct a b) w) :
    X ◁ w ≫ actRight Y b = 𝒮[X] ▷ 𝟙_ C ≫ X ◁ w ≫ actLeft a Z := by
  have ha' : IsModule (actLeft a Z) := by
    rw [← tensorAct_trivial_right]
    exact ha.tensor IsModule.trivial
  have h : Δ[X] ▷ 𝟙_ C ≫ (α_ X X (𝟙_ C)).hom ≫ X ◁ (X ◁ w ≫ actRight Y b) ≫ actLeft a Z =
      trivialAct X (𝟙_ C) ≫ w := by
    rw [← hw, tensorAct, compAct, whisker_exchange_assoc]
    simp
  rw [← ha'.act_cancel (X ◁ w ≫ actRight Y b), h]
  calc _ = 𝟙 _ ⊗≫ (Δ[X] ≫ X ◁ ε[X]) ⊗≫ (X ◁ w ≫ 𝒮[X] ▷ (Y ⊗ Z)) ≫ actLeft a Z := by
        rw [trivialAct]
        monoidal
    _ = _ := by
        rw [ComonObj.comul_counit, whisker_exchange]
        monoidal

section Cocommutative

variable
  (h : Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ adjointAct X ▷ X =
    Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ adjointAct X ≫ (β_ X X).inv)
include h

/-- Braided cocommutativity makes the product braided commutative up to the adjoint action. -/
theorem adjointAct_braiding_mul :
    Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ adjointAct X ≫ (β_ X X).inv ≫ μ[X] = μ[X] := by
  have hc := convRight_cancel (Y := X) μ[X] (g := 𝒮[X]) (g' := 𝟙 X)
    (by rw [tensorHom_id, HopfObj.antipode_left])
  rwa [← adjointAct_eq_convRight, convRight, tensorHom_id, reassoc_of% h] at hc

/-- The same with the adjoint action of the antipode. -/
theorem antipode_adjointAct_mul :
    Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ (𝒮[X] ▷ X ≫ adjointAct X) ≫ μ[X] = (β_ X X).inv ≫ μ[X] := by
  have hg := congrArg (· ≫ (β_ X X).inv ≫ μ[X]) (generate_left (X := X) IsModule.adjoint)
  rw [tensorAct_unitNext] at hg
  simpa only [Category.assoc, adjointAct_braiding_mul h, Category.id_comp] using hg

/-- The adjoint action through the inverse antipode is the adjoint action. -/
theorem adOp_eq_adjointAct (I : Integrals X) : I.adOp = adjointAct X := by
  have e : (β_ X X).inv ≫ μ[X] = 𝒮[X] ▷ X ≫ I.rightUnder := by
    rw [Integrals.rightUnder, BraidedCategory.braiding_inv_naturality_left_assoc,
      ← whiskerLeft_comp_assoc, I.antipode_antiInv]
    simp
  calc _ = Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ (Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ adjointAct X ≫
        𝒮[X] ▷ X ≫ I.rightUnder) ≫ I.rightUnder := by
        rw [← e, adjointAct_braiding_mul h, Integrals.adOp]
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ X ◁ Δ[X]) ▷ X ⊗≫ X ◁ (X ◁ adjointAct X ≫ 𝒮[X] ▷ X) ⊗≫
        X ◁ I.rightUnder ≫ I.rightUnder := by monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ X ◁ Δ[X]) ▷ X ⊗≫ (X ◁ 𝒮[X]) ▷ (X ⊗ X) ⊗≫
        ((X ⊗ X) ◁ adjointAct X ≫ μ[X] ▷ X) ≫ I.rightUnder := by
        rw [whisker_exchange, Category.assoc, I.mul_rightUnder]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ (Δ[X] ≫ X ◁ 𝒮[X] ≫ μ[X]) ▷ X) ▷ X ⊗≫ X ◁ adjointAct X ≫
        I.rightUnder := by
        rw [whisker_exchange, ComonObj.comul_assoc]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ ε[X] ▷ X) ▷ X ⊗≫ (η[X] ▷ (X ⊗ X) ≫ X ◁ adjointAct X) ≫
        I.rightUnder := by
        rw [HopfObj.antipode_right]
        monoidal
    _ = 𝟙 _ ⊗≫ adjointAct X ⊗≫ (η[X] ▷ X ≫ I.rightUnder) := by
        rw [← whisker_exchange, ComonObj.counit_comul]
        monoidal
    _ = _ := by
        rw [I.one_rightUnder]
        monoidal

end Cocommutative

/-- A pair inside another, the left leg of the outer one passing over the left leg of the inner one,
is the outer pair inside the inner one, its right leg passing over. -/
theorem nested_braiding {P Q Y Z : C} (t : 𝟙_ C ⟶ P ⊗ Q) (w : 𝟙_ C ⟶ Y ⊗ Z) :
    t ⊗≫ P ◁ (w ▷ Q) ⊗≫ (β_ P Y).hom ▷ (Z ⊗ Q) =
      w ⊗≫ Y ◁ (t ▷ Z) ⊗≫ (Y ⊗ P) ◁ (β_ Q Z).hom := by
  have h₁ := BraidedCategory.braiding_naturality_right Q w
  rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at h₁
  have h₂ := BraidedCategory.braiding_naturality_left t Y
  rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at h₂
  calc _ = t ⊗≫ P ◁ (((ρ_ Q).hom ≫ (λ_ Q).inv) ≫ w ▷ Q) ⊗≫ (β_ P Y).hom ▷ (Z ⊗ Q) := by monoidal
    _ = t ⊗≫ P ◁ (Q ◁ w) ⊗≫ P ◁ (β_ Q Y).hom ▷ Z ⊗≫
        ((P ⊗ Y) ◁ (β_ Q Z).hom ≫ (β_ P Y).hom ▷ (Z ⊗ Q)) := by
        rw [← h₁]
        monoidal
    _ = 𝟙 _ ⊗≫ (t ▷ 𝟙_ C ≫ (P ⊗ Q) ◁ w) ⊗≫ (P ◁ (β_ Q Y).hom ⊗≫ (β_ P Y).hom ▷ Q) ▷ Z ⊗≫
        (Y ⊗ P) ◁ (β_ Q Z).hom := by
        rw [whisker_exchange]
        monoidal
    _ = w ⊗≫ (t ▷ Y ≫ (α_ P Q Y).hom ≫ P ◁ (β_ Q Y).hom ≫ (α_ P Y Q).inv ≫ (β_ P Y).hom ▷ Q ≫
        (α_ Y P Q).hom) ▷ Z ⊗≫ (Y ⊗ P) ◁ (β_ Q Z).hom := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [h₂]
        monoidal

/-- The same with all strands passing under. -/
theorem nested_braiding_inv {P Q Y Z : C} (t : 𝟙_ C ⟶ P ⊗ Q)
    (w : 𝟙_ C ⟶ Y ⊗ Z) :
    t ⊗≫ P ◁ (w ▷ Q) ⊗≫ (β_ Y P).inv ▷ (Z ⊗ Q) =
      w ⊗≫ Y ◁ (t ▷ Z) ⊗≫ (Y ⊗ P) ◁ (β_ Z Q).inv :=
  letI := reverseBraiding C
  nested_braiding t w


/-- The inverse crossing of a coproduct, on the right leg of the copairing. -/
theorem comul_braiding_of_copairing {w : 𝟙_ C ⟶ X ⊗ X}
    (h : Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ adjointAct X ▷ X =
      Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ adjointAct X ≫ (β_ X X).inv)
    (hl : IsLinear (trivialAct X (𝟙_ C)) (tensorAct (adjointAct X) (adjointAct X)) w)
    (hw : w ≫ X ◁ Δ[X] = w ≫ insertCopairing w ≫ μ[X] ▷ (X ⊗ X))
    (hw' : w ≫ Δ[X] ▷ X ≫ (α_ X X X).hom = w ≫ ((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv) ▷ X ≫
      (α_ (X ⊗ X) X X).hom ≫ (α_ X X (X ⊗ X)).hom ≫ X ◁ X ◁ μ[X]) :
    w ≫ X ◁ (Δ[X] ≫ (λ_ (X ⊗ X)).inv ≫ w ▷ (X ⊗ X) ≫ pairAct (adjointAct X) μ[X]) =
      w ≫ X ◁ (Δ[X] ≫ (β_ X X).inv) := by
  set a := adjointAct X with ha
  have h₃ := antipode_adjointAct_mul h
  have h₂ := IsLinear.actRight_eq IsModule.adjoint hl
  calc _ = (w ≫ X ◁ Δ[X]) ≫
        X ◁ ((λ_ (X ⊗ X)).inv ≫ w ▷ (X ⊗ X) ≫ pairAct a μ[X]) := by simp
    _ = 𝟙 _ ⊗≫ w ⊗≫ X ◁ w ▷ X ⊗≫
        (μ[X] ▷ (X ⊗ X) ≫ X ◁ ((λ_ (X ⊗ X)).inv ≫ w ▷ (X ⊗ X) ≫ pairAct a μ[X])) := by
        rw [hw, insertCopairing]
        monoidal
    _ = 𝟙 _ ⊗≫ w ⊗≫ X ◁ (w ⊗≫ X ◁ (w ▷ X) ⊗≫ (X ⊗ X) ◁ (β_ X X).hom) ▷ X ⊗≫
        (X ⊗ X) ◁ (a ⊗ₘ μ[X]) ⊗≫ μ[X] ▷ (X ⊗ X) := by
        rw [← whisker_exchange, pairAct, tensorμ]
        monoidal
    _ = 𝟙 _ ⊗≫ w ⊗≫ X ◁ w ▷ X ⊗≫ X ◁ (X ◁ w ≫ actRight X a) ▷ (X ⊗ X) ⊗≫
        (X ⊗ (X ⊗ X)) ◁ μ[X] ⊗≫ μ[X] ▷ (X ⊗ X) := by
        rw [← nested_braiding, actRight, tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ w ⊗≫ X ◁ w ▷ X ⊗≫
        ((X ◁ (𝒮[X] ▷ 𝟙_ C ≫ X ◁ w ≫ actLeft a X)) ▷ (X ⊗ X) ≫ (X ⊗ (X ⊗ X)) ◁ μ[X]) ⊗≫
          μ[X] ▷ (X ⊗ X) := by
        rw [h₂]
        monoidal
    _ = 𝟙 _ ⊗≫ (w ≫ Δ[X] ▷ X ≫ (α_ X X X).hom) ⊗≫
        X ◁ (𝒮[X] ▷ 𝟙_ C ≫ X ◁ w ≫ actLeft a X) ▷ X ⊗≫ μ[X] ▷ (X ⊗ X) := by
        rw [hw', ← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ w ⊗≫ ((Δ[X] ≫ X ◁ 𝒮[X]) ▷ 𝟙_ C ≫ (X ⊗ X) ◁ w) ▷ X ⊗≫
        (X ◁ a) ▷ (X ⊗ X) ⊗≫ μ[X] ▷ (X ⊗ X) := by
        rw [actLeft]
        monoidal
    _ = 𝟙 _ ⊗≫ w ⊗≫ X ◁ w ▷ X ⊗≫
        (Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ (𝒮[X] ▷ X ≫ a) ≫ μ[X]) ▷ (X ⊗ X) := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ (w ⊗≫ X ◁ (w ▷ X) ⊗≫ (β_ X X).inv ▷ (X ⊗ X)) ⊗≫ μ[X] ▷ (X ⊗ X) := by
        rw [h₃]
        monoidal
    _ = (w ≫ insertCopairing w ≫ μ[X] ▷ (X ⊗ X)) ≫ X ◁ (β_ X X).inv := by
        rw [nested_braiding_inv]
        calc _ = 𝟙 _ ⊗≫ w ⊗≫ X ◁ w ▷ X ⊗≫ ((X ⊗ X) ◁ (β_ X X).inv ≫ μ[X] ▷ (X ⊗ X)) := by
              monoidal
          _ = _ := by
              rw [whisker_exchange, insertCopairing]
              monoidal
    _ = _ := by
        rw [← hw]
        simp

/-- Acting with the legs of the copairing by the adjoint action and by multiplication is
multiplication with the copairing, undone by the monodromy in the middle. -/
theorem copairing_pairAct {w : 𝟙_ C ⟶ X ⊗ X}
    (hw' : w ≫ Δ[X] ▷ X ≫ (α_ X X X).hom = w ≫ ((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv) ▷ X ≫
      (α_ (X ⊗ X) X X).hom ≫ (α_ X X (X ⊗ X)).hom ≫ X ◁ X ◁ μ[X]) :
    (λ_ (X ⊗ X)).inv ≫ w ▷ (X ⊗ X) ≫ pairAct (adjointAct X) μ[X] =
      (λ_ (X ⊗ X)).inv ≫ w ▷ (X ⊗ X) ≫ pairAct μ[X] μ[X] ≫ monodromy (w ≫ 𝒮[X] ▷ X) := by
  have n₁ := BraidedCategory.braiding_naturality_left μ[X] X
  have n₂ := BraidedCategory.braiding_naturality_left w X
  rw [BraidedCategory.braiding_tensor_left_hom] at n₁ n₂
  rw [braiding_tensorUnit_left] at n₂
  have m : X ◁ μ[X] ≫ μ[X] = (α_ X X X).inv ≫ μ[X] ▷ X ≫ μ[X] := by simp
  calc _ = 𝟙 _ ⊗≫ w ▷ (X ⊗ X) ⊗≫ (X ◁ ((β_ X X).hom ▷ X) ≫ Δ[X] ▷ ((X ⊗ X) ⊗ X)) ⊗≫
        X ◁ (β_ X X).hom ▷ (X ⊗ X) ⊗≫ X ◁ (X ◁ 𝒮[X] ≫ μ[X]) ▷ (X ⊗ X) ⊗≫ (μ[X] ⊗ₘ μ[X]) := by
        rw [pairAct, tensorμ, adjointAct, compAct, rightAct, tensorHom_def, tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ (w ≫ Δ[X] ▷ X ≫ (α_ X X X).hom) ▷ (X ⊗ X) ⊗≫ X ◁ X ◁ (β_ X X).hom ▷ X ⊗≫
        X ◁ (β_ X X).hom ▷ (X ⊗ X) ⊗≫ X ◁ (X ◁ 𝒮[X] ≫ μ[X]) ▷ (X ⊗ X) ⊗≫ (μ[X] ⊗ₘ μ[X]) := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ w ▷ (X ⊗ X) ⊗≫ X ◁ w ▷ (X ⊗ (X ⊗ X)) ⊗≫ X ◁ X ◁ (μ[X] ▷ X ≫ (β_ X X).hom) ▷ X ⊗≫
        X ◁ (β_ X X).hom ▷ (X ⊗ X) ⊗≫ X ◁ (X ◁ 𝒮[X] ≫ μ[X]) ▷ (X ⊗ X) ⊗≫ (μ[X] ⊗ₘ μ[X]) := by
        rw [hw']
        monoidal
    _ = 𝟙 _ ⊗≫ w ▷ (X ⊗ X) ⊗≫
        X ◁ (w ▷ ((X ⊗ X) ⊗ X) ≫ (X ⊗ X) ◁ ((β_ X X).hom ▷ X)) ⊗≫
        X ◁ X ◁ (β_ X X).hom ▷ (X ⊗ X) ⊗≫
        ((X ⊗ (X ⊗ X)) ◁ (μ[X] ▷ X) ≫ (X ◁ (β_ X X).hom) ▷ (X ⊗ X)) ⊗≫
        X ◁ (X ◁ 𝒮[X] ≫ μ[X]) ▷ (X ⊗ X) ⊗≫ (μ[X] ⊗ₘ μ[X]) := by
        rw [n₁]
        monoidal
    _ = 𝟙 _ ⊗≫ w ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).hom ▷ X ⊗≫
        X ◁ (w ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫
          (α_ X X X).hom) ▷ (X ⊗ X) ⊗≫
        ((X ⊗ (X ⊗ X)) ◁ (μ[X] ▷ X) ≫ (X ◁ (X ◁ 𝒮[X] ≫ μ[X])) ▷ (X ⊗ X)) ⊗≫
        (μ[X] ⊗ₘ μ[X]) := by
        rw [whisker_exchange, ← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ w ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).hom ▷ X ⊗≫ (X ⊗ X) ◁ w ▷ (X ⊗ X) ⊗≫
        (X ◁ (X ◁ 𝒮[X])) ▷ ((X ⊗ X) ⊗ X) ⊗≫ ((X ◁ μ[X] ≫ μ[X]) ⊗ₘ (μ[X] ▷ X ≫ μ[X])) := by
        rw [n₂, whisker_exchange, ← tensorHom_comp_tensorHom, tensorHom_def (X ◁ μ[X])]
        monoidal
    _ = _ := by
        have e : ((X ◁ μ[X] ≫ μ[X]) ⊗ₘ (μ[X] ▷ X ≫ μ[X])) = ((α_ X X X).inv ⊗ₘ (α_ X X X).hom) ≫
            ((μ[X] ▷ X ≫ μ[X]) ⊗ₘ (X ◁ μ[X] ≫ μ[X])) := by
          rw [tensorHom_comp_tensorHom, ← m, ← MonObj.mul_assoc]
        rw [monodromy, pairAct, tensorμ]
        simp only [Category.assoc]
        rw [reassoc_of% HandleCalculus.BP.tensorHom_insertCopairing μ[X] μ[X] (w ≫ 𝒮[X] ▷ X),
          tensorHom_comp_tensorHom, e, tensorHom_def (μ[X] ▷ X ≫ μ[X])]
        monoidal


omit [BraidedCategory C] [HopfObj X] in
/-- Morphisms that agree on the right leg of a copairing with an inverse pairing are equal. -/
theorem cancel_copairing {w : 𝟙_ C ⟶ X ⊗ X} {p : X ⊗ X ⟶ 𝟙_ C}
    (hp : (ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv ≫ p ▷ X ≫ (λ_ X).hom = 𝟙 X) {f g : X ⟶ Y}
    (h : w ≫ X ◁ f = w ≫ X ◁ g) : f = g := by
  have e (k : X ⟶ Y) : k = (ρ_ X).inv ≫ X ◁ (w ≫ X ◁ k) ≫ (α_ X X Y).inv ≫ p ▷ Y ≫ (λ_ Y).hom := by
    calc k = ((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv ≫ p ▷ X ≫ (λ_ X).hom) ≫ k := by
          rw [hp, Category.id_comp]
      _ = 𝟙 _ ⊗≫ X ◁ w ⊗≫ (p ▷ X ≫ 𝟙_ C ◁ k) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by
          rw [← whisker_exchange]
          monoidal
  rw [e f, e g, h]

omit [HopfObj X] in
/-- Twisted cocommutativity of a Habiro Hopf algebra. -/
theorem HabiroHopfObj.comul_monodromy (A : HabiroHopfObj X) : letI := A.hopf
    Δ[X] ≫ (β_ X X).inv ≫ monodromy A.copairing =
      (λ_ X).inv ≫ (A.copairing ⊗ₘ Δ[X]) ≫ tensorμ X X X X ≫ (μ[X] ⊗ₘ μ[X]) := by
  let := A.hopf
  have h := cancel_copairing A.pairing_copairing (comul_braiding_of_copairing A.adjointAct_cocomm
    A.copairing_linear A.copairing_comul A.comul_copairing)
  rw [← reassoc_of% h, reassoc_of% copairing_pairAct A.comul_copairing, monodromy_comp,
    HopfPairing.antipode_monodromy_left _ A.comul_copairing A.copairing_counit_left, monodromy_one,
    Category.comp_id, tensorHom_def', Category.assoc, leftUnitor_inv_naturality_assoc, pairAct]

end StatementNotions
