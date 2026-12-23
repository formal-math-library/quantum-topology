/-
The Frobenius algebra of a Hopf algebra with integrals.
-/
import Canon.CategoryTheory.Monoidal.Frobenius
import Canon.Lemmas.FurtherTheory.BPHopf.Duality
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.Action

/-!
# The Frobenius algebra of a Hopf algebra with integrals

The coproduct and the counit of a Hopf object `X` with integrals, the integral element as a unit
and the product `x₁ ev(x₂, y) = ev(x, y₁) y₂` make `X` a Frobenius object, whose form is the
evaluation of the self-duality.

## Main definitions

* `HandleCalculus.Integrals.frobMul`: the modified product.
* `HandleCalculus.Integrals.frobeniusObj`: the Frobenius object.
-/

universe v u

open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.Integrals

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C} [HopfObj X]
  (I : Integrals X)

/-- The modified product `(id ⊗ ev) ∘ (Δ ⊗ id)`. -/
def frobMul : X ⊗ X ⟶ X :=
  Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ I.ev ≫ (ρ_ X).hom

/-- `(q1)`: the modified product is also `(ev ⊗ id) ∘ (id ⊗ Δ)`. -/
theorem frobMul_eq : I.frobMul = X ◁ Δ[X] ≫ (α_ X X X).inv ≫ I.ev ▷ X ≫ (λ_ X).hom := by
  have hl : Δ[X] = 𝟙 _ ⊗≫ X ◁ (I.coev ≫ X ◁ Δ[X]) ⊗≫ I.ev ▷ (X ⊗ X) ⊗≫ 𝟙 _ := by
    calc Δ[X] = ((ρ_ X).inv ≫ X ◁ I.coev ≫ (α_ X X X).inv ≫ I.ev ▷ X ≫ (λ_ X).hom) ≫ Δ[X] := by
          rw [I.zigzag_left, Category.id_comp]
      _ = 𝟙 _ ⊗≫ X ◁ I.coev ⊗≫ (I.ev ▷ X ≫ 𝟙_ C ◁ Δ[X]) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by
          rw [← whisker_exchange]
          monoidal
  have hr : Δ[X] = 𝟙 _ ⊗≫ (I.coev ≫ Δ[X] ▷ X) ▷ X ⊗≫ (X ⊗ X) ◁ I.ev ⊗≫ 𝟙 _ := by
    calc Δ[X] = ((λ_ X).inv ≫ I.coev ▷ X ≫ (α_ X X X).hom ≫ X ◁ I.ev ≫ (ρ_ X).hom) ≫ Δ[X] := by
          rw [I.zigzag_right, Category.id_comp]
      _ = 𝟙 _ ⊗≫ I.coev ▷ X ⊗≫ (X ◁ I.ev ≫ Δ[X] ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by
          rw [whisker_exchange]
          monoidal
  have hc : I.coev ≫ X ◁ Δ[X] = I.coev ≫ Δ[X] ▷ X ≫ (α_ X X X).hom := by
    rw [coev, Category.assoc, ComonObj.comul_assoc, Category.assoc]
  calc I.frobMul = 𝟙 _ ⊗≫ Δ[X] ▷ X ⊗≫ X ◁ I.ev ⊗≫ 𝟙 _ := by
        rw [frobMul]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (I.coev ≫ Δ[X] ▷ X) ▷ X ⊗≫ (I.ev ▷ (X ⊗ X ⊗ X) ≫ 𝟙_ C ◁ X ◁ I.ev) ⊗≫ 𝟙 _ := by
        conv_lhs => rw [hl, hc]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ ((I.coev ≫ Δ[X] ▷ X) ▷ X ⊗≫ (X ⊗ X) ◁ I.ev) ⊗≫ I.ev ▷ X ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
    _ = X ◁ (𝟙 _ ⊗≫ (I.coev ≫ Δ[X] ▷ X) ▷ X ⊗≫ (X ⊗ X) ◁ I.ev ⊗≫ 𝟙 _) ≫ (α_ X X X).inv ≫
        I.ev ▷ X ≫ (λ_ X).hom := by monoidal
    _ = _ := by rw [← hr]

/-- `Δ ∘ μ̃ = (id ⊗ μ̃) ∘ (Δ ⊗ id)`. -/
theorem frobMul_comul : I.frobMul ≫ Δ[X] = Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ I.frobMul := by
  calc _ = 𝟙 _ ⊗≫ Δ[X] ▷ X ⊗≫ (X ◁ I.ev ≫ Δ[X] ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [frobMul]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ Δ[X] ▷ X ≫ (α_ X X X).hom) ▷ X ⊗≫ X ◁ X ◁ I.ev ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [← ComonObj.comul_assoc, frobMul]
        monoidal

/-- `Δ ∘ μ̃ = (μ̃ ⊗ id) ∘ (id ⊗ Δ)`. -/
theorem frobMul_comul' : I.frobMul ≫ Δ[X] = X ◁ Δ[X] ≫ (α_ X X X).inv ≫ I.frobMul ▷ X := by
  calc _ = 𝟙 _ ⊗≫ X ◁ Δ[X] ⊗≫ (I.ev ▷ X ≫ 𝟙_ C ◁ Δ[X]) ⊗≫ 𝟙 _ := by
        rw [frobMul_eq]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (Δ[X] ≫ X ◁ Δ[X]) ⊗≫ I.ev ▷ X ▷ X ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [ComonObj.comul_assoc, frobMul_eq]
        monoidal

/-- The Frobenius object of a Hopf object with integrals. -/
@[instance_reducible]
def frobeniusObj : FrobeniusObj X where
  one := I.Lam
  mul := I.frobMul
  one_mul := by
    have h := I.zigzag_right
    rw [Iso.inv_comp_eq, Category.comp_id, coev] at h
    rw [frobMul, ← h]
    monoidal
  mul_one := by
    have h := I.zigzag_left
    rw [Iso.inv_comp_eq, Category.comp_id, coev] at h
    rw [frobMul_eq, ← h]
    monoidal
  mul_assoc := by
    calc _ = 𝟙 _ ⊗≫ X ◁ Δ[X] ▷ X ⊗≫ (I.ev ▷ (X ⊗ X) ≫ 𝟙_ C ◁ I.frobMul) ⊗≫ 𝟙 _ := by
          conv_lhs => arg 1; rw [frobMul_eq]
          monoidal
      _ = (α_ X X X).hom ≫ X ◁ (Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ I.frobMul) ≫ (α_ X X X).inv ≫
          I.ev ▷ X ≫ (λ_ X).hom := by
          rw [← whisker_exchange]
          monoidal
      _ = (α_ X X X).hom ≫ X ◁ I.frobMul ≫ X ◁ Δ[X] ≫ (α_ X X X).inv ≫ I.ev ▷ X ≫ (λ_ X).hom := by
          rw [← frobMul_comul, whiskerLeft_comp_assoc]
      _ = _ := by rw [← frobMul_eq]
  counit := ε[X]
  comul := Δ[X]
  mul_comul := I.frobMul_comul
  mul_comul' := I.frobMul_comul'

/-- The form of the Frobenius object is the evaluation. -/
theorem frobMul_counit : I.frobMul ≫ ε[X] = I.ev := by
  calc _ = 𝟙 _ ⊗≫ Δ[X] ▷ X ⊗≫ (X ◁ I.ev ≫ ε[X] ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [frobMul]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ ε[X] ▷ X) ▷ X ⊗≫ 𝟙_ C ◁ I.ev ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [ComonObj.counit_comul]
        monoidal

/-- The evaluation is invariant for the modified product. -/
theorem frobMul_whiskerRight_ev :
    I.frobMul ▷ X ≫ I.ev = (α_ X X X).hom ≫ X ◁ I.frobMul ≫ I.ev := by
  have h := congrArg (· ≫ ε[X]) I.frobeniusObj.mul_assoc
  simp only [Category.assoc] at h
  rw [← I.frobMul_counit]
  exact h

/-- `(q2)`, `(q3)`: the coproduct is the transpose of the modified product on the left. -/
theorem rightMate_frobMul : letI := I.exactPairing
    Pivotal.rightMate (X ⊗ X) (X ⊗ X) X X I.frobMul = Δ[X] := by
  let := I.exactPairing
  have he : ε_ X X = I.ev := rfl
  apply Pivotal.eq_of_whiskerRight_comp_evaluation_eq (X := X ⊗ X) (X' := X ⊗ X)
  rw [Pivotal.rightMate_evaluation (X ⊗ X) (X ⊗ X) X X I.frobMul, ExactPairing.tensor_evaluation,
    he]
  calc _ = (α_ X X X).inv ≫ I.frobMul ▷ X ≫ I.ev := by
        rw [frobMul_whiskerRight_ev, Iso.inv_hom_id_assoc]
    _ = _ := by
        rw [frobMul]
        monoidal

/-- `(q2')`, `(q3')`: the coproduct is the transpose of the modified product on the right. -/
theorem leftMate_frobMul : letI := I.exactPairing
    Pivotal.leftMate (X ⊗ X) (X ⊗ X) X X I.frobMul = Δ[X] := by
  let := I.exactPairing
  have he : ε_ X X = I.ev := rfl
  apply Pivotal.eq_of_whiskerLeft_comp_evaluation_eq (X := X ⊗ X) (X' := X ⊗ X)
  rw [Pivotal.leftMate_evaluation (X ⊗ X) (X ⊗ X) X X I.frobMul, ExactPairing.tensor_evaluation, he,
    frobMul_whiskerRight_ev]
  rw [frobMul_eq]
  monoidal

open FreeBP in
/-- The evaluation is invariant under multiplication from the left. -/
theorem ev_linear : IsLinear (tensorAct μ[X] μ[X]) (trivialAct X (𝟙_ C)) I.ev := by
  have hS : IsLinear μ[X] (rightAct X) 𝒮[X] := by
    rw [IsLinear, rightAct, BraidedCategory.braiding_naturality_right_assoc, HopfObj.mul_antipode,
      BraidedCategory.braiding_naturality_assoc, tensorHom_def, Category.assoc]
  have h := hS.tensor (IsLinear.id μ[X])
  have h' := IsModule.rightAct_act (IsModule.mul (X := X))
  rw [IsLinear, tensorHom_id] at h
  have h₁ := trivialAct_linear (X := X) (𝒮[X] ▷ X ≫ μ[X] ≫ I.lam)
  have h₂ := trivialAct_linear (X := X) (𝒮[X] ▷ X)
  rw [IsLinear] at h₁ h₂
  rw [I.ev_eq_antipode_left, IsLinear, h₁, ← Category.assoc (tensorAct μ[X] μ[X]), ← h,
    Category.assoc, reassoc_of% h', reassoc_of% h₂]

open FreeBP in
/-- `(q4)`: the modified product is linear for multiplication from the left. -/
theorem mul_frobMul : X ◁ I.frobMul ≫ μ[X] =
    Δ[X] ▷ (X ⊗ X) ≫ tensorμ X X X X ≫ (μ[X] ⊗ₘ μ[X]) ≫ I.frobMul := by
  have hΔ : IsLinear μ[X] (tensorAct μ[X] μ[X]) Δ[X] := by
    rw [IsLinear, tensorAct_eq, ActionAlgebra.pairAct, BimonObj.mul_comul, tensorHom_def' Δ[X] Δ[X],
      Category.assoc]
  have h : IsLinear (tensorAct μ[X] μ[X]) μ[X] I.frobMul := by
    have h₁ := hΔ.tensor (IsLinear.id μ[X])
    have h₂ := (IsLinear.id μ[X]).tensor I.ev_linear
    rw [tensorHom_id] at h₁
    rw [id_tensorHom] at h₂
    exact h₁.comp (associator_linear.comp (h₂.comp rightUnitor_linear))
  rw [IsLinear, tensorAct_eq, ActionAlgebra.pairAct] at h
  simpa only [Category.assoc] using h

/-- `(q4')`: the modified product is linear for multiplication from the right. -/
theorem frobMul_mul : I.frobMul ▷ X ≫ μ[X] =
    (X ⊗ X) ◁ Δ[X] ≫ tensorμ X X X X ≫ (μ[X] ⊗ₘ μ[X]) ≫ I.frobMul := by
  let := mopHopfObj X
  have he : I.mirror.ev.unmop = I.ev := I.ev_eq_antipode_left.symm
  have hm : I.mirror.frobMul.unmop = I.frobMul := by
    have h : I.mirror.frobMul.unmop =
      X ◁ Δ[X] ≫ (α_ X X X).inv ≫ I.mirror.ev.unmop ▷ X ≫ (λ_ X).hom := rfl
    rw [h, he, ← frobMul_eq]
  have h := congrArg Quiver.Hom.unmop I.mirror.mul_frobMul
  simp only [unmop_comp, unmop_whiskerLeft, unmop_whiskerRight, unmop_tensorμ, hm] at h
  exact h

end HandleCalculus.Integrals
