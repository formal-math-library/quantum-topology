/-
The self-duality of a Hopf algebra with integrals in a braided category.
-/
import Canon.CategoryTheory.Monoidal.BPHopf
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Hopf algebras with integrals are their own duals

A Hopf object with invertible antipode, an integral form and an integral element, subject to the
axioms `(i1)`–`(i5)` of a BP Hopf algebra, absorbs on both sides, and an element multiplied on the
second leg of the coproduct of the integral moves to the first leg through the inverse antipode.
So this coproduct and the integral of a product with the antipode are a self-duality.

## Main definitions

* `HandleCalculus.Integrals X`: the integrals and their axioms; `Integrals.ev`, `Integrals.coev`.

## Main results

* `HandleCalculus.Integrals.coev_slide`: moving an element between the two legs.
* `HandleCalculus.Integrals.zigzag_left`: the zigzag of the self-duality.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- An invertible antipode, an integral form and an integral element, with `(i1)`–`(i5)`. -/
structure Integrals (X : C) [HopfObj X] where
  /-- The inverse of the antipode. -/
  antiInv : X ⟶ X
  antipode_antiInv : 𝒮[X] ≫ antiInv = 𝟙 X
  antiInv_antipode : antiInv ≫ 𝒮[X] = 𝟙 X
  /-- The integral form. -/
  lam : X ⟶ 𝟙_ C
  /-- The integral element. -/
  Lam : 𝟙_ C ⟶ X
  comul_lam : Δ[X] ≫ X ◁ lam ≫ (ρ_ X).hom = lam ≫ η[X]
  Lam_mul : (λ_ X).inv ≫ Lam ▷ X ≫ μ[X] = ε[X] ≫ Lam
  Lam_lam : Lam ≫ lam = 𝟙 (𝟙_ C)
  Lam_antipode : Lam ≫ 𝒮[X] = Lam
  antipode_lam : 𝒮[X] ≫ lam = lam

namespace Integrals

variable {X : C} [HopfObj X] (I : Integrals X)

attribute [reassoc (attr := simp)] antipode_antiInv antiInv_antipode Lam_lam

/-- The inverse antipode preserves the counit. -/
@[reassoc (attr := simp)]
theorem antiInv_counit : I.antiInv ≫ ε[X] = ε[X] := by
  rw [← HopfObj.antipode_counit X, I.antiInv_antipode_assoc, HopfObj.antipode_counit]

/-- The inverse antipode fixes the integral form. -/
@[reassoc (attr := simp)]
theorem antiInv_lam : I.antiInv ≫ I.lam = I.lam :=
  (congrArg (I.antiInv ≫ ·) I.antipode_lam.symm).trans (I.antiInv_antipode_assoc _)

/-- The inverse antipode reverses products, the inverse crossing before them. -/
theorem mul_antiInv : μ[X] ≫ I.antiInv = (β_ X X).inv ≫ (I.antiInv ⊗ₘ I.antiInv) ≫ μ[X] := by
  have h := congrArg (fun f => (β_ X X).inv ≫ (I.antiInv ⊗ₘ I.antiInv) ≫ f ≫ I.antiInv)
    (HopfObj.mul_antipode X)
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, antiInv_antipode,
    MonoidalCategory.id_tensorHom_id, Category.id_comp, Iso.inv_hom_id_assoc,
    I.antipode_antiInv, Category.comp_id] at h
  exact h.symm

/-- The second factor times the inverse antipode of the first is the counit. -/
theorem comul_antiInv_mul : Δ[X] ≫ (β_ X X).inv ≫ X ◁ I.antiInv ≫ μ[X] = ε[X] ≫ η[X] := by
  have h := congrArg (· ≫ I.antiInv) (HopfObj.antipode_right X)
  simp only [Category.assoc, I.mul_antiInv] at h
  have e : η[X] ≫ I.antiInv = η[X] :=
    (congrArg (· ≫ I.antiInv) (HopfObj.one_antipode X).symm).trans
      (by rw [Category.assoc, I.antipode_antiInv, Category.comp_id])
  rw [e, BraidedCategory.braiding_inv_naturality_right_assoc, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, antipode_antiInv, Category.id_comp, id_tensorHom] at h
  exact h

/-- `(i2')`: the integral element absorbs from the right. -/
theorem mul_Lam : (ρ_ X).inv ≫ X ◁ I.Lam ≫ μ[X] = ε[X] ≫ I.Lam := by
  have h := congrArg (· ≫ 𝒮[X]) I.Lam_mul
  simp only [Category.assoc, HopfObj.mul_antipode, I.Lam_antipode] at h
  have e : (λ_ X).inv ≫ I.Lam ▷ X ≫ (𝒮[X] ⊗ₘ 𝒮[X]) ≫ (β_ X X).hom ≫ μ[X] =
      𝒮[X] ≫ (ρ_ X).inv ≫ X ◁ I.Lam ≫ μ[X] := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, I.Lam_antipode, Category.id_comp,
      BraidedCategory.braiding_naturality_assoc, tensorHom_def]
    simp
  rw [e] at h
  calc _ = I.antiInv ≫ 𝒮[X] ≫ (ρ_ X).inv ≫ X ◁ I.Lam ≫ μ[X] := by simp
    _ = _ := by rw [h, I.antiInv_counit_assoc]

/-- `(i1')`: the integral form is invariant on the first factor too. -/
theorem comul_lam' : Δ[X] ≫ I.lam ▷ X ≫ (λ_ X).hom = I.lam ≫ η[X] := by
  have h : 𝒮[X] ≫ Δ[X] ≫ I.lam ▷ X ≫ (λ_ X).hom = I.lam ≫ η[X] := by
    rw [← Category.assoc, HopfObj.antipode_comul, Category.assoc, Category.assoc,
      ← tensorHom_id, tensorHom_comp_tensorHom_assoc, I.antipode_lam, Category.comp_id,
      ← BraidedCategory.braiding_naturality_assoc, tensorHom_def']
    simp only [braiding_tensorUnit_right, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [rightUnitor_naturality, reassoc_of% I.comul_lam, HopfObj.one_antipode]
  calc _ = I.antiInv ≫ 𝒮[X] ≫ Δ[X] ≫ I.lam ▷ X ≫ (λ_ X).hom := by simp
    _ = _ := by rw [h, I.antiInv_lam_assoc]

/-- The coevaluation, `(e2)`. -/
def coev : 𝟙_ C ⟶ X ⊗ X :=
  I.Lam ≫ Δ[X]

/-- The evaluation, `(e1)`. -/
def ev : X ⊗ X ⟶ 𝟙_ C :=
  X ◁ 𝒮[X] ≫ μ[X] ≫ I.lam

/-- The product of the coevaluation with a coproduct is the counit. -/
theorem coev_mul_comul :
    (λ_ X).inv ≫ (I.coev ⊗ₘ Δ[X]) ≫ tensorμ X X X X ≫ (μ[X] ⊗ₘ μ[X]) = ε[X] ≫ I.coev := by
  rw [coev, show (I.Lam ≫ Δ[X] ⊗ₘ Δ[X]) = I.Lam ▷ X ≫ (Δ[X] ⊗ₘ Δ[X]) by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]]
  rw [Category.assoc, ← BimonObj.mul_comul, reassoc_of% I.Lam_mul]

/-- An element on the right of the pair is the product of the coproduct of its second part with
the inverse antipode of its first. -/
theorem unit_whiskerRight_eq :
    (λ_ X).inv ≫ η[X] ▷ X = Δ[X] ≫ (β_ X X).inv ≫ (Δ[X] ⊗ₘ I.antiInv) ≫ (α_ X X X).hom ≫
      X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ μ[X] ▷ X := by
  symm
  have hn := BraidedCategory.braiding_inv_naturality_right (X := X) (f := Δ[X])
  calc Δ[X] ≫ (β_ X X).inv ≫ (Δ[X] ⊗ₘ I.antiInv) ≫ (α_ X X X).hom ≫
      X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ μ[X] ▷ X
    _ = Δ[X] ≫ ((β_ X X).inv ≫ Δ[X] ▷ X) ⊗≫
        X ◁ (X ◁ I.antiInv ≫ (β_ X X).hom) ⊗≫ μ[X] ▷ X := by
        rw [tensorHom_def]
        monoidal
    _ = Δ[X] ≫ X ◁ Δ[X] ⊗≫ (β_ X X).inv ▷ X ⊗≫ X ◁ ((β_ X X).inv ≫ (β_ X X).hom) ⊗≫
        (X ◁ I.antiInv ≫ μ[X]) ▷ X := by
        rw [BraidedCategory.braiding_naturality_right, ← hn,
          BraidedCategory.braiding_tensor_left_inv]
        monoidal
    _ = (Δ[X] ≫ X ◁ Δ[X] ≫ (α_ X X X).inv) ≫
        ((β_ X X).inv ≫ X ◁ I.antiInv ≫ μ[X]) ▷ X := by
        rw [Iso.inv_hom_id]
        monoidal
    _ = Δ[X] ≫ (Δ[X] ≫ (β_ X X).inv ≫ X ◁ I.antiInv ≫ μ[X]) ▷ X := by
        rw [ComonObj.comul_assoc_assoc]
        monoidal
    _ = (Δ[X] ≫ ε[X] ▷ X) ≫ η[X] ▷ X := by
        rw [I.comul_antiInv_mul, comp_whiskerRight, Category.assoc]
    _ = _ := by rw [ComonObj.counit_comul]

/-- Two pairs multiplied, the second times an element on its first leg, are associative. -/
theorem tensorμ_mul_mul :
    (X ⊗ X) ◁ ((α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ μ[X] ▷ X) ≫
        tensorμ X X X X ≫ (μ[X] ⊗ₘ μ[X]) =
      (α_ (X ⊗ X) (X ⊗ X) X).inv ≫ (tensorμ X X X X ≫ (μ[X] ⊗ₘ μ[X])) ▷ X ≫ (α_ X X X).hom ≫
        X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ μ[X] ▷ X := by
  have n1 := BraidedCategory.braiding_naturality_right X μ[X]
  rw [BraidedCategory.braiding_tensor_right_hom] at n1
  have n2 := BraidedCategory.braiding_naturality_left μ[X] X
  rw [BraidedCategory.braiding_tensor_left_hom] at n2
  calc _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ (X ◁ (β_ X X).hom) ⊗≫ X ◁ (X ◁ μ[X] ≫ (β_ X X).hom) ▷ X ⊗≫
        (μ[X] ▷ (X ⊗ X) ≫ X ◁ μ[X]) := by
        simp only [tensorμ, tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ ((X ⊗ X) ◁ (β_ X X).hom ≫ (β_ X X).hom ▷ (X ⊗ X))) ⊗≫
        X ◁ X ◁ (β_ X X).hom ▷ X ⊗≫ (X ◁ μ[X] ≫ μ[X]) ▷ (X ⊗ X) ⊗≫ X ◁ μ[X] := by
        rw [n1]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (β_ X X).hom ▷ (X ⊗ X) ⊗≫
        (X ⊗ X) ◁ (X ◁ (β_ X X).hom ⊗≫ (β_ X X).hom ▷ X) ⊗≫
        (μ[X] ▷ X ≫ μ[X]) ▷ (X ⊗ X) ⊗≫ X ◁ μ[X] := by
        have m : X ◁ μ[X] ≫ μ[X] = (α_ X X X).inv ≫ μ[X] ▷ X ≫ μ[X] := by simp
        rw [whisker_exchange, m]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (β_ X X).hom ▷ (X ⊗ X) ⊗≫
        ((X ⊗ X) ◁ (X ◁ (β_ X X).hom ⊗≫ (β_ X X).hom ▷ X) ≫ μ[X] ▷ ((X ⊗ X) ⊗ X)) ⊗≫
        (μ[X] ▷ (X ⊗ X) ≫ X ◁ μ[X]) := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (β_ X X).hom ▷ (X ⊗ X) ⊗≫ μ[X] ▷ ((X ⊗ X) ⊗ X) ⊗≫
        X ◁ (X ◁ (β_ X X).hom ⊗≫ (β_ X X).hom ▷ X ⊗≫ X ◁ μ[X]) ⊗≫ μ[X] ▷ X := by
        rw [whisker_exchange, ← whisker_exchange (f := μ[X]) (g := μ[X])]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (β_ X X).hom ▷ (X ⊗ X) ⊗≫ μ[X] ▷ ((X ⊗ X) ⊗ X) ⊗≫
        X ◁ (μ[X] ▷ X ≫ (β_ X X).hom) ⊗≫ μ[X] ▷ X := by
        rw [n2]
        monoidal
    _ = _ := by
        simp only [tensorμ, tensorHom_def]
        monoidal

/-- An element multiplied on the second leg of the coevaluation is its inverse antipode
multiplied on the first, passing the second leg. -/
theorem coev_slide :
    (λ_ X).inv ≫ I.coev ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ[X] =
      I.antiInv ≫ (λ_ X).inv ≫ I.coev ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫
        (α_ X X X).inv ≫ μ[X] ▷ X := by
  have key := I.unit_whiskerRight_eq
  calc (λ_ X).inv ≫ I.coev ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ[X]
    _ = 𝟙 _ ⊗≫ I.coev ▷ X ⊗≫ X ◁ μ[X] := by monoidal
    _ = 𝟙 _ ⊗≫ (I.coev ▷ X) ⊗≫ ((X ⊗ X) ◁ ((λ_ X).inv ≫ η[X] ▷ X)) ≫
        tensorμ X X X X ≫ (μ[X] ⊗ₘ μ[X]) := by
        have e : (X ◁ η[X] : X ⊗ 𝟙_ C ⟶ X ⊗ X) ≫ μ[X] = (ρ_ X).hom := MonObj.mul_one X
        have n : X ◁ (η[X] : 𝟙_ C ⟶ X) ≫ (β_ X X).hom =
            (ρ_ X).hom ≫ (λ_ X).inv ≫ η[X] ▷ X := by
          rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right,
            Category.assoc]
        symm
        calc _ = 𝟙 _ ⊗≫ I.coev ▷ X ⊗≫ X ◁ (X ◁ η[X] ≫ (β_ X X).hom) ▷ X ⊗≫
              (μ[X] ▷ (X ⊗ X) ≫ X ◁ μ[X]) := by
              simp only [tensorμ, tensorHom_def]
              monoidal
          _ = 𝟙 _ ⊗≫ I.coev ▷ X ⊗≫ (X ◁ η[X] ≫ μ[X]) ▷ (X ⊗ X) ⊗≫ X ◁ μ[X] := by
              rw [n]
              monoidal
          _ = _ := by
              rw [e]
              monoidal
    _ = 𝟙 _ ⊗≫ (I.coev ▷ X ≫ (X ⊗ X) ◁ (Δ[X] ≫ (β_ X X).inv ≫ (Δ[X] ⊗ₘ I.antiInv))) ⊗≫
        (X ⊗ X) ◁ (X ◁ (β_ X X).hom ⊗≫ μ[X] ▷ X) ≫ tensorμ X X X X ≫ (μ[X] ⊗ₘ μ[X]) := by
        rw [key]
        monoidal
    _ = Δ[X] ≫ (β_ X X).inv ≫
        ((λ_ X).inv ≫ (I.coev ⊗ₘ Δ[X]) ≫ tensorμ X X X X ≫ (μ[X] ⊗ₘ μ[X])) ▷ X ⊗≫
        X ◁ (X ◁ I.antiInv ≫ (β_ X X).hom) ⊗≫ μ[X] ▷ X := by
        have n := whisker_exchange I.coev (Δ[X] ≫ (β_ X X).inv ≫ (Δ[X] ⊗ₘ I.antiInv))
        rw [← n]
        calc _ = (λ_ X).inv ≫ 𝟙_ C ◁ (Δ[X] ≫ (β_ X X).inv ≫ (Δ[X] ⊗ₘ I.antiInv)) ≫
              I.coev ▷ ((X ⊗ X) ⊗ X) ≫
              (X ⊗ X) ◁ ((α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ μ[X] ▷ X) ≫
                tensorμ X X X X ≫ (μ[X] ⊗ₘ μ[X]) := by monoidal
          _ = Δ[X] ≫ (β_ X X).inv ≫ (λ_ (X ⊗ X)).inv ≫ (α_ (𝟙_ C) X X).inv ≫
              ((𝟙_ C ◁ Δ[X] ≫ I.coev ▷ (X ⊗ X)) ≫ tensorμ X X X X ≫
                (μ[X] ⊗ₘ μ[X])) ▷ X ⊗≫
              (((X ⊗ X) ◁ I.antiInv)) ⊗≫ X ◁ (β_ X X).hom ⊗≫ μ[X] ▷ X := by
              rw [tensorμ_mul_mul, tensorHom_def Δ[X] I.antiInv]
              calc _ = Δ[X] ≫ (β_ X X).inv ≫ (λ_ (X ⊗ X)).inv ≫ (α_ (𝟙_ C) X X).inv ≫
                    (𝟙_ C ◁ Δ[X]) ▷ X ≫ ((𝟙_ C ⊗ (X ⊗ X)) ◁ I.antiInv ≫
                      (I.coev ▷ (X ⊗ X) ≫ tensorμ X X X X ≫ (μ[X] ⊗ₘ μ[X])) ▷ X) ⊗≫
                    X ◁ (β_ X X).hom ⊗≫ μ[X] ▷ X := by monoidal
                _ = _ := by
                  rw [whisker_exchange]
                  monoidal
          _ = _ := by
              rw [tensorHom_def' I.coev Δ[X]]
              monoidal
    _ = (Δ[X] ≫ (β_ X X).inv ≫ ε[X] ▷ X) ≫ I.coev ▷ X ⊗≫
        X ◁ (X ◁ I.antiInv ≫ (β_ X X).hom) ⊗≫ μ[X] ▷ X := by
        rw [I.coev_mul_comul]
        monoidal
    _ = (λ_ X).inv ≫ (I.coev ▷ X ≫ (X ⊗ X) ◁ I.antiInv) ⊗≫ X ◁ (β_ X X).hom ⊗≫ μ[X] ▷ X := by
        rw [← BraidedCategory.braiding_inv_naturality_right, ComonObj.comul_counit_assoc,
          braiding_inv_tensorUnit_left]
        monoidal
    _ = _ := by
        rw [← whisker_exchange]
        monoidal

/-- The evaluation through the inverse antipode. -/
theorem ev_eq : I.ev = (β_ X X).inv ≫ X ◁ I.antiInv ≫ μ[X] ≫ I.lam := by
  calc I.ev = X ◁ 𝒮[X] ≫ (μ[X] ≫ I.antiInv) ≫ I.lam := by simp [ev]
    _ = _ := by
        rw [I.mul_antiInv]
        simp only [Category.assoc]
        rw [← id_tensorHom, BraidedCategory.braiding_inv_naturality_assoc,
          tensorHom_comp_tensorHom_assoc, antipode_antiInv, Category.id_comp, id_tensorHom]

/-- The second zigzag, `(e3')`. -/
theorem zigzag_left :
    (ρ_ X).inv ≫ X ◁ I.coev ≫ (α_ X X X).inv ≫ I.ev ▷ X ≫ (λ_ X).hom = 𝟙 X := by
  calc _ = 𝟙 _ ⊗≫ X ◁ I.coev ⊗≫ (β_ X X).inv ▷ X ⊗≫
        ((X ◁ I.antiInv ≫ μ[X]) ≫ I.lam) ▷ X ⊗≫ 𝟙 _ := by
        rw [I.ev_eq]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ I.coev ≫ (β_ (X ⊗ X) X).inv) ⊗≫ X ◁ (β_ X X).hom ⊗≫
        ((X ◁ I.antiInv ≫ μ[X]) ≫ I.lam) ▷ X ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_tensor_left_inv]
        symm
        calc _ = 𝟙 _ ⊗≫ X ◁ I.coev ⊗≫ (β_ X X).inv ▷ X ⊗≫
              X ◁ ((β_ X X).inv ≫ (β_ X X).hom) ⊗≫
              ((X ◁ I.antiInv ≫ μ[X]) ≫ I.lam) ▷ X ⊗≫ 𝟙 _ := by monoidal
          _ = _ := by
              rw [Iso.inv_hom_id]
              monoidal
    _ = 𝟙 _ ⊗≫ I.coev ▷ X ⊗≫ X ◁ ((β_ X X).hom ≫ I.antiInv ▷ X) ⊗≫
        (μ[X] ≫ I.lam) ▷ X ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_inv_naturality_right, braiding_inv_tensorUnit_left]
        monoidal
    _ = 𝟙 _ ⊗≫ (I.coev ▷ X ≫ (X ⊗ X) ◁ I.antiInv) ⊗≫ X ◁ (β_ X X).hom ⊗≫
        μ[X] ▷ X ⊗≫ I.lam ▷ X ⊗≫ 𝟙 _ := by
        rw [← BraidedCategory.braiding_naturality_right]
        monoidal
    _ = (I.antiInv ≫ (λ_ X).inv ≫ I.coev ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫
        (α_ X X X).inv ≫ μ[X] ▷ X) ≫ I.lam ▷ X ≫ (λ_ X).hom := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ I.coev ▷ X ⊗≫ (X ◁ μ[X] ≫ I.lam ▷ X) ⊗≫ 𝟙 _ := by
        rw [← I.coev_slide]
        monoidal
    _ = 𝟙 _ ⊗≫ (I.coev ≫ I.lam ▷ X ≫ (λ_ X).hom) ▷ X ⊗≫ μ[X] := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ := by
        rw [coev, Category.assoc, I.comul_lam', Lam_lam_assoc]
        calc _ = (λ_ X).inv ≫ η[X] ▷ X ≫ μ[X] := by monoidal
          _ = _ := by rw [MonObj.one_mul, Iso.inv_hom_id]

end Integrals

end HandleCalculus
