/-
Insertions of a multiplicative pair with antipodes.
-/
import Canon.Lemmas.HandleCalculus.BPHopf.Crossing

/-!
# Insertions of a multiplicative pair with antipodes

Two copies of a multiplicative pair, one with an antipode on each leg and one with an antipode on
the left leg only, cancel.  So the insertions that axiom `(r9)` of a BP Hopf algebra composes are
invertible.

## Main results

* `StatementNotions.pair_mul_pair`: the product of the two copies.
* `StatementNotions.braidingComposite_eq`: the composite of axiom `(r9)` in terms of insertions.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.BPHopfObj HandleCalculus HandleCalculus.BP
open scoped MonObj ComonObj HopfObj

namespace StatementNotions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}

/-- The under insertion of the unit is trivial. -/
theorem underAct_one [MonObj X] {a : X ⊗ X ⟶ X} (ha : η[X] ▷ X ≫ a = (λ_ X).hom) :
    underAct a ((λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[X])) = 𝟙 (X ⊗ X) := by
  simp only [underAct]
  calc _ = 𝟙 _ ⊗≫ η[X] ▷ (𝟙_ C ⊗ (X ⊗ X)) ⊗≫ X ◁ (η[X] ▷ X ≫ (β_ X X).inv) ▷ X ⊗≫
        (a ⊗ₘ μ[X]) := by
        rw [tensorHom_def η[X] η[X]]
        monoidal
    _ = 𝟙 _ ⊗≫ (η[X] ▷ X ⊗ₘ η[X] ▷ X) ≫ (a ⊗ₘ μ[X]) := by
        simp only [BraidedCategory.braiding_inv_naturality_left, braiding_inv_tensorUnit_right,
          tensorHom_def]
        monoidal
    _ = _ := by
        rw [tensorHom_comp_tensorHom, MonObj.one_mul, ha]
        monoidal

/-- Two copies of a multiplicative pair, with antipodes on the left legs and with maps inverse to
each other in the convolution algebra on the right legs, have the unit as their product. -/
theorem pair_mul_pair [HopfObj X] {w : 𝟙_ C ⟶ X ⊗ X}
    (hw : w ≫ X ◁ Δ[X] = w ≫ insertCopairing w ≫ μ[X] ▷ (X ⊗ X))
    (hε : w ≫ X ◁ ε[X] ≫ (ρ_ X).hom = η[X]) {k l : X ⟶ X}
    (hkl : Δ[X] ≫ (k ⊗ₘ l) ≫ μ[X] = ε[X] ≫ η[X]) :
    (λ_ (𝟙_ C)).inv ≫ ((w ≫ (𝒮[X] ⊗ₘ k)) ⊗ₘ (w ≫ (𝒮[X] ⊗ₘ l))) ⊗≫
        X ◁ (β_ X X).inv ▷ X ⊗≫ (μ[X] ⊗ₘ μ[X]) =
      (λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[X]) := by
  have hs : (𝒮[X] ⊗ₘ 𝒮[X]) ≫ μ[X] = (β_ X X).inv ≫ μ[X] ≫ 𝒮[X] := by
    rw [HopfObj.mul_antipode, BraidedCategory.braiding_naturality_assoc, Iso.inv_hom_id_assoc]
  have hl : w ≫ insertCopairing w ≫ (μ[X] ⊗ₘ ((k ⊗ₘ l) ≫ μ[X])) =
      (λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[X]) := by
    have h := congrArg (· ≫ X ◁ ((k ⊗ₘ l) ≫ μ[X])) hw
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp] at h
    rw [hkl, MonoidalCategory.whiskerLeft_comp] at h
    rw [tensorHom_def]
    refine h.symm.trans ?_
    calc w ≫ X ◁ ε[X] ≫ X ◁ η[X]
      _ = (w ≫ X ◁ ε[X] ≫ (ρ_ X).hom) ≫ (ρ_ X).inv ≫ X ◁ η[X] := by simp
      _ = _ := by
          rw [hε, tensorHom_def]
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
  calc _ = 𝟙 _ ⊗≫ (w ⊗ₘ w) ⊗≫ (((𝒮[X] ⊗ₘ k) ⊗ₘ (𝒮[X] ⊗ₘ l)) ≫
        (α_ X X (X ⊗ X)).hom ≫ X ◁ (α_ X X X).inv ≫ X ◁ (β_ X X).inv ▷ X ≫
          X ◁ (α_ X X X).hom ≫ (α_ X X (X ⊗ X)).inv) ⊗≫ (μ[X] ⊗ₘ μ[X]) := by
        rw [← tensorHom_comp_tensorHom]
        monoidal
    _ = 𝟙 _ ⊗≫ (w ⊗ₘ w) ⊗≫ X ◁ (β_ X X).inv ▷ X ⊗≫
        (((𝒮[X] ⊗ₘ 𝒮[X]) ≫ μ[X]) ⊗ₘ ((k ⊗ₘ l) ≫ μ[X])) := by
        rw [mid, ← tensorHom_comp_tensorHom]
        monoidal
    _ = 𝟙 _ ⊗≫ w ⊗≫ ((λ_ X).inv ≫ w ▷ X ≫ (β_ X (X ⊗ X)).inv) ▷ X ⊗≫
        ((μ[X] ≫ 𝒮[X]) ⊗ₘ ((k ⊗ₘ l) ≫ μ[X])) := by
        rw [hs, tensorHom_def' w w, BraidedCategory.braiding_tensor_right_inv,
          ← Category.id_comp ((k ⊗ₘ l) ≫ μ[X]), ← tensorHom_comp_tensorHom]
        monoidal
    _ = (w ≫ insertCopairing w ≫ (μ[X] ⊗ₘ ((k ⊗ₘ l) ≫ μ[X]))) ≫ 𝒮[X] ▷ X := by
        rw [hn, ← Category.comp_id ((k ⊗ₘ l) ≫ μ[X]), ← tensorHom_comp_tensorHom,
          tensorHom_id, Category.comp_id, insertCopairing]
        monoidal
    _ = _ := by
        rw [hl, Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id,
          HopfObj.one_antipode]

/-- The composite of axiom `(r9)` as a middle insertion, the inverse crossing and an under
insertion. -/
theorem braidingComposite_eq [HopfObj X] (I : Integrals X) {w : 𝟙_ C ⟶ X ⊗ X}
    (hw : w ≫ X ◁ Δ[X] = w ≫ insertCopairing w ≫ μ[X] ▷ (X ⊗ X))
    (hw' : w ≫ Δ[X] ▷ X ≫ (α_ X X X).hom = w ≫ ((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv) ▷ X ≫
      (α_ (X ⊗ X) X X).hom ≫ (α_ X X (X ⊗ X)).hom ≫ X ◁ X ◁ μ[X])
    (hr : w ≫ (𝒮[X] ⊗ₘ 𝒮[X]) ≫ (β_ X X).hom = w) :
    braidingComposite 𝒮[X] w =
      midAct I.adOp w ≫ (β_ X X).inv ≫ underAct I.adOp (w ≫ 𝒮[X] ▷ X) := by
  rw [midAct_adOp _ hw, underAct_adOp _ hw', braidingComposite_split,
    ← insert_rightUnder_braiding I hr]
  simp only [Category.assoc]

end StatementNotions
