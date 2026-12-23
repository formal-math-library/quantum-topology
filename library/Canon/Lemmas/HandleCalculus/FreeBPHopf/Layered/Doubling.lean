/-
The doubling of a chord: the coproduct followed by the inverse braiding.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.Linearity

/-!
# The two copies of a doubled chord

A doubled chord carries the coproduct followed by the inverse braiding.  This is coassociative, has
the counit on both sides and the integral form of either copy, and is fixed by the exchange of the
copies, as the crossing past the adjoint module fixes the coproduct.

## Main results

* `HandleCalculus.FreeBP.comul_braidingInv_assoc`: coassociativity.
* `RibbonData.comul_cross_adjoint`: the crossing past the adjoint module fixes the coproduct.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.BPHopfObj
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.FreeBP

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}

section

variable [ComonObj X]

/-- The coproduct followed by the inverse braiding is coassociative. -/
theorem comul_braidingInv_assoc :
    (Δ[X] ≫ (β_ X X).inv) ≫ (Δ[X] ≫ (β_ X X).inv) ▷ X ≫ (α_ X X X).hom =
      (Δ[X] ≫ (β_ X X).inv) ≫ X ◁ (Δ[X] ≫ (β_ X X).inv) := by
  have e₁ : (β_ X X).inv ≫ (Δ[X] ≫ (β_ X X).inv) ▷ X ≫ (α_ X X X).hom = 𝟙 _ ⊗≫
      X ◁ Δ[X] ⊗≫ X ◁ (β_ X X).inv ⊗≫ (β_ X X).inv ▷ X ⊗≫ X ◁ (β_ X X).inv := by
    rw [← BraidedCategory.braiding_inv_naturality_right_assoc,
      BraidedCategory.braiding_tensor_left_inv]
    monoidal
  have e₂ : (β_ X X).inv ≫ X ◁ (Δ[X] ≫ (β_ X X).inv) = 𝟙 _ ⊗≫
      Δ[X] ▷ X ⊗≫ (β_ X X).inv ▷ X ⊗≫ X ◁ (β_ X X).inv ⊗≫ (β_ X X).inv ▷ X ⊗≫ 𝟙 _ := by
    rw [← BraidedCategory.braiding_inv_naturality_left, BraidedCategory.braiding_tensor_right_inv]
    monoidal
  have e₃ := BraidedCategory.braiding_inv_naturality_right (X := X) (f := (β_ X X).inv)
  rw [BraidedCategory.braiding_tensor_left_inv] at e₃
  simp only [Category.assoc]
  rw [e₁, e₂]
  calc _ = 𝟙 _ ⊗≫ (Δ[X] ≫ X ◁ Δ[X]) ⊗≫
        (X ◁ (β_ X X).inv ≫ ((α_ X X X).inv ≫ (β_ X X).inv ▷ X ≫ (α_ X X X).hom ≫
          X ◁ (β_ X X).inv ≫ (α_ X X X).inv)) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
        rw [e₃, ComonObj.comul_assoc]
        monoidal

/-- The counit on the first copy. -/
theorem comul_braidingInv_counit_left :
    (Δ[X] ≫ (β_ X X).inv) ≫ ε[X] ▷ X ≫ (λ_ X).hom = 𝟙 X := by
  rw [Category.assoc, ← BraidedCategory.braiding_inv_naturality_right_assoc,
    ComonObj.comul_counit_assoc, braiding_inv_tensorUnit_left]
  simp

/-- The counit on the second copy. -/
theorem comul_braidingInv_counit_right :
    (Δ[X] ≫ (β_ X X).inv) ≫ X ◁ ε[X] ≫ (ρ_ X).hom = 𝟙 X := by
  rw [Category.assoc, ← BraidedCategory.braiding_inv_naturality_left_assoc,
    ComonObj.counit_comul_assoc, braiding_inv_tensorUnit_right]
  simp

end

variable [HopfObj X]

/-- The doubled unit. -/
theorem one_comul_braidingInv :
    η[X] ≫ Δ[X] ≫ (β_ X X).inv = η[X] ≫ (ρ_ X).inv ≫ X ◁ η[X] := by
  rw [reassoc_of% (BimonObj.one_comul (M := X)), MonObj.tensorObj.one_def, Category.assoc,
    BraidedCategory.braiding_inv_naturality, braiding_inv_tensorUnit_left, tensorHom_def,
    rightUnitor_inv_naturality_assoc]
  monoidal

/-- The inner copy closed. -/
theorem comul_braidingInv_lam (I : Integrals X) :
    (Δ[X] ≫ (β_ X X).inv) ≫ X ◁ I.lam ≫ (ρ_ X).hom = I.lam ≫ η[X] := by
  rw [Category.assoc, ← BraidedCategory.braiding_inv_naturality_left_assoc,
    braiding_inv_tensorUnit_right, ← I.comul_lam']
  simp

namespace RibbonData

variable (K : RibbonData X)

/-- The crossing past the algebra multiplies a coproduct by the copairing. -/
theorem comul_cross_mul : Δ[X] ≫ K.cross μ[X] = Δ[X] ≫ rightMul K.w := by
  rw [cross, K.comul_braidingInv_wind, ← K.comul_mul_w, rightMul, tensorHom_def]
  simp

/-- The crossing past the adjoint module fixes a coproduct. -/
theorem comul_cross_adjoint : Δ[X] ≫ K.cross (adjointAct X) = Δ[X] := by
  rw [K.cross_adjoint, K.rightMul_cross, reassoc_of% K.comul_cross_mul, K.rightMul_w_inv,
    Category.comp_id]

/-- Exchanging the copies of a doubled chord changes nothing. -/
theorem comul_braidingInv_twist :
    (Δ[X] ≫ (β_ X X).inv) ≫ wind K.w (adjointAct X) ≫ (β_ X X).inv = Δ[X] ≫ (β_ X X).inv := by
  have h := K.comul_cross_adjoint
  rw [cross] at h
  rw [Category.assoc, reassoc_of% h]

end RibbonData

end HandleCalculus.FreeBP
