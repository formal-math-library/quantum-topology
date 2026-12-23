/-
The coactions of the copairing of a BP Hopf algebra, and the copairing against the integrals.
-/
import Canon.Lemmas.FurtherTheory.BPHopf.RibbonIdentities
import Canon.Lemmas.FurtherTheory.BPHopf.Symmetry

/-!
# The coactions and the duality of a BP Hopf algebra

The copairing of a BP Hopf algebra gives a left and a right comodule structure.  A strand that
meets either leg of the copairing in the evaluation has the same image.

## Main results

* `FurtherTheory.BP.leftCoaction_comul`, `FurtherTheory.BP.rightCoaction_comul`: the coactions are
  coassociative.
* `FurtherTheory.BP.rightCoaction_eq`, `FurtherTheory.BP.leftCoaction_eq`: the coactions through
  the coproduct and the ribbon morphism.
* `FurtherTheory.BP.coev_ribbon_whiskerRight`, `FurtherTheory.BP.copairing_ev`: the ribbon
  morphism and the copairing slide over the coevaluation and the evaluation.
* `FurtherTheory.BP.copairing_ribbon_integral`: the integral form on a leg of the copairing.
-/

universe v u

open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped MonObj ComonObj HopfObj

namespace FurtherTheory.BP

open BPHopfObj HandleCalculus HandleCalculus.BP

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}
  (H : BPHopfObj X)

/-- The left coaction is counital. -/
theorem leftCoaction_counit : letI := H.hopf
    leftCoaction H.copairing ≫ ε[X] ▷ X ≫ (λ_ X).hom = 𝟙 X := by
  let := H.hopf
  calc _ = 𝟙 _ ⊗≫ H.copairing ▷ X ⊗≫ (X ◁ μ[X] ≫ ε[X] ▷ X) ⊗≫ 𝟙 _ := by
        rw [leftCoaction]
        monoidal
    _ = 𝟙 _ ⊗≫ (H.copairing ≫ ε[X] ▷ X ≫ (λ_ X).hom) ▷ X ≫ μ[X] := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [copairing_counit_left, MonObj.one_mul]
        monoidal

/-- The left coaction is coassociative. -/
theorem leftCoaction_comul : letI := H.hopf
    leftCoaction H.copairing ≫ Δ[X] ▷ X ≫ (α_ X X X).hom =
      leftCoaction H.copairing ≫ X ◁ leftCoaction H.copairing := by
  let := H.hopf
  calc _ = 𝟙 _ ⊗≫ H.copairing ▷ X ⊗≫ (X ◁ μ[X] ≫ Δ[X] ▷ X) ⊗≫ 𝟙 _ := by
        rw [leftCoaction]
        monoidal
    _ = 𝟙 _ ⊗≫ (H.copairing ≫ Δ[X] ▷ X ≫ (α_ X X X).hom) ▷ X ⊗≫ X ◁ X ◁ μ[X] := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ H.copairing ▷ X ⊗≫ X ◁ H.copairing ▷ (X ⊗ X) ⊗≫
        X ◁ X ◁ (μ[X] ▷ X ≫ μ[X]) := by
        rw [copairing_comul']
        monoidal
    _ = 𝟙 _ ⊗≫ H.copairing ▷ X ⊗≫ X ◁ (H.copairing ▷ (X ⊗ X) ≫ (X ⊗ X) ◁ μ[X]) ⊗≫
        X ◁ X ◁ μ[X] := by
        rw [MonObj.mul_assoc]
        monoidal
    _ = _ := by
        rw [← whisker_exchange, leftCoaction]
        monoidal

/-- The right coaction is counital. -/
theorem rightCoaction_counit : letI := H.hopf
    rightCoaction H.copairing ≫ X ◁ ε[X] ≫ (ρ_ X).hom = 𝟙 X :=
  congrArg Quiver.Hom.unmop (leftCoaction_counit (mirror H))

/-- The right coaction is coassociative. -/
theorem rightCoaction_comul : letI := H.hopf
    rightCoaction H.copairing ≫ X ◁ Δ[X] ≫ (α_ X X X).inv =
      rightCoaction H.copairing ≫ rightCoaction H.copairing ▷ X :=
  congrArg Quiver.Hom.unmop (leftCoaction_comul (mirror H))

/-- `(e10)`: the ribbon morphism slides over the coevaluation. -/
theorem coev_ribbon_whiskerRight : letI := H.hopf
    (integrals H).coev ≫ H.ribbon.hom ▷ X = (integrals H).coev ≫ X ◁ H.ribbon.hom := by
  let := H.hopf
  let _ := (integrals H).exactPairing
  have h : Pivotal.rightMate X X X X H.ribbon.hom = H.ribbon.hom :=
    Pivotal.eq_of_whiskerRight_comp_evaluation_eq (X := X) (X' := X)
      ((Pivotal.rightMate_evaluation X X X X H.ribbon.hom).trans (ribbon_whiskerRight_ev H).symm)
  have h' := Pivotal.coevaluation_rightMate X X X X H.ribbon.hom
  rw [h] at h'
  exact h'.symm

/-- The inverse crossing of the legs of the copairing is the square of the antipode on a leg. -/
theorem copairing_braiding_inv : letI := H.hopf
    H.copairing ≫ (β_ X X).inv = H.copairing ≫ (𝒮[X] ≫ 𝒮[X]) ▷ X := by
  let := H.hopf
  nth_rewrite 1 [← copairing_reversal H]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [tensorHom_def', ← reassoc_of% (copairing_antipode H), comp_whiskerRight]

/-- The square of the antipode can be on either leg of the copairing. -/
theorem copairing_antipode_antipode : letI := H.hopf
    H.copairing ≫ (𝒮[X] ≫ 𝒮[X]) ▷ X = H.copairing ≫ X ◁ (𝒮[X] ≫ 𝒮[X]) := by
  let := H.hopf
  rw [comp_whiskerRight, reassoc_of% (copairing_antipode H), whisker_exchange,
    reassoc_of% (copairing_antipode H), whiskerLeft_comp]

/-- A strand that meets the left leg of the copairing in the evaluation has the image of one that
meets the right leg. -/
theorem copairing_ev : letI := H.hopf
    (ρ_ X).inv ≫ X ◁ H.copairing ≫ (α_ X X X).inv ≫ (integrals H).ev ▷ X ≫ (λ_ X).hom =
      (λ_ X).inv ≫ H.copairing ▷ X ≫ (α_ X X X).hom ≫ X ◁ (integrals H).ev ≫ (ρ_ X).hom := by
  let := H.hopf
  set e := (integrals H).ev with he
  have hw : H.copairing ≫ X ◁ (𝒮[X] ≫ 𝒮[X]) ≫ (β_ X X).hom = H.copairing := by
    rw [← reassoc_of% (copairing_antipode_antipode H), ← reassoc_of% (copairing_braiding_inv H),
      Iso.inv_hom_id, Category.comp_id]
  have hl : X ◁ e ≫ (ρ_ X).hom = (β_ X (X ⊗ X)).hom ≫ e ▷ X ≫ (λ_ X).hom := by
    rw [← BraidedCategory.braiding_naturality_right_assoc, braiding_tensorUnit_right]
    simp
  have hr : (λ_ X).inv ≫ H.copairing ▷ X =
      (ρ_ X).inv ≫ X ◁ H.copairing ≫ (β_ (X ⊗ X) X).inv := by
    rw [BraidedCategory.braiding_inv_naturality_right, braiding_inv_tensorUnit_left]
    simp
  have hs : X ◁ (β_ X X).inv ≫ X ◁ e = X ◁ X ◁ (𝒮[X] ≫ 𝒮[X]) ≫ X ◁ e := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, (integrals H).braiding_inv_ev,
      (integrals H).antipode_sq_whiskerRight_ev]
  rw [reassoc_of% hr, BraidedCategory.braiding_tensor_left_inv]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hs]
  set f := 𝒮[X] ≫ 𝒮[X]
  have hx : X ◁ X ◁ f ≫ (α_ X X X).inv ≫ (β_ X X).hom ▷ X =
      (α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫ (X ⊗ X) ◁ f := by
    rw [← whisker_exchange, associator_inv_naturality_right_assoc]
  nth_rewrite 1 [← hw]
  rw [hl, BraidedCategory.braiding_tensor_right_hom]
  simp only [Category.assoc]
  rw [reassoc_of% hx, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc,
    associator_naturality_right_assoc, Iso.inv_hom_id_assoc]
  simp only [whiskerLeft_comp, Category.assoc]

/-- `(p11)`: the integral form with the ribbon morphism on the right leg of the copairing. -/
theorem copairing_ribbon_integral : letI := H.hopf
    H.copairing ≫ X ◁ (H.ribbon.hom ≫ H.integral) ≫ (ρ_ X).hom =
      (η[X] ≫ H.ribbon.hom ≫ H.integral) ≫ η[X] ≫ H.ribbon.inv := by
  let := H.hopf
  have e : (H.ribbon.inv ⊗ₘ (H.ribbon.inv ≫ 𝒮[X])) ≫ X ◁ (H.ribbon.hom ≫ H.integral) =
      X ◁ H.integral ≫ H.ribbon.inv ▷ 𝟙_ C := by
    rw [← id_tensorHom, ← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, ribbonInv_antipode, Category.assoc, Iso.inv_hom_id_assoc,
      H.antipode_integral]
    simp
  rw [copairing_eq_antipode]
  simp only [Category.assoc]
  rw [reassoc_of% e, rightUnitor_naturality, reassoc_of% H.comul_integral]

/-- The integral form with the inverse ribbon morphism on the right leg of the copairing. -/
theorem copairing_ribbonInv_integral : letI := H.hopf
    H.copairing ≫ X ◁ (H.ribbon.inv ≫ H.integral) ≫ (ρ_ X).hom =
      (η[X] ≫ H.ribbon.inv ≫ H.integral) ≫ η[X] ≫ H.ribbon.hom := by
  let := H.hopf
  have e : (H.ribbon.hom ⊗ₘ H.ribbon.hom) ≫ X ◁ (H.ribbon.inv ≫ H.integral) =
      X ◁ H.integral ≫ H.ribbon.hom ▷ 𝟙_ C := by
    rw [← id_tensorHom, ← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, Iso.hom_inv_id_assoc]
    simp
  rw [H.copairing_eq]
  simp only [Category.assoc]
  rw [reassoc_of% e, rightUnitor_naturality, reassoc_of% H.comul_integral]

/-- The product with an element, followed by the coproduct and the antipode on the second part. -/
theorem mul_comul_antipode [HopfObj X] (p : 𝟙_ C ⟶ X) :
    Δ[X] ≫ ((ρ_ X).inv ≫ X ◁ p ≫ μ[X] ≫ Δ[X]) ▷ X ≫ (α_ X X X).hom ≫ X ◁ (𝒮[X] ▷ X ≫ μ[X]) =
      (ρ_ X).inv ≫ X ◁ (p ≫ Δ[X] ≫ X ◁ 𝒮[X]) ≫ (α_ X X X).inv ≫ μ[X] ▷ X := by
  have m : μ[X] ▷ X ≫ μ[X] = (α_ X X X).hom ≫ X ◁ μ[X] ≫ μ[X] := MonObj.mul_assoc X
  have hS : μ[X] ≫ 𝒮[X] = (β_ X X).hom ≫ (𝒮[X] ⊗ₘ 𝒮[X]) ≫ μ[X] := by
    rw [HopfObj.mul_antipode, BraidedCategory.braiding_naturality_assoc]
  have hΔ : Δ[X] ≫ Δ[X] ▷ X = Δ[X] ≫ X ◁ Δ[X] ≫ (α_ X X X).inv := by
    rw [ComonObj.comul_assoc_assoc, Iso.hom_inv_id, Category.comp_id]
  have hb : X ◁ (p ≫ Δ[X]) ≫ (β_ X (X ⊗ X)).hom = (ρ_ X).hom ≫ (λ_ X).inv ≫ (p ≫ Δ[X]) ▷ X := by
    rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ Δ[X] ⊗≫ (Δ[X] ▷ 𝟙_ C ≫ (X ⊗ X) ◁ (p ≫ Δ[X])) ▷ X ⊗≫
        X ◁ (β_ X X).hom ▷ (X ⊗ X) ⊗≫ μ[X] ▷ (X ⊗ X ⊗ X) ⊗≫ X ◁ ((μ[X] ≫ 𝒮[X]) ▷ X ≫ μ[X]) := by
        rw [BimonObj.mul_comul, tensorHom_def Δ[X], tensorHom_def μ[X], tensorμ]
        have e : X ◁ p ≫ Δ[X] ▷ X ≫ (X ⊗ X) ◁ Δ[X] = Δ[X] ▷ 𝟙_ C ≫ (X ⊗ X) ◁ (p ≫ Δ[X]) := by
          rw [whisker_exchange_assoc, whiskerLeft_comp]
        simp only [Category.assoc]
        rw [reassoc_of% e]
        monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ⊗≫ Δ[X] ▷ X ⊗≫ (X ⊗ X) ◁ (p ≫ Δ[X]) ▷ X ⊗≫ X ◁ (β_ X X).hom ▷ (X ⊗ X) ⊗≫
        (μ[X] ▷ ((X ⊗ X) ⊗ X) ≫ X ◁ ((β_ X X).hom ≫ (𝒮[X] ⊗ₘ 𝒮[X])) ▷ X) ⊗≫
          X ◁ (μ[X] ▷ X ≫ μ[X]) := by
        rw [hS]
        monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ⊗≫ Δ[X] ▷ X ⊗≫ X ◁ (X ◁ (p ≫ Δ[X]) ≫ (β_ X (X ⊗ X)).hom) ▷ X ⊗≫
        X ◁ X ◁ (𝒮[X] ⊗ₘ 𝒮[X]) ▷ X ⊗≫ μ[X] ▷ (X ⊗ (X ⊗ X)) ⊗≫ X ◁ X ◁ μ[X] ⊗≫ X ◁ μ[X] := by
        rw [m, ← whisker_exchange, BraidedCategory.braiding_tensor_right_hom]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ Δ[X] ▷ X) ⊗≫ X ◁ (p ≫ Δ[X]) ▷ (X ⊗ X) ⊗≫
        X ◁ X ◁ (𝒮[X] ⊗ₘ 𝒮[X]) ▷ X ⊗≫ μ[X] ▷ (X ⊗ (X ⊗ X)) ⊗≫ X ◁ X ◁ μ[X] ⊗≫ X ◁ μ[X] := by
        rw [hb]
        monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ⊗≫ X ◁ Δ[X] ⊗≫ X ◁ (p ≫ Δ[X]) ▷ (X ⊗ X) ⊗≫ X ◁ X ◁ X ◁ 𝒮[X] ▷ X ⊗≫
        ((X ⊗ X) ◁ (𝒮[X] ▷ (X ⊗ X) ≫ X ◁ μ[X]) ≫ μ[X] ▷ (X ⊗ X)) ⊗≫ X ◁ μ[X] := by
        rw [hΔ, tensorHom_def' 𝒮[X] 𝒮[X], whiskerLeft_comp, Category.assoc,
          whisker_exchange μ[X]]
        monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ⊗≫ X ◁ Δ[X] ⊗≫ X ◁ ((p ≫ Δ[X]) ▷ (X ⊗ X) ≫ (X ⊗ X) ◁ (𝒮[X] ▷ X ≫ μ[X])) ⊗≫
        X ◁ X ◁ 𝒮[X] ▷ X ⊗≫ μ[X] ▷ (X ⊗ X) ⊗≫ X ◁ μ[X] := by
        rw [← whisker_exchange 𝒮[X]]
        monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ⊗≫ X ◁ (Δ[X] ≫ 𝒮[X] ▷ X ≫ μ[X]) ⊗≫ X ◁ (p ≫ Δ[X] ≫ X ◁ 𝒮[X]) ▷ X ⊗≫
        μ[X] ▷ (X ⊗ X) ⊗≫ X ◁ μ[X] := by
        rw [← whisker_exchange (p ≫ Δ[X])]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ X ◁ ε[X]) ⊗≫ X ◁ (𝟙_ C ◁ η[X] ≫ (p ≫ Δ[X] ≫ X ◁ 𝒮[X]) ▷ X) ⊗≫
        μ[X] ▷ (X ⊗ X) ⊗≫ X ◁ μ[X] := by
        rw [HopfObj.antipode_left]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (p ≫ Δ[X] ≫ X ◁ 𝒮[X]) ⊗≫ ((X ⊗ X) ◁ X ◁ η[X] ≫ μ[X] ▷ (X ⊗ X)) ⊗≫
        X ◁ μ[X] := by
        rw [ComonObj.comul_counit, whisker_exchange (p ≫ _)]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (p ≫ Δ[X] ≫ X ◁ 𝒮[X]) ⊗≫ μ[X] ▷ (X ⊗ 𝟙_ C) ⊗≫ X ◁ (X ◁ η[X] ≫ μ[X]) := by
        rw [whisker_exchange μ[X]]
        monoidal
    _ = _ := by
        rw [MonObj.mul_one]
        monoidal

/-- The right coaction through the coproduct and the ribbon morphism. -/
theorem rightCoaction_eq : letI := H.hopf
    rightCoaction H.copairing = Δ[X] ≫ (H.ribbon.hom ≫ Δ[X]) ▷ X ≫ (α_ X X X).hom ≫
      X ◁ (𝒮[X] ▷ X ≫ μ[X]) ≫ (H.ribbon.inv ⊗ₘ H.ribbon.inv) := by
  let := H.hopf
  have hv : (ρ_ X).inv ≫ X ◁ (η[X] ≫ H.ribbon.hom) ≫ μ[X] = H.ribbon.hom := by
    rw [whiskerLeft_comp, Category.assoc, mul_ribbon', reassoc_of% (MonObj.mul_one X),
      Iso.inv_hom_id_assoc]
  have e : X ◁ (H.ribbon.inv ⊗ₘ (H.ribbon.inv ≫ 𝒮[X])) ≫ (α_ X X X).inv ≫ μ[X] ▷ X =
      X ◁ X ◁ 𝒮[X] ≫ (α_ X X X).inv ≫ μ[X] ▷ X ≫ (H.ribbon.inv ⊗ₘ H.ribbon.inv) := by
    calc _ = X ◁ X ◁ (H.ribbon.inv ≫ 𝒮[X]) ≫ (α_ X X X).inv ≫
          (X ◁ H.ribbon.inv ≫ μ[X]) ▷ X := by
          rw [tensorHom_def']
          monoidal
      _ = X ◁ X ◁ 𝒮[X] ≫ (α_ X X X).inv ≫ ((X ⊗ X) ◁ H.ribbon.inv ≫ μ[X] ▷ X) ≫
          H.ribbon.inv ▷ X := by
          rw [mul_ribbonInv', ribbonInv_antipode]
          monoidal
      _ = _ := by
          rw [whisker_exchange, tensorHom_def', Category.assoc]
  have h := mul_comul_antipode (η[X] ≫ H.ribbon.hom)
  rw [reassoc_of% hv] at h
  rw [rightCoaction, copairing_eq_antipode]
  simp only [whiskerLeft_comp, Category.assoc] at h ⊢
  rw [e, ← reassoc_of% h]

/-- The left coaction through the coproduct and the ribbon morphism. -/
theorem leftCoaction_eq : letI := H.hopf
    leftCoaction H.copairing = Δ[X] ≫ X ◁ (H.ribbon.hom ≫ Δ[X]) ≫ (α_ X X X).inv ≫
      (X ◁ 𝒮[X] ≫ μ[X]) ▷ X ≫ (H.ribbon.inv ⊗ₘ H.ribbon.inv) :=
  congrArg Quiver.Hom.unmop (rightCoaction_eq (mirror H))

end FurtherTheory.BP
