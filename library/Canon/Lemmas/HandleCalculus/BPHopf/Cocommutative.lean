/-
Twisted and braided cocommutativity of BP Hopf algebras.
-/
import Canon.Lemmas.HandleCalculus.BPHopf.Crossing

/-!
# Cocommutativity of a BP Hopf algebra

By `(r8)` and the linearity of the ribbon morphism the monodromy of the reversed coproduct is the
product of the coproduct with the copairing on the left.  With the double crossing this makes
the adjoint action braided cocommutative, so the two adjoint actions agree.

## Main results

* `HandleCalculus.BP.comul_monodromy_left`: twisted cocommutativity.
* `HandleCalculus.BP.adOp_cocomm`: the action is braided cocommutative.
* `HandleCalculus.BP.adOp_eq`: the adjoint action through the inverse antipode is the adjoint one.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.BP

open CategoryTheory.BPHopfObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}
  (H : BPHopfObj X)

/-- The unit under the inverse ribbon morphism and the coproduct. -/
theorem one_ribbonInv_comul : letI := H.hopf
    η[X] ≫ H.ribbon.inv ≫ Δ[X] = H.copairing ≫ (H.ribbon.inv ⊗ₘ H.ribbon.inv) := by
  let := H.hopf
  rw [H.copairing_eq]
  simp only [Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id, id_tensorHom_id,
    Category.comp_id]

/-- The inverse ribbon morphism is linear for multiplication from the right. -/
theorem ribbonInv_mul : letI := H.hopf
    H.ribbon.inv ▷ X ≫ μ[X] = μ[X] ≫ H.ribbon.inv := by
  let := H.hopf
  rw [Iso.eq_comp_inv, Category.assoc, ← H.ribbon_mul, ← comp_whiskerRight_assoc,
    Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- Twisted cocommutativity, the copairing multiplying from the left. -/
theorem comul_monodromy_left : letI := H.hopf
    Δ[X] ≫ (β_ X X).inv ≫ monodromy H.copairing =
      (λ_ X).inv ≫ (H.copairing ⊗ₘ Δ[X]) ≫ tensorμ X X X X ≫ (μ[X] ⊗ₘ μ[X]) := by
  let := H.hopf
  rw [← cancel_mono (H.ribbon.inv ⊗ₘ H.ribbon.inv)]
  simp only [Category.assoc]
  rw [← H.ribbonInv_comul]
  calc H.ribbon.inv ≫ Δ[X]
    _ = (λ_ X).inv ≫ (η[X] ≫ H.ribbon.inv) ▷ X ≫ μ[X] ≫ Δ[X] := by
        rw [comp_whiskerRight_assoc, reassoc_of% (ribbonInv_mul H), MonObj.one_mul_assoc,
          Iso.inv_hom_id_assoc]
    _ = (λ_ X).inv ≫ ((η[X] ≫ H.ribbon.inv ≫ Δ[X]) ⊗ₘ Δ[X]) ≫ tensorμ X X X X ≫
        (μ[X] ⊗ₘ μ[X]) := by
        rw [BimonObj.mul_comul, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp,
          Category.assoc]
    _ = _ := by
        rw [one_ribbonInv_comul, ← Category.comp_id Δ[X], ← tensorHom_comp_tensorHom,
          ← id_tensorHom_id]
        simp only [Category.assoc]
        rw [tensorμ_natural_assoc, tensorHom_comp_tensorHom, tensorHom_id, ribbonInv_mul,
          ← tensorHom_comp_tensorHom]
        simp

section

variable [MonObj X] (a : X ⊗ X ⟶ X) (u : 𝟙_ C ⟶ X ⊗ X)

omit [BraidedCategory C] in
/-- A middle insertion after an action is the monodromy before it. -/
theorem act_midAct (ha : μ[X] ▷ X ≫ a = (α_ X X X).hom ≫ X ◁ a ≫ a) (f : X ⟶ X ⊗ X) :
    (f ▷ X ≫ (α_ X X X).hom ≫ X ◁ a) ≫ midAct a u =
      (f ≫ monodromy u) ▷ X ≫ (α_ X X X).hom ≫ X ◁ a := by
  have ha' : X ◁ a ≫ a = (α_ X X X).inv ≫ μ[X] ▷ X ≫ a := by rw [ha, Iso.inv_hom_id_assoc]
  calc _ = 𝟙 _ ⊗≫ f ▷ X ⊗≫ (X ◁ a ≫ ((ρ_ X).inv ≫ X ◁ u ≫ (α_ X X X).inv) ▷ X) ⊗≫
        μ[X] ▷ (X ⊗ X) ⊗≫ X ◁ a := by
        simp only [midAct, insertCopairing, tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ f ▷ X ⊗≫ ((ρ_ X).inv ≫ X ◁ u ≫ (α_ X X X).inv) ▷ (X ⊗ X) ⊗≫
        ((X ⊗ X) ◁ (X ◁ a) ≫ μ[X] ▷ (X ⊗ X)) ⊗≫ X ◁ a := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ f ▷ X ⊗≫ ((ρ_ X).inv ≫ X ◁ u ≫ (α_ X X X).inv) ▷ (X ⊗ X) ⊗≫
        μ[X] ▷ (X ⊗ (X ⊗ X)) ⊗≫ X ◁ (X ◁ a ≫ a) := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [ha']
        simp only [monodromy, insertCopairing, tensorHom_def]
        monoidal

/-- An over insertion after an action is the product of the coproducts before it. -/
theorem act_overAct (ha : μ[X] ▷ X ≫ a = (α_ X X X).hom ≫ X ◁ a ≫ a) (f : X ⟶ X ⊗ X) :
    (f ▷ X ≫ (α_ X X X).hom ≫ X ◁ a) ≫ overAct a u =
      ((λ_ X).inv ≫ (u ⊗ₘ f) ≫ tensorμ X X X X ≫ (μ[X] ⊗ₘ μ[X])) ▷ X ≫
        (α_ X X X).hom ≫ X ◁ a := by
  have ha' : X ◁ a ≫ a = (α_ X X X).inv ≫ μ[X] ▷ X ≫ a := by rw [ha, Iso.inv_hom_id_assoc]
  calc _ = 𝟙 _ ⊗≫ f ▷ X ⊗≫ (𝟙_ C ◁ (X ◁ a) ≫ u ▷ (X ⊗ X)) ⊗≫
        X ◁ (β_ X X).hom ▷ X ⊗≫ μ[X] ▷ (X ⊗ X) ⊗≫ X ◁ a := by
        simp only [overAct, tensorμ, tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (f ▷ X) ≫ u ▷ ((X ⊗ X) ⊗ X)) ⊗≫
        X ◁ ((X ⊗ X) ◁ a ≫ (β_ X X).hom ▷ X) ⊗≫ μ[X] ▷ (X ⊗ X) ⊗≫ X ◁ a := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ u ▷ (X ⊗ X) ⊗≫ (X ⊗ X) ◁ f ▷ X ⊗≫
        X ◁ ((X ⊗ X) ◁ a ≫ (β_ X X).hom ▷ X) ⊗≫ μ[X] ▷ (X ⊗ X) ⊗≫ X ◁ a := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ u ▷ (X ⊗ X) ⊗≫ (X ⊗ X) ◁ f ▷ X ⊗≫ X ◁ (β_ X X).hom ▷ (X ⊗ X) ⊗≫
        ((X ⊗ X) ◁ (X ◁ a) ≫ μ[X] ▷ (X ⊗ X)) ⊗≫ X ◁ a := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ u ▷ (X ⊗ X) ⊗≫ (X ⊗ X) ◁ f ▷ X ⊗≫ X ◁ (β_ X X).hom ▷ (X ⊗ X) ⊗≫
        μ[X] ▷ (X ⊗ (X ⊗ X)) ⊗≫ X ◁ (X ◁ a ≫ a) := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [ha', tensorHom_def u f, tensorHom_def μ[X] μ[X]]
        simp only [tensorμ]
        monoidal

end

/-- The over insertion is a split monomorphism. -/
theorem overAct_left_inverse : letI := H.hopf
    overAct (integrals H).adOp H.copairing ≫ (β_ X X).inv ≫
      underAct (integrals H).adOp (H.copairing ≫ 𝒮[X] ▷ X) ≫ (β_ X X).hom = 𝟙 _ := by
  let := H.hopf
  rw [← cancel_epi ((β_ X X).hom ≫ (β_ X X).hom), ← Category.assoc,
    doubleCrossing_overAct, reassoc_of% (midAct_underAct H), Category.comp_id]

/-- The adjoint action through the inverse antipode is braided cocommutative. -/
theorem adOp_cocomm : letI := H.hopf
    Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ (integrals H).adOp ▷ X =
      Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ (integrals H).adOp ≫ (β_ X X).inv := by
  let := H.hopf
  set a := (integrals H).adOp
  have ha : μ[X] ▷ X ≫ a = (α_ X X X).hom ≫ X ◁ a ≫ a := (integrals H).mul_adOp
  have h₁ : ((Δ[X] ≫ (β_ X X).inv) ▷ X ≫ (α_ X X X).hom ≫ X ◁ a) ≫ (β_ X X).hom ≫ (β_ X X).hom =
      Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ a := by
    have e : (((Δ[X] ≫ (β_ X X).inv) ▷ X ≫ (α_ X X X).hom ≫ X ◁ a) ≫
        ((β_ X X).hom ≫ (β_ X X).hom)) ≫ overAct a H.copairing =
          (Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ a) ≫ overAct a H.copairing := by
      rw [Category.assoc _ ((β_ X X).hom ≫ (β_ X X).hom), doubleCrossing_overAct,
        act_midAct a _ ha, act_overAct a _ ha, ← comul_monodromy_left, Category.assoc]
    have e' := congrArg (· ≫ (β_ X X).inv ≫
      underAct a (H.copairing ≫ 𝒮[X] ▷ X) ≫ (β_ X X).hom) e
    simpa only [Category.assoc, overAct_left_inverse, a, Category.comp_id] using e'
  have h₂ : (Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ a ▷ X) ≫
      (β_ X X).inv = (Δ[X] ≫ (β_ X X).inv) ▷ X ≫ (α_ X X X).hom ≫ X ◁ a := by
    simp only [Category.assoc]
    rw [BraidedCategory.braiding_inv_naturality_left, BraidedCategory.braiding_tensor_right_inv]
    simp
  rw [← Category.comp_id (_ ≫ _), ← (β_ X X).inv_hom_id, ← Category.assoc, h₂,
    ← cancel_mono (β_ X X).hom]
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h₁

/-- An element is recovered from the action and the product. -/
theorem adOp_mul : letI := H.hopf
    (Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫
      (integrals H).adOp ▷ X) ≫ μ[X] = μ[X] := by
  let := H.hopf
  have e : (β_ X X).inv ≫ μ[X] = 𝒮[X] ▷ X ≫ (integrals H).rightUnder := by
    rw [Integrals.rightUnder, BraidedCategory.braiding_inv_naturality_left_assoc,
      ← whiskerLeft_comp_assoc, (integrals H).antipode_antiInv]
    simp
  rw [adOp_cocomm]
  simp only [Category.assoc, e, Integrals.adOp]
  calc _ = 𝟙 _ ⊗≫ (Δ[X] ≫ X ◁ Δ[X]) ▷ X ⊗≫ X ◁ (X ◁ μ[X]) ⊗≫
        (X ◁ (integrals H).rightUnder ≫ 𝒮[X] ▷ X) ≫ (integrals H).rightUnder := by monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ X ◁ Δ[X]) ▷ X ⊗≫ (X ◁ (X ◁ μ[X]) ≫ 𝒮[X] ▷ (X ⊗ X)) ⊗≫
        (X ◁ (integrals H).rightUnder ≫ (integrals H).rightUnder) := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ X ◁ Δ[X]) ▷ X ⊗≫ 𝒮[X] ▷ (X ⊗ (X ⊗ X)) ⊗≫
        ((X ⊗ X) ◁ μ[X] ≫ μ[X] ▷ X) ≫ (integrals H).rightUnder := by
        rw [whisker_exchange, Category.assoc, (integrals H).mul_rightUnder]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ (Δ[X] ≫ 𝒮[X] ▷ X ≫ μ[X]) ▷ X) ▷ X ⊗≫ X ◁ μ[X] ≫
        (integrals H).rightUnder := by
        rw [whisker_exchange, ComonObj.comul_assoc]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ ε[X] ▷ X) ▷ X ⊗≫ (η[X] ▷ (X ⊗ X) ≫ X ◁ μ[X]) ≫
        (integrals H).rightUnder := by
        rw [HopfObj.antipode_left]
        monoidal
    _ = 𝟙 _ ⊗≫ μ[X] ⊗≫ (η[X] ▷ X ≫ (integrals H).rightUnder) := by
        rw [← whisker_exchange, ComonObj.counit_comul]
        monoidal
    _ = _ := by
        rw [Integrals.one_rightUnder]
        monoidal

/-- The adjoint action through the inverse antipode is the adjoint action. -/
theorem adOp_eq : letI := H.hopf
    (integrals H).adOp =
      Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ ((β_ X X).hom ≫ X ◁ 𝒮[X] ≫ μ[X]) ≫ μ[X] := by
  let := H.hopf
  set a := (integrals H).adOp with ha
  have m : X ◁ μ[X] ≫ μ[X] = (α_ X X X).inv ≫ μ[X] ▷ X ≫ μ[X] := by simp
  symm
  calc _ = 𝟙 _ ⊗≫ Δ[X] ▷ X ⊗≫ X ◁ (β_ X X).hom ⊗≫ X ◁ X ◁ 𝒮[X] ⊗≫ (X ◁ μ[X] ≫ μ[X]) := by
        monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ▷ X ⊗≫ X ◁ (β_ X X).hom ⊗≫ ((X ⊗ X) ◁ 𝒮[X] ≫ μ[X] ▷ X) ⊗≫ μ[X] := by
        rw [m]
        monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ▷ X ⊗≫ (X ◁ (β_ X X).hom ≫ Δ[X] ▷ (X ⊗ X)) ⊗≫
        X ◁ (β_ X X).hom ▷ X ⊗≫ a ▷ X ▷ X ⊗≫ (μ[X] ▷ X ≫ X ◁ 𝒮[X]) ⊗≫ μ[X] := by
        rw [whisker_exchange]
        nth_rewrite 1 [← adOp_mul H]
        simp only [← ha]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ Δ[X] ▷ X ≫ (α_ X X X).hom) ▷ X ⊗≫
        X ◁ (X ◁ (β_ X X).hom ⊗≫ (β_ X X).hom ▷ X) ⊗≫ a ▷ (X ⊗ X) ⊗≫
        (μ[X] ▷ X ≫ X ◁ 𝒮[X]) ⊗≫ μ[X] := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ▷ X ⊗≫ X ◁ (Δ[X] ▷ X ≫ (β_ (X ⊗ X) X).hom) ⊗≫ a ▷ (X ⊗ X) ⊗≫
        X ◁ (X ◁ 𝒮[X]) ⊗≫ (μ[X] ▷ X ≫ μ[X]) := by
        rw [← ComonObj.comul_assoc, ← whisker_exchange, BraidedCategory.braiding_tensor_left_hom]
        monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ▷ X ⊗≫ X ◁ (β_ X X).hom ⊗≫ ((X ⊗ X) ◁ Δ[X] ≫ a ▷ (X ⊗ X)) ⊗≫
        X ◁ (X ◁ 𝒮[X]) ⊗≫ X ◁ μ[X] ⊗≫ μ[X] := by
        rw [BraidedCategory.braiding_naturality_left, MonObj.mul_assoc]
        monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ▷ X ⊗≫ X ◁ (β_ X X).hom ⊗≫ a ▷ X ⊗≫
        X ◁ (Δ[X] ≫ X ◁ 𝒮[X] ≫ μ[X]) ⊗≫ μ[X] := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ▷ X ⊗≫ X ◁ (β_ X X).hom ⊗≫ (a ▷ X ≫ X ◁ ε[X]) ⊗≫
        (X ◁ η[X] ≫ μ[X]) := by
        rw [HopfObj.antipode_right]
        monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ▷ X ⊗≫ X ◁ ((β_ X X).hom ≫ X ◁ ε[X]) ⊗≫ a := by
        rw [← whisker_exchange, MonObj.mul_one]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ X ◁ ε[X]) ▷ X ⊗≫ a := by
        rw [← BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left]
        monoidal
    _ = _ := by
        rw [ComonObj.comul_counit]
        monoidal

end HandleCalculus.BP
