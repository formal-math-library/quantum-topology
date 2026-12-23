/-
The double crossing of a BP Hopf algebra through the adjoint action of the copairing.
-/
import Canon.Lemmas.FurtherTheory.BPHopf.CopairingInverse
import Canon.Lemmas.HandleCalculus.BPHopf.Cocommutative
import Canon.StatementNotions.HabiroHopf

/-!
# The double crossing through the adjoint action

The two legs of the copairing of a BP Hopf algebra act on two copies of it by the adjoint action.
As the coproduct of the left leg nests the copairing in itself, this is an over insertion of the
copairing followed by the inverse of a middle one, so it undoes the double crossing.

## Main results

* `HandleCalculus.BP.adjointAction_pair`: the action of a pair as two insertions.
* `HandleCalculus.BP.braiding_inv_eq_adjointAction`: the inverse crossing through the crossing, the
  copairing and the adjoint action.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.BP

open CategoryTheory.BPHopfObj StatementNotions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}

section

variable [MonObj X] (a : X ⊗ X ⟶ X)

omit [BraidedCategory C] in
/-- Two middle insertions act as one pair nested in the other. -/
theorem midAct_midAct (ha : μ[X] ▷ X ≫ a = (α_ X X X).hom ≫ X ◁ a ≫ a) (u v : 𝟙_ C ⟶ X ⊗ X) :
    midAct a u ≫ midAct a v = midAct a (u ≫ monodromy v) := by
  have ha' : X ◁ a ≫ a = (α_ X X X).inv ≫ μ[X] ▷ X ≫ a := by rw [ha, Iso.inv_hom_id_assoc]
  have m : μ[X] ▷ X ≫ μ[X] = (α_ X X X).hom ≫ X ◁ μ[X] ≫ μ[X] := by simp
  calc _ = 𝟙 _ ⊗≫ X ◁ u ▷ X ⊗≫ (X ⊗ X) ◁ a ⊗≫ (μ[X] ▷ (𝟙_ C ⊗ X) ≫ X ◁ (v ▷ X)) ⊗≫
        (μ[X] ⊗ₘ a) := by
        simp only [midAct, insertCopairing, tensorHom_def']
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ u ▷ X ⊗≫ (X ⊗ X) ◁ (𝟙_ C ◁ a ≫ v ▷ X) ⊗≫ μ[X] ▷ ((X ⊗ X) ⊗ X) ⊗≫
        (μ[X] ⊗ₘ a) := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ u ▷ X ⊗≫ (X ⊗ X) ◁ v ▷ (X ⊗ X) ⊗≫
        ((X ⊗ X) ◁ (X ◁ X ◁ a) ≫ μ[X] ▷ (X ⊗ X ⊗ X)) ⊗≫
        (μ[X] ⊗ₘ a) := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ u ▷ X ⊗≫ (X ⊗ X) ◁ v ▷ (X ⊗ X) ⊗≫ μ[X] ▷ (X ⊗ (X ⊗ (X ⊗ X))) ⊗≫
        ((X ⊗ X) ◁ (X ◁ a) ≫ μ[X] ▷ (X ⊗ X)) ⊗≫ X ◁ a := by
        rw [whisker_exchange, tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ u ▷ X ⊗≫ (X ⊗ X) ◁ v ▷ (X ⊗ X) ⊗≫
        (μ[X] ▷ X ≫ μ[X]) ▷ (X ⊗ (X ⊗ X)) ⊗≫ X ◁ (X ◁ a ≫ a) := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (u ▷ X ⊗≫ X ◁ v ▷ (X ⊗ X) ⊗≫ μ[X] ▷ (X ⊗ (X ⊗ X))) ⊗≫
        (μ[X] ▷ ((X ⊗ X) ⊗ X) ≫ X ◁ (μ[X] ▷ X)) ⊗≫ X ◁ a := by
        rw [ha', m]
        monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp only [midAct, insertCopairing, tensorHom_def, monodromy]
        monoidal

omit [BraidedCategory C] in
/-- The middle insertion of the pair of units does nothing. -/
theorem midAct_one (ha : η[X] ▷ X ≫ a = (λ_ X).hom) :
    midAct a ((λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[X])) = 𝟙 _ := by
  calc _ = 𝟙 _ ⊗≫ X ◁ η[X] ▷ X ⊗≫ ((X ⊗ X) ◁ (η[X] ▷ X) ≫ μ[X] ▷ (X ⊗ X)) ⊗≫ X ◁ a := by
        simp only [midAct, insertCopairing, tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ η[X] ≫ μ[X]) ▷ X ⊗≫ X ◁ (η[X] ▷ X ≫ a) := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [ha, MonObj.mul_one]
        monoidal

end

section

variable [HopfObj X] (a : X ⊗ X ⟶ X) (w : 𝟙_ C ⟶ X ⊗ X)

/-- If the coproduct of the left leg of a pair nests the pair in itself, the left leg acts adjointly
by an over insertion of the pair followed by a middle one. -/
theorem adjointAction_pair (ha : μ[X] ▷ X ≫ a = (α_ X X X).hom ≫ X ◁ a ≫ a)
    (hw : w ≫ Δ[X] ▷ X ≫ (α_ X X X).hom =
      w ≫ ((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv) ▷ X ≫
        (α_ (X ⊗ X) X X).hom ≫ (α_ X X (X ⊗ X)).hom ≫ X ◁ X ◁ μ[X]) :
    (λ_ (X ⊗ X)).inv ≫ w ▷ (X ⊗ X) ≫ tensorμ X X X X ≫
        ((Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫
          (μ[X] ⊗ₘ 𝒮[X]) ≫ μ[X]) ⊗ₘ a) =
      overAct a w ≫ midAct a (w ≫ 𝒮[X] ▷ X) := by
  have hw' : w ≫ Δ[X] ▷ X = 𝟙 _ ⊗≫ w ⊗≫ X ◁ w ▷ X ⊗≫ X ◁ X ◁ μ[X] ⊗≫ 𝟙 _ := by
    rw [← cancel_mono (α_ X X X).hom, Category.assoc, hw]
    monoidal
  have ha' : X ◁ a ≫ a = (α_ X X X).inv ≫ μ[X] ▷ X ≫ a := by rw [ha, Iso.inv_hom_id_assoc]
  calc _ = 𝟙 _ ⊗≫ w ▷ (X ⊗ X) ⊗≫ (X ◁ ((β_ X X).hom ▷ X) ≫ Δ[X] ▷ ((X ⊗ X) ⊗ X)) ⊗≫
        X ◁ (β_ X X).hom ▷ (X ⊗ X) ⊗≫ μ[X] ▷ (X ⊗ (X ⊗ X)) ⊗≫ X ◁ (𝒮[X] ▷ (X ⊗ X)) ⊗≫
          μ[X] ▷ (X ⊗ X) ⊗≫ X ◁ a := by
        simp only [tensorμ, tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ (w ≫ Δ[X] ▷ X) ▷ (X ⊗ X) ⊗≫ (X ⊗ X) ◁ (β_ X X).hom ▷ X ⊗≫
        X ◁ (β_ X X).hom ▷ (X ⊗ X) ⊗≫ μ[X] ▷ (X ⊗ (X ⊗ X)) ⊗≫ X ◁ (𝒮[X] ▷ (X ⊗ X)) ⊗≫
          μ[X] ▷ (X ⊗ X) ⊗≫ X ◁ a := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ w ▷ (X ⊗ X) ⊗≫ X ◁ w ▷ (X ⊗ (X ⊗ X)) ⊗≫
        (X ⊗ X) ◁ (μ[X] ▷ X ≫ (β_ X X).hom) ▷ X ⊗≫
        X ◁ (β_ X X).hom ▷ (X ⊗ X) ⊗≫ μ[X] ▷ (X ⊗ (X ⊗ X)) ⊗≫ X ◁ (𝒮[X] ▷ (X ⊗ X)) ⊗≫
          μ[X] ▷ (X ⊗ X) ⊗≫ X ◁ a := by
        rw [hw']
        monoidal
    _ = 𝟙 _ ⊗≫ w ▷ (X ⊗ X) ⊗≫ X ◁ w ▷ (X ⊗ (X ⊗ X)) ⊗≫
        (X ⊗ X) ◁ (X ◁ (β_ X X).hom ⊗≫ (β_ X X).hom ▷ X) ▷ X ⊗≫
        X ◁ ((X ⊗ X) ◁ (μ[X] ▷ X) ≫ (β_ X X).hom ▷ (X ⊗ X)) ⊗≫ μ[X] ▷ (X ⊗ (X ⊗ X)) ⊗≫
          X ◁ (𝒮[X] ▷ (X ⊗ X)) ⊗≫ μ[X] ▷ (X ⊗ X) ⊗≫ X ◁ a := by
        rw [BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]
        monoidal
    _ = 𝟙 _ ⊗≫ w ▷ (X ⊗ X) ⊗≫
        X ◁ (w ▷ (X ⊗ (X ⊗ X)) ≫ (X ⊗ X) ◁ (𝟙 (X ⊗ (X ⊗ X)) ⊗≫ (β_ X X).hom ▷ X)) ⊗≫
        X ◁ (𝟙 ((X ⊗ X) ⊗ X) ⊗≫ X ◁ (β_ X X).hom ⊗≫ (β_ X X).hom ▷ X ⊗≫
          𝟙 (X ⊗ (X ⊗ X))) ▷ (X ⊗ X) ⊗≫
        (X ⊗ (X ⊗ X)) ◁ (μ[X] ▷ X) ⊗≫ μ[X] ▷ (X ⊗ (X ⊗ X)) ⊗≫
          X ◁ (𝒮[X] ▷ (X ⊗ X)) ⊗≫ μ[X] ▷ (X ⊗ X) ⊗≫ X ◁ a := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ w ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).hom ▷ X ⊗≫
        X ◁ (w ▷ X ≫ (β_ (X ⊗ X) X).hom) ▷ (X ⊗ X) ⊗≫
        (X ⊗ (X ⊗ X)) ◁ (μ[X] ▷ X) ⊗≫ μ[X] ▷ (X ⊗ (X ⊗ X)) ⊗≫
          X ◁ (𝒮[X] ▷ (X ⊗ X)) ⊗≫ μ[X] ▷ (X ⊗ X) ⊗≫ X ◁ a := by
        rw [← whisker_exchange, BraidedCategory.braiding_tensor_left_hom]
        monoidal
    _ = 𝟙 _ ⊗≫ w ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).hom ▷ X ⊗≫ (X ⊗ X) ◁ w ▷ (X ⊗ X) ⊗≫
        ((X ⊗ (X ⊗ X)) ◁ (μ[X] ▷ X) ≫
          (𝟙 (X ⊗ (X ⊗ X)) ⊗≫ μ[X] ▷ X ≫ X ◁ 𝒮[X] ≫ μ[X]) ▷ (X ⊗ X)) ⊗≫ X ◁ a := by
        rw [BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left]
        monoidal
    _ = 𝟙 _ ⊗≫ w ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).hom ▷ X ⊗≫ (X ⊗ X) ◁ w ▷ (X ⊗ X) ⊗≫
        μ[X] ▷ (X ⊗ (X ⊗ (X ⊗ X))) ⊗≫ (X ◁ 𝒮[X] ≫ μ[X]) ▷ (X ⊗ (X ⊗ X)) ⊗≫
          X ◁ (X ◁ a ≫ a) := by
        rw [whisker_exchange, ha']
        monoidal
    _ = 𝟙 _ ⊗≫ w ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).hom ▷ X ⊗≫ (X ⊗ X) ◁ w ▷ (X ⊗ X) ⊗≫
        (μ[X] ▷ (X ⊗ (X ⊗ (X ⊗ X))) ≫ X ◁ (𝒮[X] ▷ (X ⊗ (X ⊗ X)))) ⊗≫
          (μ[X] ▷ (X ⊗ (X ⊗ X)) ≫ X ◁ (X ◁ a)) ⊗≫ X ◁ a := by monoidal
    _ = 𝟙 _ ⊗≫ w ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).hom ▷ X ⊗≫
        (X ⊗ X) ◁ ((w ≫ 𝒮[X] ▷ X) ▷ (X ⊗ X)) ⊗≫
          (μ[X] ▷ ((X ⊗ X) ⊗ (X ⊗ X)) ≫ X ◁ ((X ⊗ X) ◁ a)) ⊗≫ μ[X] ▷ (X ⊗ X) ⊗≫ X ◁ a := by
        rw [← whisker_exchange, ← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ w ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).hom ▷ X ⊗≫
        (X ⊗ X) ◁ ((w ≫ 𝒮[X] ▷ X) ▷ (X ⊗ X) ≫ (X ⊗ X) ◁ a) ⊗≫ μ[X] ▷ ((X ⊗ X) ⊗ X) ⊗≫
          μ[X] ▷ (X ⊗ X) ⊗≫ X ◁ a := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ w ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).hom ▷ X ⊗≫ (X ⊗ X) ◁ a ⊗≫
        ((X ⊗ X) ◁ ((w ≫ 𝒮[X] ▷ X) ▷ X) ≫ μ[X] ▷ ((X ⊗ X) ⊗ X)) ⊗≫ (μ[X] ⊗ₘ a) := by
        rw [← whisker_exchange, tensorHom_def]
        monoidal
    _ = _ := by
        rw [whisker_exchange]
        simp only [overAct, midAct, insertCopairing, tensorμ, tensorHom_def']
        monoidal

end

/-- The inverse crossing of a BP Hopf algebra with itself is the crossing followed by the copairing,
whose two legs act on the two factors by the adjoint action. -/
theorem braiding_inv_eq_adjointAction (H : BPHopfObj X) : letI := H.hopf
    (β_ X X).inv = (β_ X X).hom ≫ (λ_ (X ⊗ X)).inv ≫ H.copairing ▷ (X ⊗ X) ≫ tensorμ X X X X ≫
      (adjointAction X ⊗ₘ adjointAction X) := by
  let := H.hopf
  have ha : (integrals H).adOp = Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫
      (μ[X] ⊗ₘ 𝒮[X]) ≫ μ[X] := by
    rw [adOp_eq H, tensorHom_def']
    simp
  have h := adjointAction_pair (integrals H).adOp H.copairing (integrals H).mul_adOp
    (copairing_comul' H)
  have h' : (β_ X X).hom ≫ (β_ X X).hom ≫ (λ_ (X ⊗ X)).inv ≫ H.copairing ▷ (X ⊗ X) ≫
      tensorμ X X X X ≫ (adjointAction X ⊗ₘ adjointAction X) = 𝟙 _ := by
    change _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ ((Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫
      (α_ X X X).inv ≫ (μ[X] ⊗ₘ 𝒮[X]) ≫ μ[X]) ⊗ₘ (Δ[X] ▷ X ≫ (α_ X X X).hom ≫
      X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ (μ[X] ⊗ₘ 𝒮[X]) ≫ μ[X])) = _
    nth_rewrite 2 [← ha]
    rw [h, ← Category.assoc, ← Category.assoc, doubleCrossing_overAct,
      midAct_midAct _ (integrals H).mul_adOp, copairing_antipode,
      monodromy_antipode H.copairing_comul (copairing_counit_right H),
      midAct_one _ (integrals H).one_adOp]
  rw [← Category.comp_id (β_ X X).inv, ← h', Iso.inv_hom_id_assoc]

end HandleCalculus.BP
