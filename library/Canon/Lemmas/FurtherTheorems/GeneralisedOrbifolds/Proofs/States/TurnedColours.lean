/-
Colours of the turned patterns.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Average.Loop
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.TurnedPatterns

/-!
# Colours of the turned patterns

Two coupons that fit together are one side of a turned pattern for suitable three coupons on the
other side, and three coupons that fit together for suitable two.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.IsTurned`, `IsTurnedBack`: the identities of the turned
  patterns.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_isTurned_of_two`, `exists_isTurned_of_three` and their
  partners: the other side.
-/

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory BraidedCategory DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {A B E F G Q R S V Z Q' R' : C}

section Unit

variable (ov : Bool)

/-- The unit passes an object. -/
theorem crossLeftwards_unit_left (L : C) :
    (crossLeftwards ov L (𝟙_ C)).hom = (λ_ L).hom ≫ (ρ_ L).inv := by
  cases ov <;> simp [crossLeftwards, braiding_tensorUnit_left, braiding_inv_tensorUnit_right]

/-- A coupon that makes a new line, closed along this line. -/
theorem closeCrossed_coevaluation {e : R ⊗ R' ⟶ 𝟙_ C} {c : 𝟙_ C ⟶ R' ⊗ R}
    (h : c ▷ R' ⊗≫ R' ◁ e = ⊗𝟙.hom) :
    closeCrossed (crossLeftwards ov R' (𝟙_ C)).hom e (λ_ (𝟙_ C)).inv
      (E ◁ c ≫ (α_ E R' R).inv) = (ρ_ (E ⊗ R')).inv := by
  rw [closeCrossed, crossLeftwards_unit_left]
  calc
    _ = 𝟙 _ ⊗≫ E ◁ (c ▷ R' ⊗≫ R' ◁ e) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [h]; monoidal

/-- A coupon that ends a line, closed along this line. -/
theorem closeCrossed_evaluation {e : Q' ⊗ Q ⟶ 𝟙_ C} {c : 𝟙_ C ⟶ Q ⊗ Q'}
    (h : Q' ◁ c ⊗≫ e ▷ Q' = ⊗𝟙.hom) :
    closeCrossed (crossLeftwards ov (𝟙_ C) Q').hom (λ_ (𝟙_ C)).hom c
      ((α_ B Q' Q).hom ≫ B ◁ e) = (ρ_ (B ⊗ Q')).hom := by
  rw [closeCrossed, BraidedCategory.crossLeftwards_unit]
  calc
    _ = 𝟙 _ ⊗≫ B ◁ (Q' ◁ c ⊗≫ e ▷ Q') ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [h]; monoidal

/-- **Three coupons with a given value**: the first makes two lines and the last ends two, and no
line closes. -/
theorem turnedThree_unit {eR : R ⊗ R' ⟶ 𝟙_ C} {cR : 𝟙_ C ⟶ R' ⊗ R} {eQ : Q' ⊗ Q ⟶ 𝟙_ C}
    {cQ : 𝟙_ C ⟶ Q ⊗ Q'} (hR : cR ▷ R' ⊗≫ R' ◁ eR = ⊗𝟙.hom) (hQ : Q' ◁ cQ ⊗≫ eQ ▷ Q' = ⊗𝟙.hom)
    (M : E ⊗ (R' ⊗ S) ⟶ A ⊗ (B ⊗ Q')) :
    turnedThree ov eR (λ_ (𝟙_ C)).inv (λ_ (𝟙_ C)).hom cQ (E ◁ cR ≫ (α_ E R' R).inv)
      ((α_ E R' S).hom ≫ M) ((α_ B Q' Q).hom ≫ B ◁ eQ) = M := by
  rw [turnedThree, closeCrossed_coevaluation ov hR, closeCrossed_evaluation _ hQ,
    crossLeftwards_unit_left]
  calc
    _ = 𝟙 _ ⊗≫ M ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by monoidal

/-- **Three coupons with a given value**, the other way up. -/
theorem turnedBackThree_unit {eQ : Q ⊗ Q' ⟶ 𝟙_ C} {cQ : 𝟙_ C ⟶ Q' ⊗ Q} {eR : R' ⊗ R ⟶ 𝟙_ C}
    {cR : 𝟙_ C ⟶ R ⊗ R'} (hQ : cQ ▷ Q' ⊗≫ Q' ◁ eQ = ⊗𝟙.hom) (hR : R' ◁ cR ⊗≫ eR ▷ R' = ⊗𝟙.hom)
    (M : A ⊗ (B ⊗ Q') ⟶ E ⊗ (R' ⊗ S)) :
    turnedBackThree ov eQ (λ_ (𝟙_ C)).inv (λ_ (𝟙_ C)).hom cR (B ◁ cQ ≫ (α_ B Q' Q).inv)
      (M ≫ (α_ E R' S).inv) ((α_ E R' R).hom ≫ E ◁ eR) = M := by
  rw [turnedBackThree, closeCrossed_coevaluation _ hQ, closeCrossed_evaluation ov hR,
    BraidedCategory.crossLeftwards_unit]
  calc
    _ = 𝟙 _ ⊗≫ M ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by monoidal

end Unit

variable [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (ov : Bool)

/-- **The identity of a turned pattern**: three coupons, the outer ones with crossed bent legs, are
equal to two, the first one with bent legs. -/
def IsTurned (f₁ : E ⊗ Z ⟶ G ⊗ R) (f₃ : G ⊗ S ⟶ A ⊗ F) (f₄ : F ⊗ Q ⟶ B ⊗ Z) (f₅ : S ⊗ Q ⟶ R ⊗ V)
    (f₆ : E ⊗ V ⟶ A ⊗ B) : Prop :=
  turnedThree ov (evaluationTwisted θ R) (η_ Z (Zᘁ : C)) (evaluationTwisted θ Z) (η_ Q (Qᘁ : C))
    f₁ f₃ f₄ = turnedTwo (ε_ R (Rᘁ : C)) (η_ Q (Qᘁ : C)) f₅ f₆

/-- **The identity of a turned pattern, the other way up.** -/
def IsTurnedBack (f₄ : B ⊗ Z ⟶ F ⊗ Q) (f₃ : A ⊗ F ⟶ G ⊗ S) (f₁ : G ⊗ R ⟶ E ⊗ Z)
    (f₆ : A ⊗ B ⟶ E ⊗ V) (f₅ : R ⊗ V ⟶ S ⊗ Q) : Prop :=
  turnedBackThree ov (evaluationTwisted θ Q) (η_ Z (Zᘁ : C)) (evaluationTwisted θ Z) (η_ R (Rᘁ : C))
    f₄ f₃ f₁ = turnedBackTwo (evaluationTwisted θ Q) (TensorCat.coevaluationTwisted θ R) f₆ f₅

variable {θ}

/-- The turns of a line of a unit object. -/
theorem exists_unit_turn (hθ : TensorCat.IsTwist θ) {U : C} (u : 𝟙_ C ≅ U) :
    ∃ z : 𝟙_ C ⟶ (Uᘁ : C), (λ_ (𝟙_ C)).inv ≫ (u.hom ⊗ₘ z) = η_ U (Uᘁ : C) ∧
      (u.hom ⊗ₘ z) ≫ evaluationTwisted θ U = (λ_ (𝟙_ C)).hom := by
  have hdim : η_ U (Uᘁ : C) ≫ evaluationTwisted θ U = 𝟙 (𝟙_ C) := by
    have h := (TensorCat.ribbonDim_eq_of_iso θ u).symm.trans
      (TensorCat.ribbonDim_unit θ hθ.app_unit)
    rwa [TensorCat.ribbonDim, TensorCat.ribbonTrace_eq_braiding_comp_evaluation,
      Category.id_comp] at h
  have hz : (u.hom ⊗ₘ (η_ U (Uᘁ : C) ≫ u.inv ▷ (Uᘁ : C) ≫ (λ_ (Uᘁ : C)).hom)) =
      (λ_ (𝟙_ C)).hom ≫ η_ U (Uᘁ : C) := by
    rw [MonoidalCategory.tensorHom_def', id_whiskerLeft]
    simp only [Category.assoc]
    rw [Iso.hom_inv_id_assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
      Category.comp_id]
  refine ⟨η_ U (Uᘁ : C) ≫ u.inv ▷ (Uᘁ : C) ≫ (λ_ (Uᘁ : C)).hom, ?_, ?_⟩
  · rw [hz, Iso.inv_hom_id_assoc]
  · rw [hz, Category.assoc, hdim, Category.comp_id]

/-- A turn of the second duality and the turn back. -/
theorem twisted_zigzag (hθ : TensorCat.IsRibbon θ) (X : C) :
    TensorCat.coevaluationTwisted θ X ▷ (Xᘁ : C) ⊗≫ (Xᘁ : C) ◁ evaluationTwisted θ X =
      ⊗𝟙.hom := by
  rw [evaluationTwisted_eq, show TensorCat.coevaluationTwisted θ X =
    @ExactPairing.coevaluation C _ _ (Xᘁ : C) X (TensorCat.twistedPairing θ X) from
      ModifiedTrace.coevaluation_comp_braiding_comp_twist hθ X]
  exact @ExactPairing.evaluation_coevaluation'' C _ _ (Xᘁ : C) X (TensorCat.twistedPairing θ X)

/-- A turn of the second duality and the turn back, on the other side. -/
theorem twisted_zigzag' (hθ : TensorCat.IsRibbon θ) (X : C) :
    X ◁ TensorCat.coevaluationTwisted θ X ⊗≫ evaluationTwisted θ X ▷ X = ⊗𝟙.hom := by
  rw [evaluationTwisted_eq, show TensorCat.coevaluationTwisted θ X =
    @ExactPairing.coevaluation C _ _ (Xᘁ : C) X (TensorCat.twistedPairing θ X) from
      ModifiedTrace.coevaluation_comp_braiding_comp_twist hθ X]
  exact @ExactPairing.coevaluation_evaluation'' C _ _ (Xᘁ : C) X (TensorCat.twistedPairing θ X)

variable (S) in
/-- **Three coupons for two** in a turned pattern. The outer ones depend on no coupon and the middle
one only on the value of the two. -/
theorem exists_isTurned_of_two (hθ : TensorCat.IsRibbon θ) :
    ∃ (f₁ : E ⊗ 𝟙_ C ⟶ (E ⊗ (Rᘁ : C)) ⊗ R) (f₄ : (B ⊗ (Qᘁ : C)) ⊗ Q ⟶ B ⊗ 𝟙_ C),
      ∀ {V : C} (f₅ : S ⊗ Q ⟶ R ⊗ V) (f₆ : E ⊗ V ⟶ A ⊗ B),
        IsTurned θ ov f₁ ((α_ E (Rᘁ : C) S).hom ≫ turnedTwo (ε_ R (Rᘁ : C)) (η_ Q (Qᘁ : C)) f₅ f₆)
          f₄ f₅ f₆ := by
  obtain ⟨z, hz, hz'⟩ := exists_unit_turn hθ.1 (Iso.refl (𝟙_ C))
  refine ⟨E ◁ TensorCat.coevaluationTwisted θ R ≫ (α_ E (Rᘁ : C) R).inv,
    (α_ B (Qᘁ : C) Q).hom ≫ B ◁ ε_ Q (Qᘁ : C), fun f₅ f₆ => ?_⟩
  rw [Iso.refl_hom, id_tensorHom] at hz hz'
  exact (turnedThree_line ov hz hz').trans (turnedThree_unit ov (twisted_zigzag hθ R)
    (ExactPairing.coevaluation_evaluation'' Q (Qᘁ : C)) _)

/-- **Two coupons for three** in a turned pattern. -/
theorem exists_isTurned_of_three (f₁ : E ⊗ Z ⟶ G ⊗ R) (f₃ : G ⊗ S ⟶ A ⊗ F) (f₄ : F ⊗ Q ⟶ B ⊗ Z) :
    ∃ (V : C) (f₅ : S ⊗ Q ⟶ R ⊗ V) (f₆ : E ⊗ V ⟶ A ⊗ B), IsTurned θ ov f₁ f₃ f₄ f₅ f₆ := by
  obtain ⟨M, hM⟩ : ∃ M, turnedThree ov (evaluationTwisted θ R) (η_ Z (Zᘁ : C))
    (evaluationTwisted θ Z) (η_ Q (Qᘁ : C)) f₁ f₃ f₄ = M := ⟨_, rfl⟩
  have hR := ExactPairing.coevaluation_evaluation'' R (Rᘁ : C)
  have hQ := ExactPairing.coevaluation_evaluation'' Q (Qᘁ : C)
  refine ⟨(Rᘁ : C) ⊗ (S ⊗ Q), 𝟙 _ ⊗≫ η_ R (Rᘁ : C) ▷ (S ⊗ Q) ⊗≫ 𝟙 _,
    𝟙 _ ⊗≫ M ▷ Q ⊗≫ (A ⊗ B) ◁ ε_ Q (Qᘁ : C) ⊗≫ 𝟙 _, ?_⟩
  rw [IsTurned, hM, turnedTwo, bendTop]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (E ⊗ ((Rᘁ : C) ⊗ S)) ◁ η_ Q (Qᘁ : C) ⊗≫
        E ◁ ((Rᘁ : C) ◁ η_ R (Rᘁ : C) ⊗≫ ε_ R (Rᘁ : C) ▷ (Rᘁ : C)) ▷ (S ⊗ (Q ⊗ (Qᘁ : C))) ⊗≫
          M ▷ (Q ⊗ (Qᘁ : C)) ⊗≫ (A ⊗ B) ◁ ε_ Q (Qᘁ : C) ▷ (Qᘁ : C) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((E ⊗ ((Rᘁ : C) ⊗ S)) ◁ η_ Q (Qᘁ : C) ≫ M ▷ (Q ⊗ (Qᘁ : C))) ⊗≫
          (A ⊗ B) ◁ ε_ Q (Qᘁ : C) ▷ (Qᘁ : C) ⊗≫ 𝟙 _ := by
      rw [hR]; monoidal
    _ = M ⊗≫ (A ⊗ B) ◁ ((Qᘁ : C) ◁ η_ Q (Qᘁ : C) ⊗≫ ε_ Q (Qᘁ : C) ▷ (Qᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [hQ]; monoidal

variable (S) in
/-- **Three coupons for two** in a turned pattern, the other way up. -/
theorem exists_isTurnedBack_of_two (hθ : TensorCat.IsRibbon θ) :
    ∃ (f₄ : B ⊗ 𝟙_ C ⟶ (B ⊗ (Qᘁ : C)) ⊗ Q) (f₁ : (E ⊗ (Rᘁ : C)) ⊗ R ⟶ E ⊗ 𝟙_ C),
      ∀ {V : C} (f₆ : A ⊗ B ⟶ E ⊗ V) (f₅ : R ⊗ V ⟶ S ⊗ Q),
        IsTurnedBack θ ov f₄ (turnedBackTwo (evaluationTwisted θ Q)
          (TensorCat.coevaluationTwisted θ R) f₆ f₅ ≫ (α_ E (Rᘁ : C) S).inv) f₁ f₆ f₅ := by
  obtain ⟨z, hz, hz'⟩ := exists_unit_turn hθ.1 (Iso.refl (𝟙_ C))
  refine ⟨B ◁ TensorCat.coevaluationTwisted θ Q ≫ (α_ B (Qᘁ : C) Q).inv,
    (α_ E (Rᘁ : C) R).hom ≫ E ◁ ε_ R (Rᘁ : C), fun f₆ f₅ => ?_⟩
  rw [Iso.refl_hom, id_tensorHom] at hz hz'
  exact (turnedBackThree_line ov hz hz').trans (turnedBackThree_unit ov (twisted_zigzag hθ Q)
    (ExactPairing.coevaluation_evaluation'' R (Rᘁ : C)) _)

/-- **Two coupons for three** in a turned pattern, the other way up. -/
theorem exists_isTurnedBack_of_three (hθ : TensorCat.IsRibbon θ) (f₄ : B ⊗ Z ⟶ F ⊗ Q)
    (f₃ : A ⊗ F ⟶ G ⊗ S) (f₁ : G ⊗ R ⟶ E ⊗ Z) :
    ∃ (V : C) (f₆ : A ⊗ B ⟶ E ⊗ V) (f₅ : R ⊗ V ⟶ S ⊗ Q), IsTurnedBack θ ov f₄ f₃ f₁ f₆ f₅ := by
  obtain ⟨M, hM⟩ : ∃ M, turnedBackThree ov (evaluationTwisted θ Q) (η_ Z (Zᘁ : C))
    (evaluationTwisted θ Z) (η_ R (Rᘁ : C)) f₄ f₃ f₁ = M := ⟨_, rfl⟩
  have hR := twisted_zigzag hθ R
  have hQ := twisted_zigzag hθ Q
  refine ⟨(Rᘁ : C) ⊗ (S ⊗ Q),
    𝟙 _ ⊗≫ (A ⊗ B) ◁ TensorCat.coevaluationTwisted θ Q ⊗≫ M ▷ Q ⊗≫ 𝟙 _,
    𝟙 _ ⊗≫ evaluationTwisted θ R ▷ (S ⊗ Q) ⊗≫ 𝟙 _, ?_⟩
  rw [IsTurnedBack, hM, turnedBackTwo, bendBottom]
  generalize evaluationTwisted θ Q = eQ at *
  generalize evaluationTwisted θ R = eR at *
  generalize TensorCat.coevaluationTwisted θ Q = cQ at *
  generalize TensorCat.coevaluationTwisted θ R = cR at *
  symm
  calc
    _ = 𝟙 _ ⊗≫ (A ⊗ B) ◁ cQ ▷ (Qᘁ : C) ⊗≫ M ▷ (Q ⊗ (Qᘁ : C)) ⊗≫
        E ◁ (cR ▷ (Rᘁ : C) ⊗≫ (Rᘁ : C) ◁ eR) ▷ (S ⊗ (Q ⊗ (Qᘁ : C))) ⊗≫
          (E ⊗ ((Rᘁ : C) ⊗ S)) ◁ eQ ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ B) ◁ cQ ▷ (Qᘁ : C) ⊗≫
        (M ▷ (Q ⊗ (Qᘁ : C)) ≫ (E ⊗ ((Rᘁ : C) ⊗ S)) ◁ eQ) ⊗≫ 𝟙 _ := by
      rw [hR]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ B) ◁ (cQ ▷ (Qᘁ : C) ⊗≫ (Qᘁ : C) ◁ eQ) ⊗≫ M ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [hQ]; monoidal

end FurtherTheorems.GeneralisedOrbifolds
