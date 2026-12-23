/-
The values of the turned patterns.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Exchange.ThreeFour
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Exchange.ZeroOne
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.TurnedColours
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.WeightedTurned

/-!
# The values of the turned patterns

Colours and coupons of the patterns `{0, 1}` and `{3, 4}` have drawings with one value if the
coupons satisfy the identity of a turned pattern.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.hasValue_zeroOne_of_isTurned`,
  `hasValue_zeroOne_of_isTurnedBack`: the pattern `{0, 1}` in either sign.
* `FurtherTheorems.GeneralisedOrbifolds.hasValue_threeFour_of_isTurned`,
  `hasValue_threeFour_of_isTurnedBack`: the pattern `{3, 4}` in either sign.
-/

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory BraidedCategory DefectTQFT FieldTheoryResults.Orbifold
open DefectTQFT.MoveBall (triangleColours)

section Closings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] (ov : Bool)
  {P Q P₁ Q₁ Q' Q₁' : C} (e : Q₁ ⊗ Q₁' ⟶ 𝟙_ C) (c : 𝟙_ C ⟶ Q ⊗ Q') (f : P ⊗ Q ⟶ P₁ ⊗ Q₁)

/-- A coupon with crossed bent legs, the crossing below moved onto the second input. -/
theorem closeCrossed_eq_below : closeCrossed (crossLeftwards ov Q₁' Q').hom e c f =
    𝟙 _ ⊗≫ (P ⊗ Q₁') ◁ c ⊗≫ P ◁ (crossLeftwards (!ov) Q Q₁').hom ▷ Q' ⊗≫ f ▷ (Q₁' ⊗ Q') ⊗≫
      P₁ ◁ e ▷ Q' ⊗≫ 𝟙 _ := by
  have h := cup_pass (!ov) Q Q' Q₁' c
  rw [← crossLeftwards_not, Bool.not_not] at h
  rw [closeCrossed]
  calc
    _ = 𝟙 _ ⊗≫ P ◁ ((ρ_ Q₁').hom ≫ (λ_ Q₁').inv ≫ c ▷ Q₁' ≫ (α_ Q Q' Q₁').hom ≫
          Q ◁ (crossLeftwards ov Q₁' Q').hom) ⊗≫ f ▷ (Q₁' ⊗ Q') ⊗≫ P₁ ◁ e ▷ Q' ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by rw [← h]; monoidal

/-- A coupon with crossed bent legs, the crossing below moved onto the second output. -/
theorem closeCrossed_eq_above : closeCrossed (crossLeftwards ov Q₁' Q').hom e c f =
    𝟙 _ ⊗≫ P ◁ c ▷ Q₁' ⊗≫ f ▷ (Q' ⊗ Q₁') ⊗≫ P₁ ◁ (crossLeftwards ov Q₁ Q').inv ▷ Q₁' ⊗≫
      (P₁ ⊗ Q') ◁ e ⊗≫ 𝟙 _ := by
  have h := cap_pass ov Q₁ Q₁' Q' e
  rw [closeCrossed]
  calc
    _ = 𝟙 _ ⊗≫ P ◁ c ▷ Q₁' ⊗≫ ((P ⊗ Q) ◁ (crossLeftwards ov Q₁' Q').hom ≫ f ▷ (Q₁' ⊗ Q')) ⊗≫
          P₁ ◁ e ▷ Q' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ P ◁ c ▷ Q₁' ⊗≫ f ▷ (Q' ⊗ Q₁') ⊗≫
          P₁ ◁ ((α_ Q₁ Q' Q₁').hom ≫ Q₁ ◁ (crossLeftwards ov Q₁' Q').hom ≫ (α_ Q₁ Q₁' Q').inv ≫
            e ▷ Q' ≫ (λ_ Q').hom ≫ (ρ_ Q').inv) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [← h]; monoidal

end Closings

section Values

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Semiring k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] {θ : 𝟭 C ≅ 𝟭 C} {a b e f g q s t v z : C}

/-- Values for equal twists. -/
theorem hasValue_of_twist_eq {θ' : 𝟭 C ≅ 𝟭 C} (h : θ' = θ) {hθ' : TensorCat.IsRibbon θ'}
    {hθ : TensorCat.IsRibbon θ} {σ : Bool} {P : Finset (Fin 5)} {Q : PatternBall σ P}
    {X : Fin 5 → Fin 4 → C} {g : Fin 5 → Arrow C} {r₀ r₁ : k} (hQ : Q.HasValue hθ' X g r₀ r₁) :
    Q.HasValue hθ X g r₀ r₁ := by
  subst h
  exact hQ

variable (hθ : TensorCat.IsRibbon θ)

/-- **The colours of `{0, 1}`** from the identity of a turned pattern. -/
theorem hasValue_zeroOne_of_isTurned {t₁ : e ⊗ z ⟶ g ⊗ t} {t₂ : g ⊗ s ⟶ a ⊗ f} {t₃ : f ⊗ q ⟶ b ⊗ z}
    {u₁ : s ⊗ q ⟶ t ⊗ v} {u₂ : e ⊗ v ⟶ a ⊗ b} (h : IsTurned θ false t₁ t₂ t₃ u₁ u₂) :
    zeroOneBall.HasValue hθ (triangleColours a b e f g q s t v z)
      ![Arrow.mk u₁, Arrow.mk u₂, Arrow.mk t₂, Arrow.mk t₁, Arrow.mk t₃] (1 : k) 1 := by
  let P : PivotalCategoryB C := TensorCat.twistPivotal θ hθ.1
  have e₀ := hθ.1.pivotalTwist_twistPivotal
  refine hasValue_of_twist_eq e₀ (hθ' := e₀.symm ▸ hθ) (hasValue_zeroOne _ ?_)
  rw [one_smul, (leftDualPairing_twistPivotal hθ t).1, (leftDualPairing_twistPivotal hθ z).1]
  rw [IsTurned, turnedThree, turnedTwo, closeCrossed_eq_below, closeCrossed_eq_below, bendTop] at h
  exact Eq.trans (by monoidal) (h.trans (by monoidal))

/-- **The colours of `{3, 4}` in the opposite sign** from the identity of a turned pattern. -/
theorem hasValue_threeFour_of_isTurned {t₁ : e ⊗ v ⟶ a ⊗ b} {t₂ : a ⊗ f ⟶ g ⊗ s}
    {t₃ : s ⊗ q ⟶ t ⊗ v} {u₁ : f ⊗ q ⟶ b ⊗ z} {u₂ : e ⊗ z ⟶ g ⊗ t}
    (h : IsTurned θ true t₁ t₂ t₃ u₁ u₂) :
    threeFourBallMirror.HasValue hθ (triangleColours a b e f g q s t v z)
      ![Arrow.mk t₃, Arrow.mk t₁, Arrow.mk t₂, Arrow.mk u₂, Arrow.mk u₁] (1 : k) 1 := by
  let P : PivotalCategoryB C := TensorCat.twistPivotal θ hθ.1
  have e₀ := hθ.1.pivotalTwist_twistPivotal
  refine hasValue_of_twist_eq e₀ (hθ' := e₀.symm ▸ hθ) (hasValue_threeFour_opposite _ ?_)
  rw [one_smul, (leftDualPairing_twistPivotal hθ b).1, (leftDualPairing_twistPivotal hθ v).1]
  rw [IsTurned, turnedThree, turnedTwo, closeCrossed_eq_above, closeCrossed_eq_above, bendTop] at h
  exact Eq.trans (by monoidal) (h.trans (by monoidal))

/-- **The colours of `{3, 4}`** from the identity of a turned pattern. -/
theorem hasValue_threeFour_of_isTurnedBack {t₁ : t ⊗ v ⟶ s ⊗ q} {t₂ : g ⊗ s ⟶ a ⊗ f}
    {t₃ : a ⊗ b ⟶ e ⊗ v} {u₁ : g ⊗ t ⟶ e ⊗ z} {u₂ : b ⊗ z ⟶ f ⊗ q}
    (h : IsTurnedBack θ false t₁ t₂ t₃ u₁ u₂) :
    threeFourBall.HasValue hθ (triangleColours a b e f g q s t v z)
      ![Arrow.mk t₁, Arrow.mk t₃, Arrow.mk t₂, Arrow.mk u₁, Arrow.mk u₂] (1 : k) 1 := by
  let P : PivotalCategoryB C := TensorCat.twistPivotal θ hθ.1
  have e₀ := hθ.1.pivotalTwist_twistPivotal
  refine hasValue_of_twist_eq e₀ (hθ' := e₀.symm ▸ hθ) (hasValue_threeFour _ ?_)
  rw [one_smul, (leftDualPairing_twistPivotal hθ q).1, (leftDualPairing_twistPivotal hθ v).1,
    (leftDualPairing_twistPivotal hθ b).2]
  rw [IsTurnedBack, turnedBackThree, turnedBackTwo, closeCrossed_eq_below, closeCrossed_eq_below,
    bendBottom] at h
  exact Eq.trans (by monoidal) (h.trans (by monoidal))

/-- **The colours of `{0, 1}` in the opposite sign** from the identity of a turned pattern. -/
theorem hasValue_zeroOne_of_isTurnedBack {t₁ : b ⊗ z ⟶ f ⊗ q} {t₂ : a ⊗ f ⟶ g ⊗ s}
    {t₃ : g ⊗ t ⟶ e ⊗ z} {u₁ : a ⊗ b ⟶ e ⊗ v} {u₂ : t ⊗ v ⟶ s ⊗ q}
    (h : IsTurnedBack θ true t₁ t₂ t₃ u₁ u₂) :
    zeroOneBallMirror.HasValue hθ (triangleColours a b e f g q s t v z)
      ![Arrow.mk u₂, Arrow.mk u₁, Arrow.mk t₂, Arrow.mk t₃, Arrow.mk t₁] (1 : k) 1 := by
  let P : PivotalCategoryB C := TensorCat.twistPivotal θ hθ.1
  have e₀ := hθ.1.pivotalTwist_twistPivotal
  refine hasValue_of_twist_eq e₀ (hθ' := e₀.symm ▸ hθ) (hasValue_zeroOne_opposite _ ?_)
  rw [one_smul, (leftDualPairing_twistPivotal hθ q).1, (leftDualPairing_twistPivotal hθ z).1,
    (leftDualPairing_twistPivotal hθ t).2]
  rw [IsTurnedBack, turnedBackThree, turnedBackTwo, closeCrossed_eq_above, closeCrossed_eq_above,
    bendBottom] at h
  exact Eq.trans (by monoidal) (h.trans (by monoidal))

end Values

end FurtherTheorems.GeneralisedOrbifolds
