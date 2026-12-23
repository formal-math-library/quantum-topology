import Canon.Lemmas.InfinityCat.KernelTheoryOfFunctors

/-!
# Tensoring with direct images of the unit

In a calculus of kernels tensoring with the direct image of the unit along `γ` is inverse image
along `γ` followed by direct image, and tensoring with two objects one after the other is tensoring
with their tensor product.

## Main results

* `InfinityCat.KernelFunctors.rightUnit`
* `InfinityCat.KernelFunctors.areNaturallyEquivalent_tensor_push_unit`
* `InfinityCat.KernelFunctors.areNaturallyEquivalent_tensor_tensor`
-/

universe u u₁ v₁

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite

namespace InfinityCat.KernelFunctors

variable {S : Type u₁} [Category.{v₁} S] {W : MorphismProperty S} {D : S → SSet.{u}}
  [∀ X, Quasicategory (D X)] (T : KernelFunctors W D)

/-- The unit is neutral on the right. -/
theorem rightUnit (X : S) :
    AreNaturallyEquivalent (lift (𝟙 (D X)) (SSet.const (T.unit X)) ≫ T.tensor X) (𝟙 (D X)) := by
  have h := (T.comm X).comp_left (lift (𝟙 (D X)) (SSet.const (T.unit X)))
  rw [lift_braiding_hom_assoc] at h
  exact h.trans (T.leftUnit X)

/-- **Tensoring with the direct image of the unit** is inverse image followed by direct image. -/
theorem areNaturallyEquivalent_tensor_push_unit {X Z : S} (γ : X ⟶ Z) :
    AreNaturallyEquivalent
      (lift (𝟙 (D Z)) (SSet.const ((T.push γ).app _ (T.unit X))) ≫ T.tensor Z)
      (T.pull γ ≫ T.push γ) := by
  have h := (T.projection γ).comp_left (lift (𝟙 (D Z)) (SSet.const (T.unit X)))
  rw [lift_whiskerLeft_assoc, const_comp, lift_whiskerRight_assoc, Category.id_comp] at h
  have h' := ((T.rightUnit X).comp_left (T.pull γ)).comp_right (T.push γ)
  rw [comp_lift_assoc, Category.comp_id, SSet.comp_const, Category.assoc] at h'
  exact h.symm.trans h'

omit [∀ X, Quasicategory (D X)] in
/-- Tensoring with two objects one after the other is tensoring with their tensor product. -/
theorem areNaturallyEquivalent_tensor_tensor {X : S} (x y : (D X) _⦋0⦌) :
    AreNaturallyEquivalent
      ((lift (𝟙 (D X)) (SSet.const x) ≫ T.tensor X) ≫ lift (𝟙 (D X)) (SSet.const y) ≫ T.tensor X)
      (lift (𝟙 (D X)) (SSet.const ((T.tensor X).app _ (x, y))) ≫ T.tensor X) := by
  have h := (T.assoc X).comp_left (lift (lift (𝟙 (D X)) (SSet.const x)) (SSet.const y))
  rw [lift_whiskerRight_assoc, lift_lift_associator_hom_assoc, lift_whiskerLeft_assoc] at h
  have e : lift (SSet.const x) (SSet.const y) ≫ T.tensor X =
      (SSet.const ((T.tensor X).app _ (x, y)) : D X ⟶ D X) :=
    SSet.const_comp (X := D X) (Y := D X ⊗ D X) (x, y) (T.tensor X)
  rw [e] at h
  rwa [Category.assoc, comp_lift_assoc (T.tensor X), Category.comp_id, SSet.comp_const,
    comp_lift_assoc, SSet.comp_const]

end InfinityCat.KernelFunctors
