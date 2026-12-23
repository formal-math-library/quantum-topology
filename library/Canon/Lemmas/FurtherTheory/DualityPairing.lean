/-
The duality pairing of three legs in a ribbon category.
-/
import Canon.Lemmas.TensorCat.Shadow.Legs
import Canon.TensorCat.DualityPairing
import Canon.TensorCat.TwistPivotal

/-!
# The duality pairing of a ribbon category

With the pivotal structure of a twist the evaluations of legs are the caps of two opposite legs, so
that the duality pairing of three legs is the pairing of two opposite germs.
-/

noncomputable section

open CategoryTheory MonoidalCategory PivotalCategoryB StringDiagram TensorCat TensorCat.Shadow

universe w v u

namespace FurtherTheory.DualityPairing

section Nested

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {ι : Type*} (V : ι → C)

/-- The evaluation of one leg. -/
theorem nestedCap_one (z : ι × Bool) : nestedCap V [z] = legCap V z := by
  change ((ρ_ (legObj V z)).inv ⊗ₘ (λ_ (legObj V (negLeg z))).inv) ≫ (α_ _ _ _).hom ≫
    legObj V z ◁ ((α_ _ _ _).inv ≫ (λ_ (𝟙_ C)).hom ▷ legObj V (negLeg z) ≫ (λ_ _).hom) ≫
      legCap V z = _
  monoidal

/-- The nested evaluations of two legs. -/
theorem nestedCap_two (y z : ι × Bool) :
    nestedCap V [y, z] = nestCap (legCap V y) (legCap V z) := by
  change (𝟙 (legObj V y ⊗ legObj V z) ⊗ₘ 𝟙 (legObj V (negLeg z) ⊗ legObj V (negLeg y))) ≫
    (α_ _ _ _).hom ≫ legObj V y ◁ ((α_ (legObj V z) _ _).inv ≫
      nestedCap V [z] ▷ legObj V (negLeg y) ≫ (λ_ _).hom) ≫ legCap V y = _
  rw [nestedCap_one]
  simp only [nestCap]
  monoidal

/-- The nested evaluations of three legs. -/
theorem nestedCap_three (x y z : ι × Bool) :
    nestedCap V [x, y, z] = tripleCap (legCap V x) (legCap V y) (legCap V z) := by
  change (𝟙 (legObj V x ⊗ (legObj V y ⊗ legObj V z)) ⊗ₘ
      (legObj V (negLeg z) ◁ 𝟙 (legObj V (negLeg y) ⊗ legObj V (negLeg x)) ≫ (α_ _ _ _).inv)) ≫
    (α_ _ _ _).hom ≫ legObj V x ◁ ((α_ (legObj V y ⊗ legObj V z) _ _).inv ≫
      nestedCap V [y, z] ▷ legObj V (negLeg x) ≫ (λ_ _).hom) ≫ legCap V x = _
  rw [nestedCap_two]
  simp only [tripleCap, nestCap]
  monoidal

end Nested

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {ι : Type*} (V : ι → C)

/-- The evaluation of a leg for the pivotal structure of a twist is the cap of two opposite
legs. -/
theorem legCap_twistPivotal (hθ : IsTwist θ) (x : ι × Bool) :
    (letI := twistPivotal θ hθ; legCap V x) = legPairing θ V x := by
  obtain ⟨i, _ | _⟩ := x
  · rfl
  · show (θ.hom.app (V i) ≫ drinfeldMorphism (V i)) ▷ ((V i)ᘁ : C) ≫
      ε_ ((V i)ᘁ : C) (((V i)ᘁ : C)ᘁ : C) = _
    rw [comp_whiskerRight, Category.assoc]
    exact congrArg (θ.hom.app (V i) ▷ ((V i)ᘁ : C) ≫ ·)
      (drinfeldMorphism_whiskerRight_comp_evaluation (V i))

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]

/-- In a ribbon category the duality pairing of three legs is the pairing of two opposite
germs. -/
theorem dualityPairing_twistPivotal (hθ : IsTwist θ) {x y z : ι × Bool}
    (f : multiplicitySpace V x y z)
    (g : multiplicitySpace V (negLeg z) (negLeg y) (negLeg x)) :
    (letI := twistPivotal θ hθ; dualityPairing k V [x, y, z] f g) =
      multiplicityPairing k θ V f g := by
  let := twistPivotal θ hθ
  rw [multiplicityPairing_eq_pairVectors]
  refine congrArg (endScalar k) ?_
  have h := fun ℓ => legCap_twistPivotal V hθ ℓ
  simp only [← h]
  rw [← nestedCap_three]
  rfl

end FurtherTheory.DualityPairing
