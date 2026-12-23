/-
Pillows that do not change a tetrahedron.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.Pairs
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Loop

/-!
# Pillows of unit lines

A pillow whose inner lines are units, up to one, does not change the tetrahedron below it, and every
pillow makes some coupon of a tetrahedron.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_unitPillow`: the pillow on a given tetrahedron.
* `FurtherTheorems.GeneralisedOrbifolds.exists_isPillowValue`: the tetrahedron that a pillow becomes.
-/

open CategoryTheory MonoidalCategory DefectTQFT

universe w v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A coupon with the ends of a tetrahedron is a map between its colours. -/
theorem HasEnds.exists_eq {p : Bool} {X : Fin 4 → C} {g : Arrow C} (h : HasEnds p X g) :
    ∃ f : X (cellPort p false 0) ⊗ X (cellPort p false 1) ⟶
      X (cellPort p true 0) ⊗ X (cellPort p true 1), g = Arrow.mk f := by
  refine ⟨eqToHom h.1.symm ≫ g.hom ≫ eqToHom h.2, ?_⟩
  exact ((Arrow.arrow_mk_eqToHom_comp _ _).trans (Arrow.arrow_mk_comp_eqToHom _ _)).symm

variable [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

attribute [local instance 10] hasRightDualUnit in
/-- A loop of the unit object does not change a map. -/
theorem loopLeft_unit (hθ : TensorCat.IsRibbon θ) {M N : C} (f : M ⟶ N) :
    loopLeft θ ((λ_ M).hom ≫ f ≫ (λ_ N).inv) = f := by
  have h : TensorCat.coevaluationTwisted θ (𝟙_ C) ≫ ε_ (𝟙_ C) ((𝟙_ C)ᘁ : C) = 𝟙 (𝟙_ C) := by
    rw [TensorCat.coevaluationTwisted, hθ.1.app_unit, MonoidalCategory.whiskerLeft_id,
      Category.comp_id, Category.assoc]
    exact Pivotal.coevaluation_comp_swapEvaluation_unit _
  have e : ((𝟙_ C)ᘁ : C) ◁ ((λ_ M).hom ≫ f ≫ (λ_ N).inv) ≫ (α_ ((𝟙_ C)ᘁ : C) (𝟙_ C) N).inv ≫
      ε_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ▷ N ≫ (λ_ N).hom = (α_ ((𝟙_ C)ᘁ : C) (𝟙_ C) M).inv ≫
        ε_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ▷ M ≫ (λ_ M).hom ≫ f := by
    calc _ = 𝟙 _ ⊗≫ ((((𝟙_ C)ᘁ : C) ⊗ 𝟙_ C) ◁ f ≫ ε_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ▷ N) ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 _ ⊗≫ (ε_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ▷ M ≫ (𝟙_ C) ◁ f) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
      _ = _ := by monoidal
  calc _ = 𝟙 _ ⊗≫ (TensorCat.coevaluationTwisted θ (𝟙_ C) ≫ ε_ (𝟙_ C) ((𝟙_ C)ᘁ : C)) ▷ M ⊗≫ f := by
        rw [loopLeft, e]
        monoidal
    _ = f := by rw [h]; monoidal

variable [Preadditive C] {k : Type w} [Semiring k] [Linear k C]

variable (k) in
/-- **A pillow of unit lines.** -/
theorem exists_unitPillow (hθ : TensorCat.IsRibbon θ) {σ : Bool} {X : Fin 4 → C} {g : Arrow C}
    (hg : HasEnds σ X g) : ∃ (a b c : C) (l u : Arrow C), HasEnds (!σ) ![a, b, c, X 1] l ∧
      HasEnds σ ![a, b, c, X 1] u ∧ IsPillowValue θ σ X (X 1) a b c g l u g (1 : k) := by
  have hloop : loopLeft θ (𝟙 (𝟙_ C ⊗ X 1) ≫ 𝟙 (𝟙_ C ⊗ X 1)) = 𝟙 (X 1) := by
    rw [← loopLeft_unit hθ (𝟙 (X 1))]
    simp
  refine ⟨X 1, 𝟙_ C, 𝟙_ C, Arrow.mk (𝟙 (𝟙_ C ⊗ X 1)), Arrow.mk (𝟙 (𝟙_ C ⊗ X 1)), ?_, ?_, ?_⟩
  · cases σ <;> exact ⟨rfl, rfl⟩
  · cases σ <;> exact ⟨rfl, rfl⟩
  · obtain ⟨f, rfl⟩ := hg.exists_eq
    cases σ
    · exact ⟨f, 𝟙 _, 𝟙 _, f, rfl, rfl, rfl, rfl, by
        rw [hloop, id_whiskerRight]
        exact (Category.id_comp f).trans (one_smul k f).symm⟩
    · exact ⟨f, 𝟙 _, 𝟙 _, f, rfl, rfl, rfl, rfl, by
        rw [hloop, id_whiskerRight]
        exact (Category.comp_id f).trans (one_smul k f).symm⟩

variable (k θ) in
/-- **The tetrahedron that a pillow becomes.** -/
theorem exists_isPillowValue {σ : Bool} {X : Fin 4 → C} {Y a b c : C} {g l u : Arrow C}
    (hg : HasEnds σ ![X 0, Y, X 2, X 3] g) (hl : HasEnds (!σ) ![a, b, c, Y] l)
    (hu : HasEnds σ ![a, b, c, X 1] u) : ∃ g₀, HasEnds σ X g₀ ∧
      IsPillowValue θ σ X Y a b c g l u g₀ (1 : k) := by
  obtain ⟨g, rfl⟩ := hg.exists_eq
  obtain ⟨l, rfl⟩ := hl.exists_eq
  obtain ⟨u, rfl⟩ := hu.exists_eq
  cases σ
  · exact ⟨_, ⟨rfl, rfl⟩, g, l, u, _, rfl, rfl, rfl, rfl, (one_smul _ _).symm⟩
  · exact ⟨_, ⟨rfl, rfl⟩, g, l, u, _, rfl, rfl, rfl, rfl, (one_smul _ _).symm⟩

end FurtherTheorems.GeneralisedOrbifolds
