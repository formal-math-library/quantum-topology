/-
Twisting twice along a parity.
-/
import Canon.KazhdanWenzl.ParityTwist
import Canon.TensorCat.Functor
import Canon.Lemmas.TensorCat.TwistRigid

/-!
# Twisting twice along a parity

* `TubaWenzl.ParityTwist.grading`: the parity of a category is a parity of its twist along it.
* `TubaWenzl.ParityTwist.isTensorEquivalent_twist`: twisting twice by the same fourth root of unity
  gives back the monoidal category, as the associativity scalars square to `1`.
-/

open CategoryTheory MonoidalCategory TensorCat groupCohomology

namespace TubaWenzl.ParityTwist

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  (γ : Grading (Multiplicative (ZMod 2)) C) (ξ : kˣ) (hξ : ξ ^ 4 = 1)

/-- The parity of `C` on its twist, with the same components. -/
noncomputable def grading : Grading (Multiplicative (ZMod 2)) (ParityTwist γ ξ hξ).1 where
  component g := γ.component g
  tensor_mem hX hY := γ.tensor_mem hX hY
  eq_zero_of_ne h _ _ hX hY f := γ.eq_zero_of_ne h hX hY f
  unit_mem := γ.unit_mem
  exists_decomposition X := γ.exists_decomposition X
  biproduct_mem g _ _ b hb h := γ.biproduct_mem g b hb h
  isClosedUnderIsomorphisms g := γ.isClosedUnderIsomorphisms g
  isClosedUnderKernels g := γ.isClosedUnderKernels g
  isClosedUnderCokernels g := γ.isClosedUnderCokernels g
  monoidalPreadditive := inferInstance

omit [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] in
/-- The associativity scalars of a fourth root of unity are signs. -/
theorem cyclicAssoc_inv (hξ : ξ ^ 4 = 1) (a b c : Multiplicative (ZMod 2)) :
    (cyclicAssoc (n := 2) ξ a b c)⁻¹ = cyclicAssoc (n := 2) ξ a b c := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [cyclicAssoc, ← pow_add, ← two_mul, ← mul_assoc, pow_mul, show 2 * 2 = 4 from rfl, hξ, one_pow]

omit [BraidedCategory C] in
/-- Twisting the associativity twice gives it back. -/
theorem scale₃_comp_scale₃ (hξ : ξ ^ 4 = 1) (X Y Z : C) :
    γ.scale₃ (fun a b c => ((cyclicAssoc (n := 2) ξ a b c : kˣ) : k)) X Y Z ≫
      γ.scale₃ (fun a b c => ((cyclicAssoc (n := 2) ξ a b c : kˣ) : k)) X Y Z = 𝟙 _ := by
  have h := (γ.twistAssociator (cyclicAssoc (n := 2) ξ) X Y Z).hom_inv_id
  simp only [Grading.twistAssociator, Category.assoc, Iso.hom_inv_id_assoc,
    cyclicAssoc_inv ξ hξ] at h
  exact h

omit [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] in
/-- The scalars of the twisted unit isomorphisms are trivial. -/
theorem scale_eq_id (u : Multiplicative (ZMod 2) → k) (hu : ∀ a, u a = 1) (X : C) :
    γ.scale u X = 𝟙 X := by
  simp only [Grading.scale, hu, one_smul, Grading.sum_degrees_proj]

/-- Twisting twice along a parity gives back the monoidal category. -/
theorem isTensorEquivalent_twist :
    IsTensorEquivalent k C (ParityTwist (grading γ ξ hξ) ξ hξ).1 := by
  let F : C ⥤ (ParityTwist (grading γ ξ hξ) ξ hξ).1 :=
    (𝟭 C : C ⥤ C)
  have h1' : ∀ a : Multiplicative (ZMod 2),
      (((cyclicAssoc (n := 2) ξ 1 1 a)⁻¹ : kˣ) : k) = 1 := fun a => by simp [cyclicAssoc]
  have h1'' : ∀ a : Multiplicative (ZMod 2), ((cyclicAssoc (n := 2) ξ a 1 1 : kˣ) : k) = 1 := fun a => by
    simp [cyclicAssoc]
  let core : F.CoreMonoidal :=
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun {X Y} f Z => by
        change f ▷ Z ≫ 𝟙 _ = 𝟙 _ ≫ f ▷ Z
        rw [Category.id_comp, Category.comp_id]
      μIso_hom_natural_right := fun {X Y} Z f => by
        change Z ◁ f ≫ 𝟙 _ = 𝟙 _ ≫ Z ◁ f
        rw [Category.id_comp, Category.comp_id]
      associativity := fun X Y Z => by
        change (𝟙 (X ⊗ Y)) ▷ Z ≫ 𝟙 _ ≫ (α_ X Y Z).hom =
          ((grading γ ξ hξ).scale₃ (fun a b c => ((cyclicAssoc (n := 2) ξ a b c : kˣ) : k)) X Y Z ≫
            γ.scale₃ (fun a b c => ((cyclicAssoc (n := 2) ξ a b c : kˣ) : k)) X Y Z ≫ (α_ X Y Z).hom) ≫
            X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 _
        rw [id_whiskerRight, MonoidalCategory.whiskerLeft_id]
        simp only [Category.id_comp]
        have key : (α_ X Y Z).hom =
            ((γ.scale₃ (fun a b c => ((cyclicAssoc (n := 2) ξ a b c : kˣ) : k)) X Y Z ≫
              γ.scale₃ (fun a b c => ((cyclicAssoc (n := 2) ξ a b c : kˣ) : k)) X Y Z ≫
                (α_ X Y Z).hom) ≫ 𝟙 _ ≫ 𝟙 _) := by
          rw [Category.comp_id, Category.comp_id, ← Category.assoc,
            scale₃_comp_scale₃ γ ξ hξ X Y Z, Category.id_comp]
        exact key
      left_unitality := fun X => by
        change ((λ_ X).hom ≫ γ.scale (fun a => (((cyclicAssoc (n := 2) ξ 1 1 a)⁻¹ : kˣ) : k)) X) ≫
          (grading γ ξ hξ).scale (fun a => (((cyclicAssoc (n := 2) ξ 1 1 a)⁻¹ : kˣ) : k)) X =
            𝟙 (𝟙_ C) ▷ X ≫ 𝟙 _ ≫ (λ_ X).hom
        rw [scale_eq_id γ _ h1']
        erw [scale_eq_id (grading γ ξ hξ) _ h1', Category.comp_id, Category.comp_id]
        rw [id_whiskerRight]
        simp
      right_unitality := fun X => by
        change ((ρ_ X).hom ≫ γ.scale (fun a => ((cyclicAssoc (n := 2) ξ a 1 1 : kˣ) : k)) X) ≫
          (grading γ ξ hξ).scale (fun a => ((cyclicAssoc (n := 2) ξ a 1 1 : kˣ) : k)) X =
            X ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ (ρ_ X).hom
        rw [scale_eq_id γ _ h1'']
        erw [scale_eq_id (grading γ ξ hξ) _ h1'', Category.comp_id, Category.comp_id]
        rw [MonoidalCategory.whiskerLeft_id]
        simp }
  exact ⟨F, core.toMonoidal,
    ⟨(inferInstance : (𝟭 C).Additive), (inferInstance : Functor.Linear k (𝟭 C)),
      (inferInstance : (𝟭 C).Faithful), (inferInstance : Limits.PreservesFiniteLimits (𝟭 C)),
      (inferInstance : Limits.PreservesFiniteColimits (𝟭 C))⟩,
    (inferInstance : (𝟭 C).IsEquivalence)⟩

end TubaWenzl.ParityTwist
