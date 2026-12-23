import Canon.Lemmas.Links2.LinearAlgebra.TensorForms
import Canon.Published2.UniversalConstruction.Union

/-!
# The disjoint union of vectors

The value of the disjoint union at the vectors of two states.  If the invariant of closed objects is
multiplicative, then the disjoint union of vectors is an injective map.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Published2.UniversalConstruction

variable {C : Type*} [Category* C] [MonoidalCategory C] {A B : C}

/-- The disjoint union of the vectors of two states. -/
@[simp]
theorem union_tmul {k : Type*} [CommRing k] (θ : (𝟙_ C ⟶ 𝟙_ C) → k) (x : 𝟙_ C ⟶ A) (x' : 𝟙_ C ⟶ B) :
    union θ A B (vector (closedValue θ A) x ⊗ₜ vector (closedValue θ B) x') =
      vector (closedValue θ (A ⊗ B)) (sideBySide x x') := by
  refine (TensorProduct.lift.tmul _ _).trans ((LinearMap.liftQ₂_mk _ _ _ _).trans ?_)
  simp

/-- Two states side by side, closed by two tests side by side, give the composite of the two closed
objects. -/
theorem sideBySide_comp_tensorHom (x : 𝟙_ C ⟶ A) (x' : 𝟙_ C ⟶ B) (y : A ⟶ 𝟙_ C) (y' : B ⟶ 𝟙_ C) :
    sideBySide x x' ≫ (y ⊗ₘ y') ≫ (λ_ (𝟙_ C)).hom = (x ≫ y) ≫ x' ≫ y' := by
  rw [sideBySide_comp, tensorHom_def_assoc, leftUnitor_naturality, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc]
  simp [unitors_equal]

/-- If the invariant of closed objects is multiplicative, then the disjoint union of vectors is
injective. -/
theorem injective_union {k : Type*} [Field k] {θ : (𝟙_ C ⟶ 𝟙_ C) → k}
    (hθ : ∀ f g, θ (f ≫ g) = θ f * θ g) (A B : C) : Function.Injective (union θ A B) := by
  refine (injective_iff_map_eq_zero _).2 fun t ht => TensorForms.eq_zero_of_forall_map
    (fun _ => eq_zero_of_forall_evaluate) (fun _ => eq_zero_of_forall_evaluate) fun y y' => ?_
  rw [← map_zero (evaluate (closedValue θ (A ⊗ B)) ((y ⊗ₘ y') ≫ (λ_ (𝟙_ C)).hom)), ← ht]
  refine LinearMap.congr_fun (f := (TensorProduct.lid k k).toLinearMap ∘ₗ
    TensorProduct.map (evaluate (closedValue θ A) y) (evaluate (closedValue θ B) y'))
    (g := evaluate (closedValue θ (A ⊗ B)) ((y ⊗ₘ y') ≫ (λ_ (𝟙_ C)).hom) ∘ₗ union θ A B)
    (TensorProduct.ext (hom_ext fun x => hom_ext fun x' => ?_)) t
  simp [closedValue, sideBySide_comp_tensorHom, ← hθ]

end Published2.UniversalConstruction
