/-
The endomorphisms of the unit object of a linear monoidal category.
-/
import Canon.ModifiedTrace
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The endomorphisms of the unit object of a linear monoidal category

If the endomorphisms of the unit object of a monoidal category with bilinear tensor product are the
scalars, then the ring of these endomorphisms is the ring of scalars, and it acts on all morphisms
by the tensor product.
-/

namespace Supplements

open CategoryTheory MonoidalCategory

universe w v u

/-- The scalars are the endomorphisms of the unit object and act by the tensor product when the
tensor product is bilinear and the unit object has no other endomorphisms. -/
theorem exists_ringEquiv_end {k : Type w} [CommRing k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (h : ModifiedTrace.IsSimple k (𝟙_ C)) :
    ∃ e : k ≃+* End (𝟙_ C), ∀ (a : k) {V W : C} (f : V ⟶ W),
      a • f = (λ_ V).inv ≫ (e a ⊗ₘ f) ≫ (λ_ W).hom := by
  have h' : (algebraMap k (End (𝟙_ C)) : k → End (𝟙_ C)) = fun a => a • 𝟙 (𝟙_ C) :=
    funext Algebra.algebraMap_eq_smul_one
  refine ⟨.ofBijective (algebraMap k (End (𝟙_ C))) (h' ▸ h), fun a V W f => ?_⟩
  change a • f = (λ_ V).inv ≫ (algebraMap k (End (𝟙_ C)) a ⊗ₘ f) ≫ (λ_ W).hom
  rw [h', tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.smul_comp,
    Linear.comp_smul]
  simp

end Supplements
