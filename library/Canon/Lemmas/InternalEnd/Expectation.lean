/-
The algebraic expectation of the morphisms `c ⊙ X ⟶ d ⊙ X` onto the morphisms `c ⟶ d`.
-/
import Canon.Lemmas.InternalEnd.Kleisli

/-!
# The algebraic expectation from `Hom(c ⊙ X, d ⊙ X)` to `Hom(c, d)`

Let a monoidal category `C` act on a category `M`, let `A` be an algebra of internal
endomorphisms of an object `X` of `M`, and let `ε₀ : A ⟶ 𝟙` be a morphism of `C` (in the
applications a retraction of the unit of `A`).  Every morphism `s : c ⊙ X ⟶ d ⊙ X`, for `d` with
a dual, is `A.kleisli f` for a unique `f : c ⟶ d ⊗ A`, written `A.unkleisli s`, and

`A.expect ε₀ s = A.unkleisli s ≫ d ◁ ε₀ ≫ (ρ_ d).hom : c ⟶ d`.

* `TensorCat.InternalEnd.expect_actionHomLeft`: `A.expect ε₀ (g ⊵ₗ X) = g` when `η ≫ ε₀ = 𝟙`.
* `TensorCat.InternalEnd.expect_precomp`, `expect_postcomp`: the expectation is a map of
  bimodules over the morphisms of `C`.
* `TensorCat.InternalEnd.expect_amplify`: it commutes with acting by an object `z` on the left.
* `TensorCat.InternalEnd.expect_add`, `expect_smul`: it is linear for a bilinear action.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj

universe w v₁ u₁ v₂ u₂

namespace InternalEnd

section Generic

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] {X : M} (A : InternalEnd C X)

/-- The morphism `c ⟶ d ⊗ A` of a morphism `s : c ⊙ X ⟶ d ⊙ X`, for `d` with a dual: the one
with `A.kleisli (A.unkleisli s) = s`. -/
noncomputable def unkleisli {c d : C} [HasRightDual d] (s : c ⊙ₗ X ⟶ d ⊙ₗ X) : c ⟶ d ⊗ A.obj :=
  (Equiv.ofBijective _ (A.kleisli_bijective c d)).symm s

/-- `unkleisli` followed by `kleisli` is the identity. -/
@[simp]
theorem kleisli_unkleisli {c d : C} [HasRightDual d] (s : c ⊙ₗ X ⟶ d ⊙ₗ X) :
    A.kleisli (A.unkleisli s) = s :=
  (Equiv.ofBijective _ (A.kleisli_bijective c d)).apply_symm_apply s

/-- `kleisli` followed by `unkleisli` is the identity. -/
@[simp]
theorem unkleisli_kleisli {c d : C} [HasRightDual d] (f : c ⟶ d ⊗ A.obj) :
    A.unkleisli (A.kleisli f) = f :=
  (Equiv.ofBijective _ (A.kleisli_bijective c d)).symm_apply_apply f

/-- The algebraic expectation of a morphism `s : c ⊙ X ⟶ d ⊙ X` along `ε₀ : A ⟶ 𝟙`: the
morphism `c ⟶ d ⊗ A` of `s`, followed by `ε₀` on the factor `A`. -/
noncomputable def expect (ε₀ : A.obj ⟶ 𝟙_ C) {c d : C} [HasRightDual d]
    (s : c ⊙ₗ X ⟶ d ⊙ₗ X) : c ⟶ d :=
  A.unkleisli s ≫ d ◁ ε₀ ≫ (ρ_ d).hom

/-- The expectation of the morphism of `f : c ⟶ d ⊗ A`. -/
theorem expect_kleisli (ε₀ : A.obj ⟶ 𝟙_ C) {c d : C} [HasRightDual d] (f : c ⟶ d ⊗ A.obj) :
    A.expect ε₀ (A.kleisli f) = f ≫ d ◁ ε₀ ≫ (ρ_ d).hom := by
  rw [expect, unkleisli_kleisli]

/-- The expectation restricts to the identity on the morphisms of `C`, when `ε₀` is a
retraction of the unit of `A`. -/
theorem expect_actionHomLeft {ε₀ : A.obj ⟶ 𝟙_ C} (hε : η[A.obj] ≫ ε₀ = 𝟙 (𝟙_ C)) {c d : C}
    [HasRightDual d] (g : c ⟶ d) : A.expect ε₀ (g ⊵ₗ X) = g := by
  rw [← A.kleisli_unit g, expect_kleisli, Category.assoc, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hε, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Iso.inv_hom_id, Category.comp_id]

/-- The expectation commutes with precomposition by a morphism of `C`. -/
theorem expect_precomp (ε₀ : A.obj ⟶ 𝟙_ C) {c' c d : C} [HasRightDual d] (h : c' ⟶ c)
    (s : c ⊙ₗ X ⟶ d ⊙ₗ X) : A.expect ε₀ (h ⊵ₗ X ≫ s) = h ≫ A.expect ε₀ s := by
  conv_lhs => rw [← A.kleisli_unkleisli s, ← A.kleisli_precomp, expect_kleisli]
  rw [expect, Category.assoc]

/-- The expectation commutes with postcomposition by a morphism of `C`. -/
theorem expect_postcomp (ε₀ : A.obj ⟶ 𝟙_ C) {c d d' : C} [HasRightDual d] [HasRightDual d']
    (s : c ⊙ₗ X ⟶ d ⊙ₗ X) (g : d ⟶ d') : A.expect ε₀ (s ≫ g ⊵ₗ X) = A.expect ε₀ s ≫ g := by
  conv_lhs => rw [← A.kleisli_unkleisli s, ← A.kleisli_postcomp, expect_kleisli]
  rw [expect, Category.assoc, Category.assoc, Category.assoc, ← whisker_exchange_assoc,
    rightUnitor_naturality]

/-- The expectation commutes with acting by an object `z` on the left. -/
theorem expect_amplify (ε₀ : A.obj ⟶ 𝟙_ C) (z : C) {c d : C} [HasRightDual d]
    [HasRightDual (z ⊗ d)] (s : c ⊙ₗ X ⟶ d ⊙ₗ X) :
    A.expect ε₀ ((αₗ z c X).hom ≫ z ⊴ₗ s ≫ (αₗ z d X).inv) = z ◁ A.expect ε₀ s := by
  conv_lhs => rw [← A.kleisli_unkleisli s, ← A.kleisli_whiskerLeft, expect_kleisli]
  rw [expect, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  congr 1
  simp

end Generic

section Linear

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M] {X : M} (A : InternalEnd C X)

/-- For a bilinear action, `s ↦ A.unkleisli s` is the inverse of the linear isomorphism
`A.kleisliEquiv`. -/
theorem unkleisli_eq_kleisliEquiv_symm {c d : C} [HasRightDual d] (s : c ⊙ₗ X ⟶ d ⊙ₗ X) :
    A.unkleisli s = (A.kleisliEquiv k c d).symm s :=
  (A.kleisliEquiv k c d).injective (by
    rw [LinearEquiv.apply_symm_apply, kleisliEquiv_apply, kleisli_unkleisli])

include k in
/-- For a bilinear action the expectation is additive. -/
theorem expect_add (ε₀ : A.obj ⟶ 𝟙_ C) {c d : C} [HasRightDual d] (s t : c ⊙ₗ X ⟶ d ⊙ₗ X) :
    A.expect ε₀ (s + t) = A.expect ε₀ s + A.expect ε₀ t := by
  rw [expect, expect, expect, unkleisli_eq_kleisliEquiv_symm k, unkleisli_eq_kleisliEquiv_symm k,
    unkleisli_eq_kleisliEquiv_symm k, map_add, Preadditive.add_comp]

/-- For a bilinear action the expectation is linear. -/
theorem expect_smul (ε₀ : A.obj ⟶ 𝟙_ C) {c d : C} [HasRightDual d] (r : k)
    (s : c ⊙ₗ X ⟶ d ⊙ₗ X) : A.expect ε₀ (r • s) = r • A.expect ε₀ s := by
  rw [expect, expect, unkleisli_eq_kleisliEquiv_symm k, unkleisli_eq_kleisliEquiv_symm k,
    map_smul, Linear.smul_comp]

end Linear

end InternalEnd

end TensorCat
