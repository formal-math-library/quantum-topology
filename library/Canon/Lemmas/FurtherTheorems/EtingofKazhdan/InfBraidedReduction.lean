/-
The infinitesimal braiding of a braided category that is symmetric modulo a scalar.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.InfBraided
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.Reduction

/-!
# Braided categories that are symmetric modulo a scalar

Let `h` be a nonzerodivisor on the morphisms of an `R`-linear braided category, and assume that the
double braiding of any two objects is `1 + h • p`.  Then the reduction modulo `h` is a symmetric
monoidal category, and the classes of the morphisms `p` are an infinitesimal braiding of it.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.Reduction.symmetricOfSquare`: the symmetric monoidal category.
* `FurtherTheorems.EtingofKazhdan.Reduction.infBraidedOfSquare`: the infinitesimal braiding.
-/

noncomputable section

universe v u w

open CategoryTheory MonoidalCategory

namespace FurtherTheorems.EtingofKazhdan.Reduction

variable {R : Type w} [CommRing R] {h : R} {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear R C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C]
  [BraidedCategory C] {p : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y}
  (hp : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) + h • p X Y)

include hp in
/-- The reduction of a braided category that is symmetric modulo `h` is symmetric. -/
@[instance_reducible]
def symmetricOfSquare : SymmetricCategory (Reduction h C) where
  symmetry X Y := red_eq_iff.2 ⟨p X.of Y.of, hp X.of Y.of⟩

variable (hreg : ∀ {X Y : C} {f : X ⟶ Y}, h • f = 0 → f = 0)

include hp hreg in
/-- The double braiding is additive in the second factor to first order. -/
theorem square_tensor (X Y Z : C) : p X (Y ⊗ Z) =
    (α_ X Y Z).inv ≫ p X Y ▷ Z ≫ (α_ X Y Z).hom + swapLeft X Y Z ≫ Y ◁ p X Z ≫ swapLeft Y X Z := by
  have h₁ : (β_ X (Y ⊗ Z)).hom ≫ (β_ (Y ⊗ Z) X).hom =
      swapLeft X Y Z ≫ Y ◁ ((β_ X Z).hom ≫ (β_ Z X).hom) ≫ swapLeft Y X Z := by
    simp [swapLeft]
  have h₂ : swapLeft X Y Z ≫ swapLeft Y X Z =
      (α_ X Y Z).inv ≫ ((β_ X Y).hom ≫ (β_ Y X).hom) ▷ Z ≫ (α_ X Y Z).hom := by
    simp [swapLeft]
  rw [hp X (Y ⊗ Z), hp X Z, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
    Preadditive.comp_add, MonoidalCategory.whiskerLeft_id, Category.id_comp, h₂, hp X Y,
    MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add,
    id_whiskerRight, Category.id_comp, Iso.inv_hom_id, add_assoc, add_right_inj] at h₁
  refine sub_eq_zero.1 (hreg ?_)
  rw [smul_sub, h₁, smul_add]
  simp

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
include hp hreg in
/-- The double braiding is natural to first order. -/
theorem square_naturality {X X' : C} (f : X ⟶ X') (Y : C) :
    f ▷ Y ≫ p X' Y = p X Y ≫ f ▷ Y := by
  have h₁ : f ▷ Y ≫ (β_ X' Y).hom ≫ (β_ Y X').hom = (β_ X Y).hom ≫ (β_ Y X).hom ≫ f ▷ Y := by
    simp
  rw [hp, reassoc_of% hp X Y, Preadditive.comp_add, Preadditive.add_comp, Category.comp_id,
    Category.id_comp, add_right_inj, Linear.comp_smul, Linear.smul_comp] at h₁
  exact sub_eq_zero.1 (hreg (by rw [smul_sub, h₁, sub_self]))

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
include hp hreg in
/-- The double braiding commutes with the braiding to first order. -/
theorem square_braiding (X Y : C) : p X Y ≫ (β_ X Y).hom = (β_ X Y).hom ≫ p Y X := by
  have h₁ : ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (β_ X Y).hom =
      (β_ X Y).hom ≫ (β_ Y X).hom ≫ (β_ X Y).hom := Category.assoc _ _ _
  rw [hp, hp, Preadditive.comp_add, Preadditive.add_comp, Category.comp_id, Category.id_comp,
    add_right_inj, Linear.comp_smul, Linear.smul_comp] at h₁
  exact sub_eq_zero.1 (hreg (by rw [smul_sub, h₁, sub_self]))

/-- The infinitesimal braiding of the reduction of a braided category that is symmetric modulo
`h`. -/
@[instance_reducible]
def infBraidedOfSquare :
    letI := symmetricOfSquare hp
    InfBraided (Reduction h C) :=
  letI := symmetricOfSquare hp
  { t := fun X Y => red h (p X.of Y.of)
    whiskerRight_t := by
      intro X X'
      exact ind fun f Y => congrArg (red h) (square_naturality hp hreg f Y.of)
    t_braiding := fun X Y => congrArg (red h) (square_braiding hp hreg X.of Y.of)
    t_tensor := fun X Y Z => congrArg (red h) (square_tensor hp hreg X.of Y.of Z.of) }

end FurtherTheorems.EtingofKazhdan.Reduction
