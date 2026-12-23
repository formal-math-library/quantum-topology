/-
The associator of a monoidal category is determined by its arrow modules.
-/
import Mathlib.CategoryTheory.Generator.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Rigidity through arrow modules

Let `X` be an object of a monoidal category `C`.  The arrow module of `X` has as objects the
morphisms `X ⊗ m₀ ⟶ m₁`, and `C` acts on the two ends from the right.  A structure on it that
only agrees with that one as a functor of two variables has, at the free object `𝟙 ↦ X`, its two
components joined by the arrow.  If `C` is rigid and `X` a separator, this determines the structure
at every object of the target end.

* `HigherFusion.ArrowModule.eq_of_retracts`: two natural transformations of additive functors
  that agree at a generator are equal.
* `HigherFusion.ArrowModule.eq_of_whiskerRight_comp`: a separator separates the morphisms out of
  tensor products.
* `HigherFusion.ArrowModule.associator_eq`: a second associator on the tensor product that acts
  on the arrow module is carried to the given one by a tensorator.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace HigherFusion.ArrowModule

section

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Every object is a finite sum of retracts of `X`. -/
def GeneratesByRetracts (X : C) : Prop :=
  ∀ x : C, ∃ (n : ℕ) (s : Fin n → (x ⟶ X)) (r : Fin n → (X ⟶ x)), ∑ i, s i ≫ r i = 𝟙 x

/-- Two natural transformations of additive functors that agree at a generator are equal. -/
theorem eq_of_retracts {X : C} (hX : GeneratesByRetracts X) {F G : C → C}
    (Fm : ∀ {x y : C}, (x ⟶ y) → (F x ⟶ F y)) (Gm : ∀ {x y : C}, (x ⟶ y) → (G x ⟶ G y))
    (hF : ∀ {x : C} {n : ℕ} (s : Fin n → (x ⟶ X)) (r : Fin n → (X ⟶ x)),
      ∑ i, s i ≫ r i = 𝟙 x → ∑ i, Fm (s i) ≫ Fm (r i) = 𝟙 (F x))
    (η θ : ∀ x, F x ⟶ G x) (hη : ∀ {x y : C} (f : x ⟶ y), Fm f ≫ η y = η x ≫ Gm f)
    (hθ : ∀ {x y : C} (f : x ⟶ y), Fm f ≫ θ y = θ x ≫ Gm f) (h : η X = θ X) (x : C) :
    η x = θ x := by
  obtain ⟨n, s, r, hsr⟩ := hX x
  rw [← Category.id_comp (η x), ← Category.id_comp (θ x), ← hF s r hsr,
    Preadditive.sum_comp, Preadditive.sum_comp]
  simp [hη, hθ, h]

/-- An object of whose retracts every object is a finite sum is a separator. -/
theorem GeneratesByRetracts.isSeparator {X : C} (hX : GeneratesByRetracts X) : IsSeparator X :=
  (isSeparator_def X).2 fun x _ f g h => by
    obtain ⟨n, s, r, hsr⟩ := hX x
    rw [← Category.id_comp f, ← Category.id_comp g, ← hsr, Preadditive.sum_comp,
      Preadditive.sum_comp]
    simp [h]

end

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C} (hX : IsSeparator X)

include hX

/-- Morphisms out of `x ⊗ c` are determined by their composites with the morphisms `r ▷ c` out of
`X ⊗ c`. -/
theorem eq_of_whiskerRight_comp {x c z : C} [HasRightDual c] {f g : x ⊗ c ⟶ z}
    (h : ∀ r : X ⟶ x, r ▷ c ≫ f = r ▷ c ≫ g) : f = g := by
  obtain ⟨f, rfl⟩ := (tensorRightHomEquiv x c cᘁ z).symm.surjective f
  obtain ⟨g, rfl⟩ := (tensorRightHomEquiv x c cᘁ z).symm.surjective g
  simp only [← tensorRightHomEquiv_symm_naturality, EmbeddingLike.apply_eq_iff_eq] at h ⊢
  exact (isSeparator_def X).1 hX _ _ h

variable [RightRigidCategory C]

/-- A natural family `ν` at the target end of the arrow module that is `α ≫ X ◁ j` at `X` is
`α ≫ x ◁ j` at every `x`. -/
theorem eq_associator_comp {c d e : C} (j : c ⊗ d ⟶ e) (ν : ∀ x, (x ⊗ c) ⊗ d ⟶ x ⊗ e)
    (hν : ∀ {x y : C} (f : x ⟶ y), (f ▷ c) ▷ d ≫ ν y = ν x ≫ f ▷ e)
    (h : ν X = (α_ X c d).hom ≫ X ◁ j) (x : C) : ν x = (α_ x c d).hom ≫ x ◁ j := by
  rw [← Iso.inv_comp_eq]
  refine eq_of_whiskerRight_comp hX fun r => ?_
  rw [associator_inv_naturality_left_assoc, hν, h, Category.assoc, Iso.inv_hom_id_assoc,
    whisker_exchange]

/-- Let `a` be a second associator, and let `ν`, with `j`, be an action of it on the two ends of
the arrow module that agrees with the tensor product as a functor.  Then `j` is a tensorator from
the tensor product with `α` to the one with `a`. -/
theorem associator_eq (a : ∀ c d e : C, (c ⊗ d) ⊗ e ⟶ c ⊗ (d ⊗ e))
    (j : ∀ c d : C, c ⊗ d ⟶ c ⊗ d) (ν : ∀ x c d : C, (x ⊗ c) ⊗ d ⟶ x ⊗ (c ⊗ d))
    (hν : ∀ {x y : C} (f : x ⟶ y) (c d : C), (f ▷ c) ▷ d ≫ ν y c d = ν x c d ≫ f ▷ (c ⊗ d))
    (harrow : ∀ c d, ν X c d = (α_ X c d).hom ≫ X ◁ j c d)
    (hpentagon : ∀ x c d e, ν (x ⊗ c) d e ≫ ν x c (d ⊗ e) =
      ν x c d ▷ e ≫ ν x (c ⊗ d) e ≫ x ◁ a c d e)
    (c d e : C) :
    (α_ c d e).hom ≫ c ◁ j d e ≫ j c (d ⊗ e) = j c d ▷ e ≫ j (c ⊗ d) e ≫ a c d e := by
  have h : ∀ x c d, ν x c d = (α_ x c d).hom ≫ x ◁ j c d := fun x c d =>
    eq_associator_comp hX (j c d) (ν · c d) (hν · c d) (harrow c d) x
  have key := hpentagon (𝟙_ C) c d e
  simp only [h, Category.assoc] at key
  rw [← cancel_epi (((λ_ c).hom ▷ d) ▷ e)]
  have e₁ : ((λ_ c).hom ▷ d) ▷ e ≫ (α_ c d e).hom ≫ c ◁ j d e ≫ j c (d ⊗ e) =
      (α_ (𝟙_ C ⊗ c) d e).hom ≫ (𝟙_ C ⊗ c) ◁ j d e ≫ (α_ (𝟙_ C) c (d ⊗ e)).hom ≫
        𝟙_ C ◁ j c (d ⊗ e) ≫ (λ_ (c ⊗ (d ⊗ e))).hom := by
    monoidal
  have e₂ : ((λ_ c).hom ▷ d) ▷ e ≫ j c d ▷ e ≫ j (c ⊗ d) e ≫ a c d e =
      ((α_ (𝟙_ C) c d).hom ≫ 𝟙_ C ◁ j c d) ▷ e ≫ (α_ (𝟙_ C) (c ⊗ d) e).hom ≫
        𝟙_ C ◁ j (c ⊗ d) e ≫ 𝟙_ C ◁ a c d e ≫ (λ_ (c ⊗ (d ⊗ e))).hom := by
    monoidal
  rw [e₁, e₂, reassoc_of% key]

end HigherFusion.ArrowModule
