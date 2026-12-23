/-
Morphisms between the objects `c ⊙ X` of a module category, through the algebra of internal
endomorphisms of `X`.
-/
import Canon.Lemmas.InternalEnd.Unit
import Canon.Lemmas.Ostrik.Lineator

/-!
# Morphisms `c ⊙ X ⟶ d ⊙ X` and the free modules of the internal endomorphisms

Let a monoidal category `C` act on a category `M`, and let `A` be an algebra of internal
endomorphisms of an object `X` of `M`, with evaluation `ev : A ⊙ X ⟶ X`.  A morphism
`f : c ⟶ d ⊗ A` of `C` gives the morphism
`A.kleisli f = f ⊵ₗ X ≫ (αₗ d A X).hom ≫ d ⊴ₗ ev : c ⊙ X ⟶ d ⊙ X` of `M`.

* `TensorCat.InternalEnd.kleisli_bijective`: when `d` has a dual, every morphism
  `c ⊙ X ⟶ d ⊙ X` is `A.kleisli f` for exactly one `f`.
* `TensorCat.InternalEnd.kleisli_comp`, `kleisli_unit`: composition corresponds to the
  composition of morphisms of free right `A`-modules, `f ≫ g ▷ A ≫ α ≫ e ◁ μ`, and a morphism
  `g` of `C`, seen as `g ≫ ρ⁻¹ ≫ d ◁ η`, corresponds to `g ⊵ₗ X`.
* `TensorCat.InternalEnd.kleisli_precomp`, `kleisli_postcomp`, `kleisli_whiskerLeft`:
  naturality, and compatibility with acting by an object `z` on the left.
* `TensorCat.InternalEnd.kleisliEquiv`: the linear isomorphism, for a bilinear action.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj

universe w v₁ u₁ v₂ u₂

namespace InternalEnd

section Generic

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] {X : M} (A : InternalEnd C X)

/-- The morphism `c ⊙ X ⟶ d ⊙ X` of a morphism `f : c ⟶ d ⊗ A`, for an algebra `A` of internal
endomorphisms of `X`: act on `X`, reassociate and evaluate. -/
def kleisli {c d : C} (f : c ⟶ d ⊗ A.obj) : c ⊙ₗ X ⟶ d ⊙ₗ X :=
  f ⊵ₗ X ≫ (αₗ d A.obj X).hom ≫ d ⊴ₗ A.ev

/-- When `d` has a dual, `f ↦ A.kleisli f` is a bijection from the morphisms `c ⟶ d ⊗ A` onto
the morphisms `c ⊙ X ⟶ d ⊙ X`: the object `d ⊗ A` is an internal Hom from `X` to `d ⊙ X`. -/
theorem kleisli_bijective (c d : C) [HasRightDual d] :
    Function.Bijective (A.kleisli : (c ⟶ d ⊗ A.obj) → (c ⊙ₗ X ⟶ d ⊙ₗ X)) := by
  let h := InternalHom.tensorLeft A.toInternalHom d (dᘁ)
  have key : ∀ f : c ⟶ h.obj, (h.homEquiv c).symm f = A.kleisli (c := c) (d := d) f := by
    intro f
    rw [InternalHom.homEquiv_symm_apply, InternalHom.tensorLeft_ev]
    rfl
  refine ⟨fun f g hfg => ?_, fun g => ⟨h.homEquiv c g, ?_⟩⟩
  · exact (h.homEquiv c).symm.injective (a₁ := f) (a₂ := g) ((key f).trans (hfg.trans (key g).symm))
  · rw [← key]
    exact (h.homEquiv c).symm_apply_apply g

/-- Precomposition with a morphism of `C`. -/
theorem kleisli_precomp {c' c d : C} (h : c' ⟶ c) (f : c ⟶ d ⊗ A.obj) :
    A.kleisli (h ≫ f) = h ⊵ₗ X ≫ A.kleisli f := by
  simp only [kleisli, comp_actionHomLeft, Category.assoc]

/-- Postcomposition with a morphism of `C`. -/
theorem kleisli_postcomp {c d d' : C} (f : c ⟶ d ⊗ A.obj) (g : d ⟶ d') :
    A.kleisli (f ≫ g ▷ A.obj) = A.kleisli f ≫ g ⊵ₗ X := by
  simp only [kleisli, comp_actionHomLeft, Category.assoc, whiskerRight_actionHomLeft,
    Iso.inv_hom_id_assoc, action_exchange]

/-- A morphism `g` of `C`, seen as the morphism `g ≫ ρ⁻¹ ≫ d ◁ η` of free modules, corresponds
to `g ⊵ₗ X`. -/
theorem kleisli_unit {c d : C} (g : c ⟶ d) :
    A.kleisli (g ≫ (ρ_ d).inv ≫ d ◁ η[A.obj]) = g ⊵ₗ X := by
  have h : (d ◁ η[A.obj]) ⊵ₗ X ≫ (αₗ d A.obj X).hom ≫ d ⊴ₗ A.ev = (ρ_ d).hom ⊵ₗ X := by
    rw [whiskerLeft_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      ← actionHomRight_comp, A.one_ev, rightUnitor_actionHom]
  rw [kleisli, comp_actionHomLeft, comp_actionHomLeft, Category.assoc, Category.assoc, h,
    ← comp_actionHomLeft, Iso.inv_hom_id, id_actionHomLeft, Category.comp_id]

/-- Composition of morphisms `c ⊙ X ⟶ d ⊙ X ⟶ e ⊙ X` is the composition of morphisms of free
right modules of `A`: through the multiplication of `A`. -/
theorem kleisli_comp {c d e : C} (f : c ⟶ d ⊗ A.obj) (g : d ⟶ e ⊗ A.obj) :
    A.kleisli (f ≫ g ▷ A.obj ≫ (α_ e A.obj A.obj).hom ≫ e ◁ μ[A.obj]) =
      A.kleisli f ≫ A.kleisli g := by
  have h1 : (e ◁ μ[A.obj]) ⊵ₗ X ≫ (αₗ e A.obj X).hom ≫ e ⊴ₗ A.ev =
      (αₗ e (A.obj ⊗ A.obj) X).hom ≫ e ⊴ₗ (αₗ A.obj A.obj X).hom ≫
        e ⊴ₗ A.obj ⊴ₗ A.ev ≫ e ⊴ₗ A.ev := by
    rw [whiskerLeft_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      ← actionHomRight_comp, A.mul_ev, actionHomRight_comp, actionHomRight_comp]
  have h3 : (g ▷ A.obj) ⊵ₗ X ≫ (αₗ (e ⊗ A.obj) A.obj X).hom =
      (αₗ d A.obj X).hom ≫ g ⊵ₗ (A.obj ⊙ₗ X) := by
    rw [whiskerRight_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  have h4 : g ⊵ₗ (A.obj ⊙ₗ X) ≫ (αₗ e A.obj (A.obj ⊙ₗ X)).hom ≫ e ⊴ₗ A.obj ⊴ₗ A.ev =
      d ⊴ₗ A.ev ≫ g ⊵ₗ X ≫ (αₗ e A.obj X).hom := by
    rw [action_exchange_assoc, tensor_actionHomRight, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  calc A.kleisli (f ≫ g ▷ A.obj ≫ (α_ e A.obj A.obj).hom ≫ e ◁ μ[A.obj])
      = f ⊵ₗ X ≫ (g ▷ A.obj) ⊵ₗ X ≫ (α_ e A.obj A.obj).hom ⊵ₗ X ≫
          (e ◁ μ[A.obj]) ⊵ₗ X ≫ (αₗ e A.obj X).hom ≫ e ⊴ₗ A.ev := by
        simp only [kleisli, comp_actionHomLeft, Category.assoc]
    _ = f ⊵ₗ X ≫ (g ▷ A.obj) ⊵ₗ X ≫ (αₗ (e ⊗ A.obj) A.obj X).hom ≫
          (αₗ e A.obj (A.obj ⊙ₗ X)).hom ≫ e ⊴ₗ A.obj ⊴ₗ A.ev ≫ e ⊴ₗ A.ev := by
        rw [h1, associator_actionHom_assoc]
    _ = f ⊵ₗ X ≫ (αₗ d A.obj X).hom ≫ d ⊴ₗ A.ev ≫ g ⊵ₗ X ≫ (αₗ e A.obj X).hom ≫
          e ⊴ₗ A.ev := by
        rw [reassoc_of% h3, reassoc_of% h4]
    _ = A.kleisli f ≫ A.kleisli g := by
        simp only [kleisli, Category.assoc]

/-- Acting by an object `z` on the left. -/
theorem kleisli_whiskerLeft (z : C) {c d : C} (f : c ⟶ d ⊗ A.obj) :
    A.kleisli (z ◁ f ≫ (α_ z d A.obj).inv) =
      (αₗ z c X).hom ≫ z ⊴ₗ A.kleisli f ≫ (αₗ z d X).inv := by
  have h1 : (α_ z d A.obj).inv ⊵ₗ X ≫ (αₗ (z ⊗ d) A.obj X).hom ≫ (αₗ z d (A.obj ⊙ₗ X)).hom =
      (αₗ z (d ⊗ A.obj) X).hom ≫ z ⊴ₗ (αₗ d A.obj X).hom := by
    rw [← associator_actionHom, ← comp_actionHomLeft_assoc, Iso.inv_hom_id, id_actionHomLeft,
      Category.id_comp]
  calc A.kleisli (z ◁ f ≫ (α_ z d A.obj).inv)
      = (αₗ z c X).hom ≫ z ⊴ₗ f ⊵ₗ X ≫ (αₗ z (d ⊗ A.obj) X).inv ≫
          (α_ z d A.obj).inv ⊵ₗ X ≫ (αₗ (z ⊗ d) A.obj X).hom ≫ (αₗ z d (A.obj ⊙ₗ X)).hom ≫
            z ⊴ₗ d ⊴ₗ A.ev ≫ (αₗ z d X).inv := by
        simp only [kleisli, comp_actionHomLeft, Category.assoc, whiskerLeft_actionHomLeft,
          tensor_actionHomRight]
    _ = (αₗ z c X).hom ≫ z ⊴ₗ A.kleisli f ≫ (αₗ z d X).inv := by
        rw [reassoc_of% h1, Iso.inv_hom_id_assoc]
        simp only [kleisli, actionHomRight_comp, Category.assoc]

end Generic

section Linear

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M] {X : M} (A : InternalEnd C X)

include k in
/-- For a bilinear action, `f ↦ A.kleisli f` is additive. -/
theorem kleisli_add {c d : C} (f g : c ⟶ d ⊗ A.obj) :
    A.kleisli (f + g) = A.kleisli f + A.kleisli g := by
  simp only [kleisli, ActionLinear.add_actionHomLeft (k := k), Preadditive.add_comp]

/-- For a bilinear action, `f ↦ A.kleisli f` is linear. -/
theorem kleisli_smul {c d : C} (r : k) (f : c ⟶ d ⊗ A.obj) :
    A.kleisli (r • f) = r • A.kleisli f := by
  simp only [kleisli, ActionLinear.smul_actionHomLeft, Linear.smul_comp]

/-- For a bilinear action and an object `d` with a dual, the linear isomorphism
`f ↦ A.kleisli f` from the morphisms `c ⟶ d ⊗ A` onto the morphisms `c ⊙ X ⟶ d ⊙ X`. -/
noncomputable def kleisliEquiv (c d : C) [HasRightDual d] :
    (c ⟶ d ⊗ A.obj) ≃ₗ[k] (c ⊙ₗ X ⟶ d ⊙ₗ X) :=
  LinearEquiv.ofBijective
    { toFun := A.kleisli
      map_add' := A.kleisli_add k
      map_smul' := A.kleisli_smul k }
    (A.kleisli_bijective c d)

/-- The linear equivalence `kleisliEquiv` is the function `kleisli`. -/
@[simp]
theorem kleisliEquiv_apply (c d : C) [HasRightDual d] (f : c ⟶ d ⊗ A.obj) :
    A.kleisliEquiv k c d f = A.kleisli f :=
  rfl

end Linear

end InternalEnd

end TensorCat
