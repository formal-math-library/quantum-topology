/-
Morphisms into an internal Hom, read through the evaluation.
-/
import Canon.Published2.InternalHom.Balancing
import Canon.Published2.InternalHom.Dual

/-!
# Transposes of the canonical maps between internal Homs

A morphism `f : z ⟶ Hom(m, n)` is determined by its transpose `f ⊙ m` followed by the evaluation
`Hom(m, n) ⊙ m ⟶ n`.

* `Published2.InternalHom.hom_ext`: the morphism is determined by its transpose.
* `Published2.InternalHom.map_ev`, `pre_ev`: the transposes of the functorial maps.
* `Published2.InternalHom.actDualIso_inv_ev`: the transpose of `Hom(m, n) ⊗ y ⟶ Hom(x ⊙ m, n)`.
* `Published2.InternalHom.balancing_hom_ev`: the transpose of `Hom(m, n ⊙ y) ⟶ Hom(m ⊙ x, n)`.
-/

namespace Published2.InternalHom

open CategoryTheory MonoidalCategory MonoidalCategory.MonoidalLeftAction Opposite

open scoped MonoidalRightAction

universe v₁ u₁ v₂ u₂ v u

section LeftAction

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] [HasInternalHom C M]

/-- Morphisms into an internal Hom with equal transposes are equal. -/
theorem hom_ext {z : C} {m n : M} {f g : z ⟶ (internalHomFunctor C m).obj n}
    (h : f ⊵ₗ m ≫ internalHomEv C m n = g ⊵ₗ m ≫ internalHomEv C m n) : f = g :=
  ((internalHomAdjunction C m).homEquiv z n).symm.injective
    (((internalHomAdjunction C m).homEquiv_counit z n f).trans
      (h.trans ((internalHomAdjunction C m).homEquiv_counit z n g).symm))

/-- The transpose of the functorial map of a morphism between the second arguments. -/
@[reassoc]
theorem map_ev (m : M) {n n' : M} (f : n ⟶ n') :
    (internalHomFunctor C m).map f ⊵ₗ m ≫ internalHomEv C m n' = internalHomEv C m n ≫ f :=
  (internalHomAdjunction C m).counit_naturality f

/-- The map `Hom(m, n) ⟶ Hom(m', n)` given by a morphism `m' ⟶ m`. -/
noncomputable def pre {m m' : M} (f : m' ⟶ m) (n : M) :
    (internalHomFunctor C m).obj n ⟶ (internalHomFunctor C m').obj n :=
  ((internalHomBifunctor C M).map f.op).app n

theorem pre_comp {m m' m'' : M} (f : m'' ⟶ m') (g : m' ⟶ m) (n : M) :
    pre C (f ≫ g) n = pre C g n ≫ pre C f n :=
  congrArg (fun t => t.app n) ((internalHomBifunctor C M).map_comp g.op f.op)

/-- The transpose of the functorial map of a morphism between the first arguments. -/
@[reassoc]
theorem pre_ev {m m' : M} (f : m' ⟶ m) (n : M) :
    pre C f n ⊵ₗ m' ≫ internalHomEv C m' n =
      (internalHomFunctor C m).obj n ⊴ₗ f ≫ internalHomEv C m n :=
  conjugateEquiv_counit (internalHomAdjunction C m) (internalHomAdjunction C m')
    ((curriedAction C M).flip.map f) n

/-- The transpose of the canonical map `Hom(m, n) ⊗ y ⟶ Hom(x ⊙ₗ m, n)`: the evaluation of the
duality of `x` and `y`, followed by the evaluation of `Hom(m, n)`. -/
theorem actDualIso_inv_ev (x y : C) [ExactPairing x y] (m n : M) :
    ((actDualIso M x y).inv.app (op m)).app n ⊵ₗ (x ⊙ₗ m) ≫ internalHomEv C (x ⊙ₗ m) n =
      (αₗ ((internalHomFunctor C m).obj n ⊗ y) x m).inv ≫
        ((α_ ((internalHomFunctor C m).obj n) y x).hom ≫
          (internalHomFunctor C m).obj n ◁ ε_ x y ≫ (ρ_ _).hom) ⊵ₗ m ≫ internalHomEv C m n := by
  refine (conjugateEquiv_counit ((tensorRightAdjunction x y).comp (internalHomAdjunction C m))
    (internalHomAdjunction C (x ⊙ₗ m)) _ n).trans (congrArg (_ ≫ ·) ?_)
  have h : (tensorRightAdjunction x y).counit.app ((internalHomFunctor C m).obj n) =
      (α_ _ y x).hom ≫ (internalHomFunctor C m).obj n ◁ ε_ x y ≫ (ρ_ _).hom := by
    simp [tensorRightAdjunction, tensorRightHomEquiv]
  rw [Adjunction.comp_counit_app]
  exact congrArg (fun g => g ⊵ₗ m ≫ internalHomEv C m n) h

end LeftAction

section Bimodule

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] {D : Type u} [Category.{v} D]
  [MonoidalCategory D] {M : Type u} [Category.{v} M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] [TensorCat.BimoduleCategory C D M] [HasInternalHom C M]

/-- The transpose of the canonical map `Hom(m, n ⊙ᵣ y) ⟶ Hom(m ⊙ᵣ x, n)`: the evaluation of
`Hom(m, n ⊙ᵣ y)`, followed by the evaluation of the duality of `x` and `y`. -/
theorem balancing_hom_ev (x y : D) [ExactPairing x y] (m n : M) :
    ((balancing C M x y).hom.app (op m)).app n ⊵ₗ (m ⊙ᵣ x) ≫ internalHomEv C (m ⊙ᵣ x) n =
      (TensorCat.BimoduleCategory.middleAssocIso _ m x).inv ≫
        (internalHomEv C m (n ⊙ᵣ y)) ⊵ᵣ x ≫ (αᵣ n y x).inv ≫ n ⊴ᵣ ε_ x y ≫ (ρᵣ n).hom := by
  refine (conjugateEquiv_counit ((internalHomAdjunction C m).comp
    (TensorCat.actionRightAdjunction M x y)) (internalHomAdjunction C (m ⊙ᵣ x)) _ n).trans ?_
  rw [Adjunction.comp_counit_app]
  rfl

end Bimodule

end Published2.InternalHom
