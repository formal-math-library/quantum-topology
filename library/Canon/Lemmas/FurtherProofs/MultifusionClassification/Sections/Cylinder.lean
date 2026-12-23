import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Simplices

/-!
# Simplices of a cylinder on a nerve

The simplices of the product of the nerve of a category `Q` with a simplex have a first vertex in
`Q` and one in the simplex.

## Main definitions

* `elementsFunctor`: a functor from a category of elements, by its values.
* `cylinders Z`: the products of a presheaf with the standard simplices.
* `nerveVertex τ`, `firstVertex τ n`: the first vertex in the category, for the simplices of the
  nerve and of a cylinder on it.
* `baseVertex Z n`: the first vertex in the simplex.
-/

universe u v v' w w' t

open CategoryTheory Simplicial Opposite HigherFusion

namespace FurtherProofs.MultifusionClassification

/-- A functor from the category of elements, from its values at the elements and at the morphisms
that move them. -/
def elementsFunctor {C : Type w} [Category.{v} C] (X : C ⥤ Type t) {D : Type w'} [Category.{v'} D]
    (O : ∀ {c}, X.obj c → D) (μ : ∀ {c c'} (f : c ⟶ c') (x : X.obj c), O x ⟶ O (X.map f x))
    (map_id : ∀ {c} (x : X.obj c), μ (𝟙 c) x = eqToHom (congrArg O (X.map_id_apply c x)).symm)
    (map_comp : ∀ {c c' c''} (f : c ⟶ c') (g : c' ⟶ c'') (x : X.obj c), μ (f ≫ g) x =
      μ f x ≫ μ g (X.map f x) ≫ eqToHom (congrArg O (X.map_comp_apply f g x)).symm) :
    X.Elements ⥤ D where
  obj x := O x.2
  map f := μ f.1 _ ≫ eqToHom (congrArg O f.2)
  map_id x := (congrArg (· ≫ eqToHom (congrArg O (𝟙 x : x ⟶ x).2)) (map_id x.2)).trans
    ((eqToHom_trans _ _).trans (eqToHom_refl _ _))
  map_comp := by
    have key {c c' c''} (f : c ⟶ c') (g : c' ⟶ c'') (x : X.obj c) (y : X.obj c') (z : X.obj c'')
        (hf : X.map f x = y) (hg : X.map g y = z) (h : X.map (f ≫ g) x = z) :
        μ (f ≫ g) x ≫ eqToHom (congrArg O h) =
          (μ f x ≫ eqToHom (congrArg O hf)) ≫ μ g y ≫ eqToHom (congrArg O hg) := by
      subst hf hg
      rw [map_comp, eqToHom_refl, Category.comp_id, Category.assoc, Category.assoc, eqToHom_trans]
    exact fun {x y z} f g => key f.1 g.1 x.2 y.2 z.2 f.2 g.2 (f ≫ g).2

/-- The products of a presheaf with the standard simplices, on which `Bℤ/2` acts trivially. -/
def cylinders (Z : (ActionSimplex BZTwo.{u}.X)ᵒᵖ ⥤ Type u) :
    SimplexCategory ⥤ (ActionSimplex BZTwo.{u}.X)ᵒᵖ ⥤ Type u where
  obj n :=
    { obj := fun m => Z.obj m × (m.unop.of ⟶ n)
      map := fun f => ↾fun x => (Z.map f x.1, f.unop.2 ≫ x.2)
      map_id := fun m => by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        exact Prod.ext (Z.map_id_apply m x.1) (Category.id_comp x.2)
      map_comp := fun f g => by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        exact Prod.ext (Z.map_comp_apply f g x.1) (Category.assoc g.unop.2 f.unop.2 x.2) }
  map b := { app := fun m => ↾fun x => (x.1, x.2 ≫ b) }

/-- The projection of a cylinder. -/
def cylinderFst (Z : (ActionSimplex BZTwo.{u}.X)ᵒᵖ ⥤ Type u) (n : SimplexCategory) :
    (cylinders Z).obj n ⟶ Z where
  app m := ↾Prod.fst

/-- The first vertex in the simplex. -/
def baseVertex (Z : (ActionSimplex BZTwo.{u}.X)ᵒᵖ ⥤ Type u) (n : SimplexCategory) :
    Simplices ((cylinders Z).obj n) ⥤ Fin (n.len + 1) where
  obj x := x.2.2.toOrderHom 0
  map {x y} f := homOfLE (((x.2.2.toOrderHom.monotone (Fin.zero_le _))).trans
    (congrArg (fun z : ((cylinders Z).obj n).obj _ => z.2.toOrderHom 0) f.2).le)

variable {Q : Type w} [Category.{v} Q] (τ : IdInvolution Q)

/-- Signs of composable morphisms collect to one sign. -/
theorem comp_pow_comp_pow {x y z : Q} (f : x ⟶ y) (g : y ⟶ z) (r s t : Parity.{max w v}) :
    (f ≫ τ.pow r y) ≫ (g ≫ τ.pow (s * r) z) ≫ τ.pow t z = (f ≫ g) ≫ τ.pow (t * s) z := by
  rw [Category.assoc, Category.assoc, ← τ.pow_naturality_assoc r g, ← τ.pow_mul, ← τ.pow_mul,
    mul_assoc, mul_assoc, Parity.mul_self, mul_one, Category.assoc]

/-- The first vertex of the simplices of the nerve of a category. -/
noncomputable def nerveVertex :
    Simplices ((ActionSimplex.toPresheaf BZTwo.X).obj τ.superspace) ⥤ Q :=
  elementsFunctor _ (fun {m} x => (x : ComposableArrows Q m.unop.of.len).obj 0)
    (fun {m m'} f x => (x : ComposableArrows Q m.unop.of.len).map
      (homOfLE (Fin.zero_le (f.unop.2.toOrderHom 0))) ≫ τ.pow (f.unop.1 0) _)
    (fun {m} x => (congrArg₂ (· ≫ ·) ((x : ComposableArrows Q m.unop.of.len).map_id 0)
      (τ.pow_one _)).trans ((Category.comp_id _).trans (eqToHom_refl _ _).symm))
    (fun {m m' m''} f g x => by
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (Category.comp_id _).symm)
      exact (congrArg (· ≫ _) ((x : ComposableArrows Q m.unop.of.len).map_comp _ _)).trans
        (comp_pow_comp_pow τ _ _ _ _ _).symm)

/-- The first vertex in the category of the simplices of a cylinder on its nerve. -/
noncomputable def firstVertex (n : SimplexCategory) :
    Simplices ((cylinders ((ActionSimplex.toPresheaf BZTwo.X).obj τ.superspace)).obj n) ⥤ Q :=
  (simplices.map (cylinderFst _ n)).1 ⋙ nerveVertex τ

/-- The first vertex is equivariant. -/
theorem nerveVertex_map_involution
    (x : Simplices ((ActionSimplex.toPresheaf BZTwo.X).obj τ.superspace)) :
    (nerveVertex τ).map ((simplicesInvolution _).app x) = τ.app ((nerveVertex τ).obj x) :=
  (Category.comp_id _).trans ((congrArg₂ (· ≫ ·)
    ((x.2 : ComposableArrows Q x.1.unop.of.len).map_id 0) (τ.pow_odd _)).trans
      (Category.id_comp _))

/-- The first vertex in the category is equivariant. -/
theorem firstVertex_map_involution (n : SimplexCategory)
    (x : Simplices ((cylinders ((ActionSimplex.toPresheaf BZTwo.X).obj τ.superspace)).obj n)) :
    (firstVertex τ n).map ((simplicesInvolution _).app x) = τ.app ((firstVertex τ n).obj x) :=
  nerveVertex_map_involution τ _

end FurtherProofs.MultifusionClassification
