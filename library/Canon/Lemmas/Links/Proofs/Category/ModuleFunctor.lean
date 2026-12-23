import Canon.CategoryTheory.Monoidal.Module.Category
import Canon.Other.Proofs.Category.Fusion.DualCategory

/-!
# Module functors

An object of `CategoryTheory.ModuleFunctor C M N` is a functor between two categories on which the
monoidal category `C` acts, with isomorphisms `F (c ⊙ₗ m) ≅ c ⊙ₗ F m`. An object of
`Canon.ModuleFunctor k C M N` is such a functor that is moreover additive, `k`-linear and right
exact. The morphisms are the same in both cases.

So the second category is the full subcategory of the first on the right exact linear module
functors. The two differ: for the trivial action of `C`, a constant functor with a nonzero value is
a module functor, but it is not additive.

## Main results

* `Published.Links.ModuleFunctor.objEquiv`, `Published.Links.ModuleFunctor.homEquiv`: the objects
  and the morphisms of the two categories correspond.
* `Published.Links.ModuleFunctor.equivalence`: the equivalence of categories that they form.
* `Published.Links.ModuleFunctor.forget_mapIso_isoMk`: the isomorphisms of module functors that come
  from compatible natural isomorphisms are the same.
* `Published.Links.ModuleFunctor.exists_not_isRightExactLinear`: a module functor that is not
  additive.
-/

universe w v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Functor.OplaxLeftLinear

namespace Published.Links.ModuleFunctor

variable (k : Type w) [Semiring k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]

/-- A module functor between linear categories is right exact and linear when its underlying functor
is additive, linear over the scalars, and preserves finite colimits. -/
structure IsRightExactLinear (F : CategoryTheory.ModuleFunctor C M N) : Prop where
  /-- The underlying functor is additive. -/
  additive : F.toFunctor.Additive
  /-- The underlying functor is linear over the scalars. -/
  linear : Functor.Linear k F.toFunctor
  /-- The underlying functor is right exact. -/
  rightExact : PreservesFiniteColimits F.toFunctor

variable (C M N) in
/-- **The two notions of a module functor**: the objects of `Canon.ModuleFunctor` are the module
functors `CategoryTheory.ModuleFunctor` that are right exact and linear. The underlying functor and
its module structure stay the same. -/
def objEquiv : Canon.ModuleFunctor k C M N ≃
    {F : CategoryTheory.ModuleFunctor C M N // IsRightExactLinear k F} where
  toFun F := ⟨⟨F.functor⟩, ⟨F.additive, F.linear, F.rightExact⟩⟩
  invFun F :=
    have := F.2.additive
    have := F.2.linear
    have := F.2.rightExact
    { functor := F.1.toFunctor }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Corresponding module functors have the same underlying functor. -/
theorem objEquiv_toFunctor (F : Canon.ModuleFunctor k C M N) :
    (objEquiv k C M N F).1.toFunctor = F.functor :=
  rfl

/-- Corresponding module functors have the same isomorphisms `F (c ⊙ₗ m) ≅ c ⊙ₗ F m`. -/
theorem objEquiv_leftLinear (F : Canon.ModuleFunctor k C M N) :
    (objEquiv k C M N F).1.leftLinear = F.leftLinear :=
  rfl

variable {k}

/-- **The two notions of a morphism of module functors agree**: the morphisms
`Canon.ModuleFunctor.Hom` between two right exact linear module functors are the morphisms
`CategoryTheory.ModuleFunctor.Hom`, with the same natural transformations. -/
def homEquiv (F G : Canon.ModuleFunctor k C M N) : Canon.ModuleFunctor.Hom F G ≃
    CategoryTheory.ModuleFunctor.Hom (objEquiv k C M N F).1 (objEquiv k C M N G).1 where
  toFun α := ⟨α.natTrans, α.comm⟩
  invFun α := ⟨α.natTrans, α.comm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Corresponding morphisms have the same natural transformation. -/
theorem homEquiv_natTrans {F G : Canon.ModuleFunctor k C M N} (α : Canon.ModuleFunctor.Hom F G) :
    (homEquiv F G α).natTrans = α.natTrans :=
  rfl

variable (k C M N)

/-- The functor from the right exact linear module functors to all module functors. -/
def forget : Canon.ModuleFunctor k C M N ⥤ CategoryTheory.ModuleFunctor C M N where
  obj F := (objEquiv k C M N F).1
  map {F G} := homEquiv F G

/-- The category `Canon.ModuleFunctor` is the full subcategory of `CategoryTheory.ModuleFunctor` on
the right exact linear module functors. -/
def equivalence : Canon.ModuleFunctor k C M N ≌ ObjectProperty.FullSubcategory
    fun F : CategoryTheory.ModuleFunctor C M N => IsRightExactLinear k F where
  functor := ObjectProperty.lift _ (forget k C M N) fun F => (objEquiv k C M N F).2
  inverse :=
    { obj F := (objEquiv k C M N).symm ⟨F.obj, F.property⟩
      map α := (homEquiv _ _).symm α.hom }
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := (Category.comp_id _).trans (CategoryTheory.Functor.map_id _ _)

variable {k C M N}

/-- **The two constructions of an isomorphism of module functors agree**: for a natural isomorphism
that is compatible with the module structures, `Canon.ModuleFunctor.isoMk` and
`CategoryTheory.ModuleFunctor.isoMk` are the same isomorphism. -/
theorem forget_mapIso_isoMk {F G : Canon.ModuleFunctor k C M N} (e : F.functor ≅ G.functor)
    (h : ∀ (c : C) (m : M),
      e.hom.app (c ⊙ₗ m) ≫ δₗ G.functor c m = δₗ F.functor c m ≫ c ⊴ₗ e.hom.app m) :
    (forget k C M N).mapIso (Canon.ModuleFunctor.isoMk e h) =
      CategoryTheory.ModuleFunctor.isoMk (F := (forget k C M N).obj F)
        (G := (forget k C M N).obj G) e h :=
  rfl

section Example

/-- The trivial action of a monoidal category: every object acts as the identity. -/
@[instance_reducible]
def trivialAction (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] (D : Type u₂)
    [Category.{v₂} D] : MonoidalLeftAction C D where
  actionObj _ d := d
  actionHomLeft _ d := 𝟙 d
  actionHomRight _ _ _ f := f
  actionAssocIso _ _ d := Iso.refl d
  actionUnitIso d := Iso.refl d

attribute [local instance] trivialAction in
/-- For the trivial action of a monoidal category on the vector spaces over a field, the constant
functor with value the field is a module functor that is not additive. So not every
`CategoryTheory.ModuleFunctor` is one of `Canon.ModuleFunctor`. -/
theorem exists_not_isRightExactLinear (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    (K : Type w) [Field K] :
    ∃ F : CategoryTheory.ModuleFunctor C (ModuleCat.{w} K) (ModuleCat.{w} K),
      ¬IsRightExactLinear K F := by
  let F : ModuleCat.{w} K ⥤ ModuleCat.{w} K := (Functor.const _).obj (ModuleCat.of K K)
  let _ : F.LeftLinear C :=
    { μₗ _ _ := 𝟙 _
      δₗ _ _ := 𝟙 _
      μₗ_comp_δₗ _ _ := Category.comp_id _
      δₗ_comp_μₗ _ _ := Category.comp_id _ }
  refine ⟨⟨F⟩, fun h => ?_⟩
  have := h.additive
  have h0 : F.map (0 : ModuleCat.of K K ⟶ ModuleCat.of K K) = 0 := F.map_zero _ _
  have h1 : (1 : K) = 0 := congrArg (fun f : ModuleCat.of K K ⟶ ModuleCat.of K K => f.hom 1) h0
  exact one_ne_zero h1

end Example

end Published.Links.ModuleFunctor
