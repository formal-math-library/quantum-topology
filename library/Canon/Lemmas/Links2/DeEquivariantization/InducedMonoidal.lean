/-
The induced modules over the algebra of functions on a group form a tensor functor.
-/
import Canon.Lemmas.Links2.DeEquivariantization.CoreMonoidal
import Canon.Published2.DeEquivariantization.InducedTensor

/-!
# The functor to the induced modules is a tensor functor

* `Published2.DeEquivariantization.inducedMonoidal he hβ`: the tensor structure of the functor from
  a linear monoidal category with an action of a finite group to the de-equivariantization of its
  equivariantization.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open Functor.LaxMonoidal (ε μ)

universe w v v₁ u u₁

noncomputable section

namespace Published2.DeEquivariantization

attribute [local instance] CentralFunctor.tensorCategory CentralFunctor.tensorProjection

variable {k : Type w} [Field k] {G : Type w} [Group G] [Finite G]

section Unit

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [IsIdempotentComplete D]
  (T : CentralFunctor (Rep.FinDim k G) D)

/-- The morphism from the algebra of functions, as a module over itself, to the unit object of the
de-equivariantization. -/
def unitHom : Mod.regular T.regularAlgebra.X ⟶ 𝟙_ (Mod D T.regularAlgebra.X) :=
  ofElement _ (ε (Mod.forget (D := D) T.regularAlgebra.X))

/-- This morphism is an isomorphism. -/
theorem isIso_unitHom : IsIso (unitHom T) := by
  obtain ⟨u, hu⟩ := T.tensorCategory_spec.1.1
  have h : u.hom = unitHom T := (eq_ofElement u.hom).trans (congrArg (ofElement _) hu.symm)
  rw [← h]
  exact u.isIso_hom

/-- The projections to the tensor products over the algebra of functions are epimorphisms. -/
theorem epi_projection (M N : Mod D T.regularAlgebra.X) :
    Epi (μ (Mod.forget (D := D) T.regularAlgebra.X) M N) := by
  obtain ⟨w, ⟨hc⟩⟩ := T.tensorCategory_spec.1.2.2 M N
  exact ⟨fun _ _ h => Cofork.IsColimit.hom_ext hc h⟩

end Unit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  [HasFiniteBiproducts C] {a : GroupAction G C} [∀ g, (a.F g).Linear k]
  [IsIdempotentComplete (Equivariant a)] {T : CentralFunctor (Rep.FinDim k G) (Equivariant a)}
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
    (𝟙_ C ⟶ ((T.toFunctor ⋙ Center.forget (Equivariant a)).obj V).obj)}
  (he : Equivariant.IsRepEmbeddingVia (T.toFunctor ⋙ Center.forget (Equivariant a)) e)

omit [IsIdempotentComplete (Equivariant a)] in
/-- The functor to the induced modules, with values in the de-equivariantization. -/
abbrev inducedFunctorTo : C ⥤ Mod (Equivariant a) T.regularAlgebra.X :=
  inducedFunctor he

/-- The isomorphism from the unit object of the de-equivariantization to the module induced from the
unit object. -/
def inducedUnitIso : 𝟙_ (Mod (Equivariant a) T.regularAlgebra.X) ≅ inducedObject he (𝟙_ C) :=
  haveI := isIso_unitHom T
  (asIso (unitHom T)).symm ≪≫ regularIso he

/-- The isomorphism respects the units. -/
theorem unit_inducedUnitIso :
    ε (Mod.forget (D := Equivariant a) T.regularAlgebra.X) ≫ (inducedUnitIso he).hom.hom =
      ε (Induction.toEquivariant a) := by
  have h₁ : MonObj.one (X := T.regularAlgebra.X) ≫ (unitHom T).hom =
      ε (Mod.forget (D := Equivariant a) T.regularAlgebra.X) := one_comp_ofElement _ _
  have h₂ : (unitHom T).hom ≫ (inducedUnitIso he).hom.hom = (regularIso he).hom.hom :=
    have := isIso_unitHom T
    congrArg Mod.Hom.hom (IsIso.hom_inv_id_assoc (unitHom T) (regularIso he).hom)
  rw [← h₁]
  exact (Category.assoc _ _ _).trans ((congrArg (MonObj.one (X := T.regularAlgebra.X) ≫ ·) h₂).trans
    (one_comp_ofElement _ _))

variable [MonoidalPreadditive C]
  (hβ : ∀ (Y : Equivariant a) f, e (Rep.FinDim.regularAlgebraMon k G).X f ▷ Y.obj ≫
    (T.regularBraiding Y).hom.1 = (λ_ Y.obj).hom ≫ (ρ_ Y.obj).inv ≫ Y.obj ◁ e _ f)

/-- The projection to the tensor product over the algebra of functions, followed by the isomorphism,
is the morphism from the tensor product of two induced objects to the induced object of the tensor
product. -/
theorem projection_inducedTensorIso (X Y : C) :
    μ (Mod.forget (D := Equivariant a) T.regularAlgebra.X) (inducedObject he X)
        (inducedObject he Y) ≫ (inducedTensorIso he hβ X Y).hom.hom =
      μ (Induction.toEquivariant a) X Y := by
  have h₁ := tensorHom_diagonalClass he hβ T.tensorCategory_spec.1 X Y
  have h₂ : diagonalClass he X Y ≫ (inducedTensorIso he hβ X Y).hom.hom = 𝟙 _ :=
    congrArg Mod.Hom.hom (inducedTensorIso he hβ X Y).inv_hom_id
  rw [← h₁]
  exact (Category.assoc _ _ _).trans
    ((congrArg (tensorHom a X Y ≫ ·) h₂).trans (Category.comp_id _))

include hβ in
/-- The projection to the tensor product of induced modules over the algebra of functions has a
section. -/
theorem isSplitEpi_projection (X Y : C) :
    IsSplitEpi (μ (Mod.forget (D := Equivariant a) T.regularAlgebra.X) (inducedObject he X)
      (inducedObject he Y)) :=
  ⟨⟨(inducedTensorIso he hβ X Y).hom.hom ≫ diagonalHom a X Y, (Category.assoc _ _ _).trans
    (congrArg Mod.Hom.hom (inducedTensorIso he hβ X Y).hom_inv_id)⟩⟩

/-- The tensor structure of the functor that sends the objects of a linear monoidal category with an
action of a finite group to their induced modules. -/
@[instance_reducible]
def inducedMonoidal : (inducedFunctorTo he).Monoidal :=
  letI L : (inducedFunctorTo he ⋙ Mod.forget (D := Equivariant a) T.regularAlgebra.X).LaxMonoidal :=
    Induction.laxMonoidal a
  (coreMonoidalOfComp (L := L) (inducedUnitIso he) (inducedTensorIso he hβ)
    (unit_inducedUnitIso he) (projection_inducedTensorIso he hβ) (epi_projection T) fun X Y Z =>
      haveI := isSplitEpi_projection he hβ X Y
      inferInstanceAs (Epi ((tensorRight (inducedObject he Z).X).map
        (μ (Mod.forget (D := Equivariant a) T.regularAlgebra.X) (inducedObject he X)
          (inducedObject he Y))))).toMonoidal

end Published2.DeEquivariantization

end
