/-
The functors between equivariantizations that equivariant functors induce.
-/
import Canon.Lemmas.Links2.Proofs.TensorCat.EquivariantFunctor
import Canon.Published2.EquivariantFunctor.Monoidal

/-!
# The functors between equivariantizations

The proofs about gauging send equivariant objects of a monoidal category with an action of a group
through a functor with compatible comparison isomorphisms.  These are the official functors between
equivariantizations that equivariant functors induce: an equivariant object is the same for the
action on the monoidal category and for the underlying action on the category
(`TensorCat.EquivariantObject.equivalenceEquivariant`).

## Main results

* `mapObj_eq`, `mapObj_id_eq`: the image of an equivariant object.
* `mapNatTrans_app_eq`: the transformation that a morphism of equivariant functors induces.
* `mapFunctorId_hom_app_eq`, `mapFunctorComp_hom_app_eq`: the isomorphisms for the identity functor
  and for a composite are those of the official 2-functor.
* `mapFunctorCoreMonoidal_eq`: the monoidal structure for an equivariant monoidal functor.
-/

universe w v v' v'' u u' u''

open CategoryTheory TensorCat

namespace Published2.Links.EquivariantFunctor

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  {E : Type u''} [Category.{v''} E] [MonoidalCategory E]
  {T : GroupAction G C} {T' : GroupAction G D} {T'' : GroupAction G E}
  (F : Published2.EquivariantFunctor T.toCategoryGroupAction T'.toCategoryGroupAction)

/-- The comparison isomorphisms of an official equivariant functor are compatible with the two
actions in the sense of the proofs. -/
theorem compatibleWithγ : Equivariant.CompatibleWithγ F.functor F.iso :=
  (compatibleWithγ_iff F.iso).2 F.isEquivariant

/-- **The image of an equivariant object** in the proofs is the official one, for every equivariant
functor. -/
theorem mapObj_eq (X : Equivariant T) :
    (EquivariantObject.equivalenceEquivariant T').functor.obj
        (Equivariant.mapObj (compatibleWithγ F) X) =
      F.mapObj ((EquivariantObject.equivalenceEquivariant T).functor.obj X) :=
  rfl

/-- **The transformation between equivariantizations** of a morphism of equivariant functors in the
proofs is the official one. -/
theorem mapNatTrans_app_eq
    {F' : Published2.EquivariantFunctor T.toCategoryGroupAction T'.toCategoryGroupAction}
    (τ : F ⟶ F') (X : Equivariant T) :
    (EquivariantObject.equivalenceEquivariant T').functor.map
        ((Equivariant.mapNatTrans (compatibleWithγ F) (compatibleWithγ F')
          fun g X => (τ.comm g X).symm).app X) =
      (Published2.EquivariantFunctor.equivariantizationMap τ).app
        ((EquivariantObject.equivalenceEquivariant T).functor.obj X) :=
  rfl

/-- The image of an equivariant object under the identity functor in the proofs is its official
image. -/
theorem mapObj_id_eq (X : Equivariant T) :
    (EquivariantObject.equivalenceEquivariant T).functor.obj
        (Equivariant.mapObj Equivariant.compatibleWithγ_id X) =
      (Published2.EquivariantFunctor.id T.toCategoryGroupAction).mapObj
        ((EquivariantObject.equivalenceEquivariant T).functor.obj X) := by
  have h (s : ∀ g : G, T.F g ⋙ 𝟭 C ≅ 𝟭 C ⋙ T.F g) (hs : Equivariant.CompatibleWithγ (𝟭 C) s)
      (e : Equivariant.idComparison T = s) :
      Equivariant.mapObj Equivariant.compatibleWithγ_id X = Equivariant.mapObj hs X := by
    subst e
    rfl
  exact congrArg (EquivariantObject.equivalenceEquivariant T).functor.obj
    (h _ (compatibleWithγ (Published2.EquivariantFunctor.id T.toCategoryGroupAction))
      (idComparison_eq T))

/-- The isomorphism for the identity functor in the proofs is the identity of the underlying
objects. -/
theorem mapFunctorId_hom_app (X : Equivariant T) :
    (Equivariant.mapFunctorId.hom.app X).1 = 𝟙 X.obj :=
  rfl

/-- The isomorphism for a composite of two equivariant functors in the proofs is the identity of the
underlying objects. -/
theorem mapFunctorComp_hom_app
    (F' : Published2.EquivariantFunctor T'.toCategoryGroupAction T''.toCategoryGroupAction)
    (X : Equivariant T) :
    ((Equivariant.mapFunctorComp (compatibleWithγ F) (compatibleWithγ F')).hom.app X).1 =
      𝟙 (F'.functor.obj (F.functor.obj X.obj)) :=
  rfl

/-- **The isomorphism for the identity functor** in the proofs has the same underlying morphisms as
that of the official 2-functor. -/
theorem mapFunctorId_hom_app_eq (X : Equivariant T) :
    (Equivariant.mapFunctorId.hom.app X).1 =
      (((CategoryWithAction.equivariantization G).mapId
        ⟨C, T.toCategoryGroupAction⟩).hom.toNatTrans.app
          ((EquivariantObject.equivalenceEquivariant T).functor.obj X)).hom :=
  rfl

/-- **The isomorphism for a composite** of two equivariant functors in the proofs is that of the
official 2-functor. -/
theorem mapFunctorComp_hom_app_eq {C D E : Type u} [Category.{v} C] [MonoidalCategory C]
    [Category.{v} D] [MonoidalCategory D] [Category.{v} E] [MonoidalCategory E]
    {T : GroupAction G C} {T' : GroupAction G D} {T'' : GroupAction G E}
    (F : Published2.EquivariantFunctor T.toCategoryGroupAction T'.toCategoryGroupAction)
    (F' : Published2.EquivariantFunctor T'.toCategoryGroupAction T''.toCategoryGroupAction)
    (X : Equivariant T) :
    (EquivariantObject.equivalenceEquivariant T'').functor.map
        ((Equivariant.mapFunctorComp (compatibleWithγ F) (compatibleWithγ F')).hom.app X) =
      ((CategoryWithAction.equivariantization G).mapComp (a := ⟨C, T.toCategoryGroupAction⟩)
        (b := ⟨D, T'.toCategoryGroupAction⟩) (c := ⟨E, T''.toCategoryGroupAction⟩)
          F F').hom.toNatTrans.app ((EquivariantObject.equivalenceEquivariant T).functor.obj X) :=
  rfl

/-- **The monoidal structure** of the functor between equivariantizations of an equivariant monoidal
functor is the official one. -/
theorem mapFunctorCoreMonoidal_eq (F : EquivariantMonoidalFunctor T T') :
    letI := F.isMonoidal
    (Equivariant.mapFunctorCoreMonoidal (compatibleWithγ F.toEquivariantFunctor)).toMonoidal =
      F.equivariantizationMonoidal :=
  rfl

end Published2.Links.EquivariantFunctor
