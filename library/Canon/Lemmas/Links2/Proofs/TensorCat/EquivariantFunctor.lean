/-
Equivariant functors between monoidal categories with an action of a group.
-/
import Canon.Lemmas.TensorCat.CategoryGroupAction
import Canon.Lemmas.TensorCat.Gauging.EquivariantMap
import Canon.Published2.EquivariantFunctor.Basic

/-!
# Equivariant functors

The proofs about gauging describe an equivariant functor between monoidal categories with an action
of a group by its comparison isomorphisms. These are the official equivariant functors between the
underlying categories with an action of the group.

## Main results

* `compatibleWithγ_iff`: the condition on the comparison isomorphisms.
* `idComparison_eq`, `compComparison_eq`: the comparison isomorphisms of the identity functor and of
  a composite.
-/

universe w v v' v'' u u' u''

open CategoryTheory TensorCat

namespace Published2.Links.EquivariantFunctor

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  {E : Type u''} [Category.{v''} E] [MonoidalCategory E]
  {T : GroupAction G C} {T' : GroupAction G D} {T'' : GroupAction G E}

/-- The comparison isomorphisms of a functor are compatible with two actions in the sense of the
proofs exactly when they make it an equivariant functor. -/
theorem compatibleWithγ_iff {F : C ⥤ D} (e : ∀ g, T.F g ⋙ F ≅ F ⋙ T'.F g) :
    Equivariant.CompatibleWithγ F e ↔
      IsEquivariant T.toCategoryGroupAction T'.toCategoryGroupAction F e :=
  forall₃_congr fun _ _ _ => eq_comm

/-- The comparison isomorphisms of the identity functor in the proofs are those of the official
identity functor. -/
theorem idComparison_eq (T : GroupAction G C) :
    Equivariant.idComparison T =
      (Published2.EquivariantFunctor.id T.toCategoryGroupAction).iso :=
  funext fun _ => Iso.ext <| NatTrans.ext <| funext fun _ => Category.id_comp _

/-- The comparison isomorphisms of a composite in the proofs are those of the official composite of
equivariant functors. -/
theorem compComparison_eq
    (F : Published2.EquivariantFunctor T.toCategoryGroupAction T'.toCategoryGroupAction)
    (F' : Published2.EquivariantFunctor T'.toCategoryGroupAction T''.toCategoryGroupAction) :
    Equivariant.compComparison F.iso F'.iso = (F.comp F').iso :=
  rfl

end Published2.Links.EquivariantFunctor
