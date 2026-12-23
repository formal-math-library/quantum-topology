/-
Duals, twists and braided functors of the quotient of a ribbon category by a relation.
-/
import Canon.CategoryTheory.Monoidal.Quotient
import Canon.TensorCat.Ribbon

/-!
# The quotient of a ribbon category by a relation between morphisms

A relation on the morphisms of a braided monoidal category that is stable under whiskering has a
braided monoidal quotient (`CategoryTheory.Quotient.monoidalCategory`,
`CategoryTheory.Quotient.braidedCategory`). If the category has duals and a ribbon structure, then
so does the quotient, the projection to the quotient is a ribbon functor, and a braided functor that
sends related morphisms to one morphism is braided on the quotient.

## Main results

* `FurtherNotions.QuotientRibbon.rightRigid`: the duals of the quotient.
* `FurtherNotions.QuotientRibbon.isRibbonFunctor_functor`: the ribbon structure of the quotient.
* `FurtherNotions.QuotientRibbon.liftBraided`: braided functors on the quotient.
-/

universe v₂ u₂ v u

open CategoryTheory MonoidalCategory

namespace FurtherNotions.QuotientRibbon

/-- The automorphism of the identity functor of a quotient category given by an automorphism of the
identity functor of the category. -/
def twist {C : Type u} [Category.{v} C] (r : HomRel C) (θ : 𝟭 C ≅ 𝟭 C) :
    𝟭 (Quotient r) ≅ 𝟭 (Quotient r) :=
  NatIso.ofComponents (fun X => (Quotient.functor r).mapIso (θ.app X.as)) fun {X Y} f => by
    obtain ⟨f, rfl⟩ := Quot.exists_rep f
    exact congrArg (Quotient.functor r).map (θ.hom.naturality f)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (r : HomRel C)
  [HomRel.IsStableUnderWhisker r]

attribute [local instance] Quotient.monoidalCategory Quotient.functorMonoidal
  Quotient.braidedCategory Quotient.functorBraided

/-- The class of a tensor product of morphisms is the tensor product of their classes. -/
theorem functor_map_tensorHom {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (Quotient.functor r).map (f ⊗ₘ g) = (Quotient.functor r).map f ⊗ₘ (Quotient.functor r).map g :=
  congrArg (Quotient.functor r).map (tensorHom_def f g)

/-! ### Duals and ribbon structures -/

section Duals

variable [RightRigidCategory C]

/-- The right duals of the quotient: the dual of an object, its coevaluation and its evaluation are
the classes of those of the category. -/
@[implicit_reducible]
def rightRigid : RightRigidCategory (Quotient r) where
  rightDual X :=
    { rightDual := (Quotient.functor r).obj (X.asᘁ : C)
      exact :=
        { coevaluation' := (Quotient.functor r).map (η_ X.as (X.asᘁ : C))
          evaluation' := (Quotient.functor r).map (ε_ X.as (X.asᘁ : C))
          coevaluation_evaluation' := congrArg (Quotient.functor r).map
            (ExactPairing.coevaluation_evaluation' (X := X.as) (Y := (X.asᘁ : C)))
          evaluation_coevaluation' := congrArg (Quotient.functor r).map
            (ExactPairing.evaluation_coevaluation' (X := X.as) (Y := (X.asᘁ : C))) } }

attribute [local instance] rightRigid

/-- The class of the dual of a morphism is the dual of its class. -/
theorem functor_map_rightAdjointMate {X Y : C} (f : X ⟶ Y) :
    (Quotient.functor r).map (rightAdjointMate f) =
      rightAdjointMate ((Quotient.functor r).map f) := by
  simp only [rightAdjointMate, Functor.map_comp]
  rfl

/-- **The ribbon structure of the quotient**: the projection to the quotient is a ribbon functor. -/
theorem isRibbonFunctor_functor [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} (h : TensorCat.IsRibbon θ) :
    TensorCat.IsRibbonFunctor (Quotient.functor r) θ (twist r θ) := by
  refine ⟨h, ⟨fun X Y => ?_, fun X => ?_⟩, fun X => rfl⟩
  · have h1 := congrArg (Quotient.functor r).map (h.1 X.as Y.as)
    rw [Functor.map_comp, Functor.map_comp, functor_map_tensorHom] at h1
    exact h1
  · exact (functor_map_rightAdjointMate r _).symm.trans
      (congrArg (Quotient.functor r).map (h.2 X.as))

end Duals

/-! ### Functors on the quotient -/

section Lift

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : C ⥤ D)
  (hF : ∀ (X Y : C) (f g : X ⟶ Y), r f g → F.map f = F.map g)

/-- A monoidal functor that sends related morphisms to one morphism is monoidal on the quotient. -/
@[implicit_reducible]
def liftMonoidal [F.Monoidal] : (CategoryTheory.Quotient.lift r F hF).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Functor.Monoidal.εIso F
      μIso := fun X Y => Functor.Monoidal.μIso F X.as Y.as
      μIso_hom_natural_left := by
        rintro X Y ⟨f⟩ X'
        exact Functor.LaxMonoidal.μ_natural_left (F := F) f X'.as
      μIso_hom_natural_right := by
        rintro X Y X' ⟨f⟩
        exact Functor.LaxMonoidal.μ_natural_right (F := F) X'.as f
      associativity := fun X Y Z => Functor.LaxMonoidal.associativity (F := F) X.as Y.as Z.as
      left_unitality := fun X => Functor.LaxMonoidal.left_unitality (F := F) X.as
      right_unitality := fun X => Functor.LaxMonoidal.right_unitality (F := F) X.as }

/-- A braided functor that sends related morphisms to one morphism is braided on the quotient. -/
@[implicit_reducible]
def liftBraided [BraidedCategory C] [BraidedCategory D] [F.Braided] :
    (CategoryTheory.Quotient.lift r F hF).Braided where
  toMonoidal := liftMonoidal r F hF
  braided X Y := Functor.LaxBraided.braided (F := F) X.as Y.as

end Lift

end FurtherNotions.QuotientRibbon
