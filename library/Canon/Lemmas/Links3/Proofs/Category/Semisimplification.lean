import Canon.Bridge.Proofs.TensorCat.Pivotal
import Canon.Lemmas.TensorCat.NegligibleQuotient
import Canon.Lemmas.TensorCat.QuotientLift
import Canon.Other.Proofs.Category.NegligibleQuotient
import Canon.TensorCat.Semisimplification

/-!
# The quotient of a spherical category by its negligible morphisms

The proofs divide a spherical category `C` by its negligible morphisms directly, in
`Canon.NegligibleQuotient C`.  The official semisimplification is the quotient of a linear spherical
category by the tensor ideal of negligible morphisms.  The two quotients are isomorphic, as linear
monoidal categories, under `C`.

## Main results

* `Published3.Links.isNegligible_iff_mem_negligible`: the negligible morphisms are the same.
* `Published3.Links.exists_semisimplification_equivalence`: so are the quotients.
-/

open CategoryTheory MonoidalCategory

namespace Published3.Links

universe v u

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [CategoryTheory.IsSpherical C]

attribute [local instance] PivotalCategoryB.toOther CategoryTheory.IsSpherical.toOther

variable (k) in
/-- The negligible morphisms of a spherical category are the members of its negligible ideal. -/
theorem isNegligible_iff_mem_negligible {X Y : C} (f : X ⟶ Y) :
    Canon.IsNegligible f ↔ f ∈ (TensorIdeal.negligible k C).hom X Y := by
  rw [TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero]
  refine forall_congr' fun g => iff_of_eq (congrArg (· = 0) ?_)
  rw [PivotalCategoryB.leftTrace_comp_comm, IsSpherical.leftTrace_eq_rightTrace]
  rfl

/-- The projection onto the quotient of the proofs is monoidal, with identities as structure
isomorphisms. -/
@[instance_reducible]
def negligibleQuotientFunctorMonoidal : (Canon.NegligibleQuotient.functor C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun X Y Z => by
        simp only [Iso.refl_hom]
        erw [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp,
          Category.comp_id, Category.comp_id]
        rfl
      left_unitality := fun X => by
        simp only [Iso.refl_hom]
        erw [id_whiskerRight, Category.id_comp, Category.id_comp]
        rfl
      right_unitality := fun X => by
        simp only [Iso.refl_hom]
        erw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp]
        rfl }

variable (k C) in
/-- **Semisimplifications.**  The official semisimplification of a linear spherical category is
isomorphic, as a linear monoidal category, to the quotient of the proofs.  The isomorphism is the
identity on objects and commutes with the projections from `C`. -/
theorem exists_semisimplification_equivalence :
    ∃ (F : TensorCat.Semisimplification k C ⥤ Canon.NegligibleQuotient C) (_ : F.Monoidal),
      F.Additive ∧ F.Linear k ∧ F.IsEquivalence ∧ Function.Bijective F.obj ∧
        (TensorIdeal.negligible k C).quotientFunctor ⋙ F = Canon.NegligibleQuotient.functor C := by
  let I := TensorIdeal.negligible k C
  let G := Canon.NegligibleQuotient.functor C
  let _ : G.Monoidal := negligibleQuotientFunctorMonoidal
  have : G.Linear k := ⟨fun _ _ => rfl⟩
  have h {X Y : C} (f : X ⟶ Y) : f ∈ I.hom X Y ↔ G.map f = 0 := by
    rw [← isNegligible_iff_mem_negligible, ← G.map_zero, Canon.NegligibleQuotient.map_eq_map_iff,
      sub_zero]
  refine ⟨I.lift G fun f => (h f).1, I.liftMonoidal G fun f => (h f).1, inferInstance,
    inferInstance, I.lift_isEquivalence G _ (fun f => (h f).2) (fun g => G.map_surjective g)
      fun Y => ⟨Y.as, ⟨Iso.refl _⟩⟩, ⟨fun X Y h => ?_, fun Y => ⟨I.quotientFunctor.obj Y.as, rfl⟩⟩,
    I.quotientFunctor_comp_lift G _⟩
  exact congrArg (fun Z : Canon.NegligibleQuotient C => I.quotientFunctor.obj Z.as) h

end Published3.Links
