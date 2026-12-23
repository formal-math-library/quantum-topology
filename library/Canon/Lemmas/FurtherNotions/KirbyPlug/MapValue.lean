/-
Functors between enlargements of a ribbon category carry the values of coloured ribbon diagrams.
-/
import Canon.Lemmas.FurtherNotions.KirbyPlug.CentredValue
import Canon.Lemmas.FurtherNotions.KirbyPlug.Enlargement

/-!
# Values in two enlargements

A functor between two enlargements of a ribbon category which fixes the objects and the morphisms of
this category is a braided functor with identities as structure morphisms.  So it carries the values
of coloured ribbon diagrams (`FurtherNotions.KirbyPlug.presentedVal_heq`).

## Main results

* `FurtherNotions.KirbyPlug.Enlargement.Map.isRecolouring`: the functor carries colours.
-/

open CategoryTheory MonoidalCategory LatticeConjectures.Skein

universe w w' v u

noncomputable section

namespace FurtherNotions.KirbyPlug.Enlargement.Map

section

variable {D : Type*} [Category D] [MonoidalCategory D] {P Q S : D} (f : P ⊗ Q ⟶ S)

/-- Identities of a tensor product, from the left factor, do nothing in front of `f`. -/
theorem id_whiskerRight_comp : 𝟙 P ▷ Q ≫ 𝟙 (P ⊗ Q) ≫ f = f := by
  simp

/-- Identities of a tensor product, from the right factor, do nothing in front of `f`. -/
theorem whiskerLeft_id_comp : P ◁ 𝟙 Q ≫ 𝟙 (P ⊗ Q) ≫ f = f := by
  simp

end

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {R : Rings θ} {E : Enlargement.{w} R}
  {E' : Enlargement.{w'} R} (F : Map E E')

instance monoidal : F.functor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f X => (Category.comp_id _).trans
        ((F.functor_map_whiskerRight f X).symm.trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun X f => (Category.comp_id _).trans
        ((F.functor_map_whiskerLeft X f).symm.trans (Category.id_comp _).symm)
      associativity := fun X Y Z => by
        have h : F.functor.map (α_ X Y Z).hom =
            (α_ (F.functor.obj X) (F.functor.obj Y) (F.functor.obj Z)).hom :=
          F.functor_map_incl _
        refine (id_whiskerRight_comp (P := F.functor.obj X ⊗ F.functor.obj Y) _).trans
          (h.trans ?_)
        exact ((congrArg (_ ≫ ·) ((Category.comp_id _).trans
          (whiskerLeft_id _ (F.functor.obj Y ⊗ F.functor.obj Z)))).trans (Category.comp_id _)).symm
      left_unitality := fun X => ((id_whiskerRight_comp (P := 𝟙_ E'.Obj) (Q := F.functor.obj X)
        (F.functor.map (λ_ X).hom)).trans (F.functor_map_incl _)).symm
      right_unitality := fun X => ((whiskerLeft_id_comp (P := F.functor.obj X) (Q := 𝟙_ E'.Obj)
        (F.functor.map (ρ_ X).hom)).trans (F.functor_map_incl _)).symm }

instance braided : F.functor.Braided where
  braided X Y := (Category.id_comp (F.functor.map (β_ X Y).hom)).trans
    ((F.functor_map_incl _).trans (Category.comp_id _).symm)

/-- **Functors between enlargements carry colours**: the value of a coloured ribbon diagram in the
second enlargement is the image of its value in the first one, by `presentedVal_heq`. -/
theorem isRecolouring : IsRecolouring F.functor E.twistIso E'.twistIso where
  obj_unit := rfl
  obj_tensor _ _ := rfl
  obj_dual _ := rfl
  map_ε := HEq.rfl
  map_μ _ _ := HEq.rfl
  map_coevaluation _ := heq_of_eq (F.functor_map_incl _)
  map_evaluation _ := heq_of_eq (F.functor_map_incl _)
  map_twist _ := F.functor_map_incl _

end FurtherNotions.KirbyPlug.Enlargement.Map

end
