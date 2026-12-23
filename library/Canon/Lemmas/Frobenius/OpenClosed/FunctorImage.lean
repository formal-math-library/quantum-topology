/-
Images of knowledgeable Frobenius objects under symmetric monoidal functors.
-/
import Canon.CategoryTheory.Monoidal.Frobenius.Knowledgeable

/-!
# The image of a knowledgeable Frobenius object

A strong monoidal functor carries Frobenius objects to Frobenius objects; a braided one keeps
commutativity, symmetry and the knowledgeable equations, and the components of a monoidal natural
transformation are homomorphisms.

## Main statements

* `CategoryTheory.FrobeniusObj.map`, `CategoryTheory.IsSymmetricFrobeniusObj.map`.
* `CategoryTheory.IsKnowledgeable.map`.
* `CategoryTheory.IsFrobeniusHom.app`.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj
open scoped CategoryTheory.Obj

attribute [local instance] Functor.obj.instComonObj

namespace CategoryTheory

universe v v' u u'

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] (X : C) [FrobeniusObj X]

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- The image of a Frobenius object under a strong monoidal functor. -/
abbrev FrobeniusObj.map : FrobeniusObj (F.obj X) where
  mul_comul := by
    have h := congrArg (fun t => Functor.LaxMonoidal.μ F X X ≫ F.map t ≫ δ F X X) (FrobeniusObj.mul_comul X)
    simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Category.comp_id] at h
    simp only [Functor.obj.μ_def, Functor.obj.Δ_def, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    exact h
  mul_comul' := by
    have h := congrArg (fun t => Functor.LaxMonoidal.μ F X X ≫ F.map t ≫ δ F X X) (FrobeniusObj.mul_comul' X)
    simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator_inv, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Category.comp_id] at h
    simp only [Functor.obj.μ_def, Functor.obj.Δ_def, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    exact h

attribute [local instance] FrobeniusObj.map

/-- A component of a monoidal natural transformation at a Frobenius object is a homomorphism of
the images. -/
theorem IsFrobeniusHom.app {G : C ⥤ D} [G.Monoidal] (t : F ⟶ G) [NatTrans.IsMonoidal t] :
    IsFrobeniusHom (t.app X) where
  one_hom := by
    simp only [Functor.obj.η_def, Category.assoc]
    simp
  mul_hom := by
    simp only [Functor.obj.μ_def, Category.assoc]
    simp
  hom_counit := by
    simp only [Functor.obj.ε_def, ← t.naturality_assoc]
    congr 1
    rw [← cancel_epi (Functor.LaxMonoidal.ε F), NatTrans.IsMonoidal.unit_assoc]
    simp
  hom_comul := by
    simp only [Functor.obj.Δ_def, ← t.naturality_assoc, Category.assoc]
    congr 1
    rw [← cancel_epi (Functor.LaxMonoidal.μ F X X), NatTrans.IsMonoidal.tensor_assoc]
    simp

end Monoidal

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {D : Type u'}
  [Category.{v'} D] [MonoidalCategory D] [SymmetricCategory D] (F : C ⥤ D) [F.Braided]

/-- A braided functor keeps commutativity. -/
theorem isCommMonObj_map (X : C) [MonObj X] [IsCommMonObj X] : IsCommMonObj (F.obj X) where
  mul_comm := by
    simp only [Functor.obj.μ_def]
    rw [← Functor.LaxBraided.braided_assoc, ← Functor.map_comp, IsCommMonObj.mul_comm]

variable (A C' : C) [FrobeniusObj A] [FrobeniusObj C']

attribute [local instance] FrobeniusObj.map

/-- A braided functor keeps symmetry. -/
theorem IsSymmetricFrobeniusObj.map [IsSymmetricFrobeniusObj A] :
    IsSymmetricFrobeniusObj (F.obj A) where
  braiding_mul_counit := by
    simp only [Functor.obj.μ_def, Functor.obj.ε_def, Category.assoc]
    rw [← Functor.LaxBraided.braided_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc, Category.assoc, IsSymmetricFrobeniusObj.braiding_mul_counit]

/-- A braided functor keeps the knowledgeable equations. -/
theorem IsKnowledgeable.map (ι : C' ⟶ A) (ιStar : A ⟶ C') [IsKnowledgeable A C' ι ιStar] :
    IsKnowledgeable (F.obj A) (F.obj C') (F.map ι) (F.map ιStar) where
  toIsMonHom := inferInstance
  knowledge := by
    simp only [Functor.obj.μ_def, Functor.LaxMonoidal.μ_natural_left_assoc]
    rw [← Functor.LaxBraided.braided_assoc, Functor.LaxMonoidal.μ_natural_left_assoc]
    simp only [← Functor.map_comp]
    rw [IsKnowledgeable.knowledge (ιStar := ιStar)]
  duality := by
    simp only [Functor.obj.μ_def, Functor.obj.ε_def, Category.assoc,
      Functor.LaxMonoidal.μ_natural_left_assoc, Functor.LaxMonoidal.μ_natural_right_assoc]
    simp only [← Functor.map_comp_assoc]
    rw [IsKnowledgeable.duality (ι := ι)]
  cardy := by
    simp only [Functor.obj.μ_def, Functor.obj.Δ_def, Category.assoc]
    rw [← Functor.LaxBraided.braided_assoc, Functor.Monoidal.δ_μ_assoc, ← Functor.map_comp,
      ← Functor.map_comp, ← Functor.map_comp, IsKnowledgeable.cardy (ι := ι) (ιStar := ιStar)]

end Braided

end CategoryTheory
