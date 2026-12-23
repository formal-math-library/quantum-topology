/-
Sign change on the comparison maps of a monoidal dg functor.
-/
import Canon.CategoryTheory.Linear.QuasiIsomorphism

/-!
# Negated comparison maps

Given a monoidal dg functor, replacing every comparison map by its negative yields a monoidal dg
functor again, since in each axiom the numbers of comparison maps on the two sides agree modulo two.
If the original functor is h-split, so is the new one.
-/

universe w v₁ v₂ u₁ u₂

noncomputable section

namespace FurtherTheory.Costello

open CategoryTheory
open ChainDGCategory
open DGSymmetricMonoidalCategory

variable {k : Type w} [CommRing k]
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
variable [ChainDGCategory k C] [DGSymmetricMonoidalCategory k C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
variable [ChainDGCategory k D] [DGSymmetricMonoidalCategory k D]

/-- The same underlying dg functor as `F`, equipped with the negatives of its comparison maps. -/
def negComparison
    (F : DGSymmetricMonoidalFunctor k C D) :
    DGSymmetricMonoidalFunctor k C D where
  __ := F
  μ U V := -F.μ U V
  μ_mem U V := by
    have closed := F.μ_mem U V
    refine ⟨neg_mem closed.1, ?_⟩
    rw [map_neg, closed.2, neg_zero]
  μ_natural a b := by
    rw [Preadditive.neg_comp, Preadditive.comp_neg]
    exact neg_inj.mpr (F.μ_natural a b)
  associativity U V W := by
    simp only [map_neg, LinearMap.neg_apply, Preadditive.neg_comp, Preadditive.comp_neg, neg_neg]
    exact F.associativity U V W
  symmetry U V := by
    rw [Preadditive.neg_comp, Preadditive.comp_neg]
    exact neg_inj.mpr (F.symmetry U V)

/-- An h-split functor remains h-split once its comparison maps are negated. -/
theorem isHSplit_negComparison
    {F : DGSymmetricMonoidalFunctor k C D}
    (split : F.IsHSplit) :
    (negComparison F).IsHSplit := by
  intro U V
  let src : ZeroCycleCategory D := ⟨tensorObj (F.obj U) (F.obj V)⟩
  let tgt : ZeroCycleCategory D := ⟨F.obj (tensorObj U V)⟩
  -- Minus the identity of the source is a closed map of degree zero, and its own inverse.
  have one_mem := (closedDegZero D).id_mem (tensorObj (F.obj U) (F.obj V))
  have minus_mem : closedDegZero D (-𝟙 (tensorObj (F.obj U) (F.obj V))) :=
    ⟨neg_mem one_mem.1, by rw [map_neg, one_mem.2, neg_zero]⟩
  have minus_sq :
      (-𝟙 (tensorObj (F.obj U) (F.obj V))) ≫ (-𝟙 (tensorObj (F.obj U) (F.obj V))) = 𝟙 _ := by
    rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Category.id_comp]
  let flip : src ≅ src :=
    { hom := ⟨_, minus_mem⟩
      inv := ⟨_, minus_mem⟩
      hom_inv_id := WideSubcategory.hom_ext _ minus_sq
      inv_hom_id := WideSubcategory.hom_ext _ minus_sq }
  let old : src ⟶ tgt := ⟨F.μ U V, F.μ_mem U V⟩
  let new : src ⟶ tgt := ⟨-F.μ U V, (negComparison F).μ_mem U V⟩
  -- The negated comparison map is the old one precomposed with this involution.
  have factor : new = flip.hom ≫ old :=
    WideSubcategory.hom_ext _ (by
      show -F.μ U V = (-𝟙 (tensorObj (F.obj U) (F.obj V))) ≫ F.μ U V
      rw [Preadditive.neg_comp, Category.id_comp])
  let proj :=
    CategoryTheory.Quotient.functor (zeroBoundaryRel D)
  have iso_flip : IsIso (proj.map flip.hom) := (proj.mapIso flip).isIso_hom
  have iso_old : IsIso (proj.map old) := split U V
  have image : proj.map new = proj.map flip.hom ≫ proj.map old :=
    calc
      proj.map new = proj.map (flip.hom ≫ old) := congrArg proj.map factor
      _ = proj.map flip.hom ≫ proj.map old := proj.map_comp flip.hom old
  have iso_new : IsIso (proj.map new) := by
    rw [image]
    exact IsIso.comp_isIso' iso_flip iso_old
  exact iso_new

end FurtherTheory.Costello

end
