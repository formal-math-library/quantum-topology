import Canon.HigherFusion.FusionTwo.LinearEnd
import Canon.Lemmas.HigherFusion.FusionTwo.LinearisationMonoidal

/-!
# Endofunctors of a linearised category

On the linearisation of a category over a field whose only unit is `1`, two isomorphic 1-cells are equal
and an invertible 2-cell is determined by its source and target. The same then holds for the module
transformations between linear module endofunctors, read componentwise.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory
open HigherFusion HigherFusion.Linearisation CategoryTheory.Linearisation

namespace FurtherTheory.LinearisedCells

variable {R : Type w} [Field R] [Subsingleton Rˣ] {D : Type u} [Category.{v} D]
  {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {A : ModuleTwoCategory MC (CategoryTheory.Linearisation R D)} {E F : LinearModuleEnd R A}
  {θ φ : E ⟶ F}

omit [Subsingleton Rˣ] in
/-- The components of an invertible modification are invertible. -/
theorem isIso_component (η : θ ⟶ φ) [IsIso η] (m : CategoryTheory.Linearisation R D) :
    IsIso (η.hom.1.as.app m) :=
  ⟨(inv η).hom.1.as.app m, congrArg (fun t => t.hom.1.as.app m) (IsIso.hom_inv_id η),
    congrArg (fun t => t.hom.1.as.app m) (IsIso.inv_hom_id η)⟩

/-- Parallel invertible modifications are equal. -/
theorem eq_of_isIso (η κ : θ ⟶ φ) [IsIso η] [IsIso κ] : η = κ :=
  InducedBicategory.hom₂_ext (ModuleTwoFunctor.modification_ext fun m =>
    have := isIso_component η m
    have := isIso_component κ m
    HigherFusion.Linearisation.eq_of_isIso _ _)

/-- Transformations with the same components are isomorphic. -/
def isoOfEq (h : ∀ m, (θ.hom.trans.app m).as = (φ.hom.trans.app m).as) : θ ≅ φ :=
  InducedBicategory.isoMk (ModuleTwoFunctor.isoMk (modIsoOfEq h) fun c m => by
    let a := whiskerLeftIso (E.1.χApp c m) (cellOfEq (h (A.actObj c m))) ≪≫ φ.hom.comparison c m
    let b := θ.hom.comparison c m ≪≫
      whiskerRightIso (A.act.map₂Iso (Iso.prod (Iso.refl (𝟙 c)) (cellOfEq (h m)))) (F.1.χApp c m)
    exact HigherFusion.Linearisation.eq_of_isIso a.hom b.hom)

/-- Isomorphic transformations have the same components. -/
theorem component_eq (e : θ ≅ φ) (m : CategoryTheory.Linearisation R D) :
    (θ.hom.trans.app m).as = (φ.hom.trans.app m).as :=
  have := isIso_component e.hom m
  (e.hom.hom.1.as.app m).2.resolve_left fun h =>
    one_ne_zero ((scalar_eq_one_of_isIso (e.hom.hom.1.as.app m)).symm.trans h)

end FurtherTheory.LinearisedCells
