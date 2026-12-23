import Mathlib.CategoryTheory.Triangulated.SpectralObject
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Spectral objects in triangulated subcategories

A spectral object whose values lie in a triangulated subcategory is a spectral object of this
subcategory.
-/

open CategoryTheory Limits Pretriangulated ComposableArrows

namespace FurtherNotions

variable {C ι : Type*} [Category* C] [Category* ι] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A spectral object whose values lie in a triangulated subcategory, in this subcategory. -/
noncomputable def liftSpectralObject (X : Triangulated.SpectralObject C ι) (P : ObjectProperty C)
    [P.IsTriangulated] (h : ∀ D, P (X.ω₁.obj D)) :
    Triangulated.SpectralObject P.FullSubcategory ι where
  ω₁ := P.lift X.ω₁ h
  δ' :=
    { app D := P.fullyFaithfulι.preimage (X := (P.lift X.ω₁ h).obj ((functorArrows ι 1 2 2).obj D))
        (Y := ((P.lift X.ω₁ h).obj ((functorArrows ι 0 1 2).obj D))⟦(1 : ℤ)⟧)
        (X.δ'.app D ≫ (P.ι.commShiftIso (1 : ℤ)).inv.app
          ((P.lift X.ω₁ h).obj ((functorArrows ι 0 1 2).obj D)))
      naturality D E f := P.ι.map_injective (by
        have h₁ := X.δ'.naturality f
        have h₂ := (P.ι.commShiftIso (1 : ℤ)).inv.naturality
          ((P.lift X.ω₁ h).map ((functorArrows ι 0 1 2).map f))
        refine (P.ι.map_comp _ _).trans (Eq.trans ?_ (P.ι.map_comp _ _).symm)
        rw [P.fullyFaithfulι.map_preimage, P.fullyFaithfulι.map_preimage]
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
        exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans
          (Category.assoc _ _ _).symm)) }
  distinguished' D := by
    refine isomorphic_distinguished _ (X.distinguished' D) _ (Triangle.isoMk _ _ (Iso.refl _)
      (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · refine (congrArg (_ ≫ ·) ((shiftFunctor C (1 : ℤ)).map_id _)).trans
        ((Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm))
      refine (congrArg (· ≫ _) (P.fullyFaithfulι.map_preimage _)).trans ?_
      exact (Category.assoc _ _ _).trans ((congrArg (X.δ'.app D ≫ ·)
        ((P.ι.commShiftIso (1 : ℤ)).inv_hom_id_app _)).trans (Category.comp_id _))

end FurtherNotions
