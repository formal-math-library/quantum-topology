import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.CategoryTheory.ObjectProperty.Extensions

/-!
# Short exact sequences in the bounded below derived category

## Main results

* `exists_distTriang_singleFunctor`: the distinguished triangle of a short exact sequence.
* The objects that belong to a triangulated subcategory, as complexes in degree zero, are closed
  under extensions.
-/

open CategoryTheory Pretriangulated DerivedCategory

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- A short exact sequence gives a distinguished triangle in the bounded below derived category. -/
theorem exists_distTriang_singleFunctor {S : ShortComplex C} (hS : S.ShortExact) :
    ∃ δ : (Plus.singleFunctor C 0).obj S.X₃ ⟶ ((Plus.singleFunctor C 0).obj S.X₁)⟦(1 : ℤ)⟧,
      Triangle.mk ((Plus.singleFunctor C 0).map S.f) ((Plus.singleFunctor C 0).map S.g) δ ∈
        distTriang (Plus C) := by
  let d : Plus.ι.obj ((Plus.singleFunctor C 0).obj S.X₃) ⟶
    (Plus.ι ⋙ shiftFunctor _ (1 : ℤ)).obj ((Plus.singleFunctor C 0).obj S.X₁) := hS.singleδ
  refine ⟨Plus.ι.preimage (d ≫ (Plus.ι.commShiftIso (1 : ℤ)).inv.app _), ?_⟩
  refine isomorphic_distinguished _ hS.singleTriangle_distinguished _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · have h : Plus.ι.map (Plus.ι.preimage (d ≫ (Plus.ι.commShiftIso (1 : ℤ)).inv.app _)) ≫
        (Plus.ι.commShiftIso (1 : ℤ)).hom.app _ = d := by
      rw [Functor.map_preimage, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    exact (congrArg (_ ≫ ·) ((shiftFunctor _ (1 : ℤ)).map_id _)).trans
      ((Category.comp_id _).trans (h.trans (Category.id_comp _).symm))

instance (P : ObjectProperty (Plus C)) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] :
    (P.inverseImage (Plus.singleFunctor C 0)).IsClosedUnderExtensions where
  prop_X₂_of_shortExact hS h₁ h₃ :=
    P.ext_of_isTriangulatedClosed₂ _ (exists_distTriang_singleFunctor hS).choose_spec h₁ h₃

end ComparisonTheorems.GeometricCanonicalBasis
