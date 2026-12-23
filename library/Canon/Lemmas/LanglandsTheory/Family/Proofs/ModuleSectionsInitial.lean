import Canon.Lemmas.LanglandsTheory.Family.Proofs.SectionFibres
import Canon.Lemmas.LanglandsTheory.Family.UniversalArrowsOverEdge

/-!
# Universal arrows to pullbacks of sections of modules are strongly initial

Over a field of characteristic zero the sections of modules on a space with one position form a
stable infinity-category and pullback of them is exact.  So an arrow to a pullback that is
universal in the homotopy categories over a map to one position is strongly initial among the
arrows over that map.

## Main results

* `LanglandsTheory.isStronglyInitial_arrowVertex_moduleSections`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry LanglandsSpectral
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k] {K K' : SSet.{u + 1}} {a : K ⟶ DGAlgebra k}
  {a' : K' ⟶ DGAlgebra k}

/-- **An arrow to a pullback of sections of modules that is universal in the homotopy categories
over a map to one position is strongly initial over that map.** -/
theorem isStronglyInitial_arrowVertex_moduleSections (f : K' ⟶ K) (hf : f ≫ a = a')
    {A b : FinPtd.{u + 1}} (hb : b = FinPtd.of 1) {φ : A ⟶ b}
    {c : (sectionsOn (moduleFamilyProj k) a') _⦋0⦌} {d : (sectionsOn (moduleFamilyProj k) a) _⦋0⦌}
    (θ : Edge c ((sectionsPullback (moduleFamilyProj k) f hf).app _ d))
    (hθ : (coCartesianSectionsProj (moduleFamilyProj k) (a' ▷ NFin.{u + 1})).app _ θ.edge =
      ComposableArrows.mk₁ φ)
    (hu : IsUniversalOver (sectionsIndex (moduleFamilyProj k) a')
      (sectionsIndex (moduleFamilyProj k) a) (sectionsFunctor (moduleFamilyProj k) f hf) φ (𝟙 b)
      (y := HomotopyCategory.mk d) (HomotopyCategory.homMk θ.toTruncated)) :
    IsStronglyInitial (SquareCompletion.arrowVertex
      (coCartesianSectionsProj (moduleFamilyProj k) (a' ▷ NFin.{u + 1})) θ) := by
  subst hb
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := hM.1
  have := quasicategory_coCartesianSections_of_innerFibration (moduleFamilyProj k)
    (a' ▷ NFin.{u + 1})
  let π := coCartesianSectionsProj (moduleFamilyProj k) (a' ▷ NFin.{u + 1})
  let R := sectionsPullback (moduleFamilyProj k) f hf
  let π' := coCartesianSectionsProj (moduleFamilyProj k) (a ▷ NFin.{u + 1})
  have hR : R ≫ π = π' := sectionsPullback_proj _ f hf
  have hC := isStableCategory_fibre_sectionsOn a'
  have key : ∀ π₁ : sectionsOn (moduleFamilyProj k) a ⟶ NFin.{u + 1}, π' = π₁ →
      IsStableCategory (InfinityCat.fibre π₁ (NFin.pt.{u + 1} 1) : SSet.{u + 1}) := by
    rintro _ rfl
    exact isStableCategory_fibre_sectionsOn a
  have hD := key (R ≫ π) hR.symm
  have hpr : ∀ L : SSet.{u + 1}, (∀ n, Small.{u} (L.obj n)) →
      InfinityCat.PreservesColimitsOfShape L
        (SquareCompletion.fibreRestriction π R (NFin.pt.{u + 1} 1)) := fun L hL =>
    preservesColimitsOfShape_fibre_sectionsPullback f hf hR.symm _ (Subcomplex.lift_ι _ _) hL
  have := hC.quasicategory
  have := hD.quasicategory
  exact SquareCompletion.isStronglyInitial_arrowVertex_of_isUniversalOver (π := π) (R := R)
    hM.isCoCartesianFibration_familiesProj hR (innerFibration_familiesProj hM.1) hC hD
    (fun z hz => isZeroVertex_app_of_preservesSmallColimits
      ((preservesSmallColimits_iff _).2 hpr) hC.exists_zero hz)
    (fun w hw => isPushoutSquare_comp_of_preserves (hpr _ (small_horn_two 0)) hw) θ hθ hu

end LanglandsTheory

end
