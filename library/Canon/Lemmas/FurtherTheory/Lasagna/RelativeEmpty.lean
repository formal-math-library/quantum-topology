/-
Homology relative to a set without points.
-/
import Canon.AlgebraicTopology.SingularChainComplex.Homology
import Canon.Lemmas.SingularHomology.RelativeFunctor
import Canon.Lemmas.SingularHomology.ZeroSetClass

/-!
# Homology relative to a set without points

The map from the homology of a space to its homology relative to a set without points is injective.

## Main result

* `AlgebraicTopology.ZeroSetChart.injective_toRelative`: the statement above.
-/

open CategoryTheory Function Set

noncomputable section

namespace AlgebraicTopology.ZeroSetChart

variable {X : Type} [TopologicalSpace X]

/-- The homology of a space is the homology of its subspace of all points. -/
theorem bijective_homologyMap_toUniv (n : ℕ) :
    Bijective (HomologicalComplex.homologyMap (singularChainMap ℤ (toUniv X)) n).hom := by
  have : IsIso (HomologicalComplex.homologyMap (singularChainMap ℤ (toUniv X)) n) :=
    inferInstanceAs (IsIso (((singularHomologyB ℤ n).mapIso (TopCat.isoOfHomeo
      (X := TopCat.of X) (Y := TopCat.of (univ : Set X)) (Homeomorph.Set.univ X).symm)).hom))
  exact ConcreteCategory.bijective_of_isIso
    (HomologicalComplex.homologyMap (singularChainMap ℤ (toUniv X)) n)

/-- The map to the homology relative to a set without points is injective. -/
theorem injective_toRelative {B : Set X} [IsEmpty B] (n : ℕ) :
    Injective (toRelative ℤ B n).hom := by
  rw [toRelative, ModuleCat.hom_comp]
  exact (relativeHomology.bijective_fromAbsolute_of_isEmpty ℤ (subset_univ B) n).1.comp
    (bijective_homologyMap_toUniv n).1

end AlgebraicTopology.ZeroSetChart

end
