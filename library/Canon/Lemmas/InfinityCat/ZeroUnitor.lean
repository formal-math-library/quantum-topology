import Canon.InfinityCat.TensoredMappingObject
import Canon.Lemmas.InfinityCat.ZeroStableCategory

/-!
# Spectra act on the zero category

Any infinity-category acts on the zero stable infinity-category by the projection, with any object
as unit; in particular spectra do.

## Main results

* `InfinityCat.ZeroCategory.isUnitConstraint`: the unit constraint of the projection.
* `InfinityCat.ZeroCategory.isUnitor`: the action of spectra.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.ZeroCategory

/-- Any object of any infinity-category is a unit for the projection to the zero category. -/
theorem isUnitConstraint {U : SSet.{u}} (S : U _⦋0⦌) :
    IsUnitConstraint S (snd U (nerve PUnit.{u + 1})) (fst (nerve PUnit.{u + 1}) Δ[1]) :=
  ⟨isTerminalPoint.hom_ext _ _, isTerminalPoint.hom_ext _ _,
    by simpa using isInvertibleTransformation_fst_comp (𝟙 (nerve PUnit.{u + 1}))⟩

open InfinityFoundations in
/-- Spectra act on the zero category by the projection. -/
theorem isUnitor {S : spectra.{w} _⦋0⦌}
    (hS : ∃ e : Edge kanComplexNerve.point.{w} (omegaInfinity.{w}.app _ S),
      IsUniversalArrow omegaInfinity.{w} e) :
    IsUnitor.{w} S (snd spectra.{w} (nerve PUnit.{w + 2})) (fst (nerve PUnit.{w + 2}) Δ[1]) :=
  ⟨preservesColimitsInEachVariable _, isUnitConstraint S, hS, ⟨inferInstance, isPresentable⟩,
    isStableCategory⟩

end InfinityCat.ZeroCategory
