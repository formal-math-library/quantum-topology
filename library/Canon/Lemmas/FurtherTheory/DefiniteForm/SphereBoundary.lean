/-
Negative definite four-manifolds that bound rational homology spheres.
-/
import Canon.Lemmas.FurtherTheory.DefiniteForm.HomologyForm
import Canon.Lemmas.FurtherTheory.DefiniteForm.InfiniteOrder
import Canon.Lemmas.FurtherTheory.DefiniteForm.RelativeClasses
import Canon.Lemmas.NegativeDefiniteFilling.RelativeRestriction

/-!
# Fillings of rational homology spheres

Let the compact oriented four-manifold `X` bound a rational homology sphere.  Then `X` is negative
definite exactly when its intersection form on `H₂(X; ℤ)` modulo torsion is.

## Main results

* `FurtherTheory.isNegativeDefinite_iff_forall_notMem_torsion`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology FloerAnalysis

noncomputable section

namespace FurtherTheory

/-- **The form modulo torsion.**  Let `X` bound a rational homology sphere `Y`.  Then `X` is
negative definite exactly when its intersection form is negative on every class of `H₂(X; ℤ)` that
is not torsion. -/
theorem isNegativeDefinite_iff_forall_notMem_torsion {X Y : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {oX : Manifold.Orientation (𝓡∂ 4) X} {oY : Manifold.Orientation (𝓡 3) Y} {j : Y → X}
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (hj : oY.IsBoundary j oX)
    {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))}
    (hQ : Manifold.IsHomologyIntersectionForm oX Q) :
    IsNegativeDefinite oX ↔ ∀ x ∉ AddCommGroup.torsion _, Q x x < 0 := by
  obtain ⟨hinj, hsurj⟩ := (bijective_relativeToAbsolute_iff ℚ ℚ ((𝓡∂ 4).boundary X) 2).2
    (isRelativeRestrictionBijective_boundary hY hj)
  have key : ∀ x, x ∉ AddCommGroup.torsion _ ↔ ∃ y, Q x y ≠ 0 := fun x => by
    refine ⟨exists_apply_ne_zero_of_surjective hQ hsurj, ?_⟩
    rintro ⟨y, hy⟩ hx
    exact hy ((Q.flip y).toAddMonoidHom.isOfFinAddOrder hx).eq_zero'
  simp only [isNegativeDefinite_iff, hinj, and_true, hasNegativeDefiniteForm_iff_homology hQ, key]

end FurtherTheory

end
