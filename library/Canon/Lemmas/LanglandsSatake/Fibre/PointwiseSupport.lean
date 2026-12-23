import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.SectionTriangle

/-!
# Supports read at the points

For operations on complexes, an object vanishing on an open has zero extraordinary inverse image at
the points of the open.

## Main results

* `LanglandsSatake.isZero_pull_of_vanishesOn`
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry

noncomputable section

namespace LanglandsSatake

open ClassicalLanglands.ProperComparison

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] (O : Operations H)
  {X : SmoothVariety k}

/-- An object vanishing on an open is zero at its points. -/
theorem isZero_pull_of_vanishesOn {U : X.obj.left.Opens} {M : H X} (hM : O.vanishesOn X U M)
    (x : point ⟶ X) (hx : pointImage x ∈ U) : IsZero ((O.pull x).obj M) := by
  obtain ⟨x', rfl⟩ := exists_lift_openInclusion x hx
  exact ((O.pull x').map_isZero hM).of_iso ((O.pullComp x' _).some.app M).symm

end LanglandsSatake

end
