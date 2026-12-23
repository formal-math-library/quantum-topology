import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.DegreeZeroPicard

/-!
# The class of a point of a curve

The ideal of a rational point of a smooth projective curve has degree `-1`, so its class has
infinite order in the group of line bundles.

## Main statements

* `FurtherNotions.exists_hom_mk_idealModule`, `FurtherNotions.mk_idealModule_zpow_eq_one_iff`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.DetCohomology (isInvertible_idealModule_point)

namespace FurtherNotions

open Scheme (LineClass)

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- The ideal of a rational point has degree `-1`. -/
theorem exists_hom_mk_idealModule {y : Spec (.of k) ⟶ X.left} (hy : y ≫ X.hom = 𝟙 _) :
    ∃ δ : X.left.LineClass →* Multiplicative ℤ,
      δ (LineClass.mk _ (isInvertible_idealModule_point hy)) = Multiplicative.ofAdd (-1) := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  let x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X := Over.homMk y hy
  exact ⟨(Autoduality.degreeHom C k).comp
    (LineClass.pullback (fst X (ClassicalLanglands.Picard.specOver k k)).left),
    Autoduality.degreeHom_idealModule C (x := x) (isInvertible_idealModule_point hy) k⟩

/-- The class of the ideal of a rational point of a smooth projective curve has infinite order. -/
theorem mk_idealModule_zpow_eq_one_iff {y : Spec (.of k) ⟶ X.left} (hy : y ≫ X.hom = 𝟙 _) (n : ℤ) :
    LineClass.mk _ (isInvertible_idealModule_point hy) ^ n = 1 ↔ n = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zpow_zero]⟩
  obtain ⟨δ, hd⟩ := exists_hom_mk_idealModule hy
  have h' := congrArg δ h
  rw [map_zpow, hd, map_one, ← ofAdd_zsmul, ofAdd_eq_one] at h'
  simpa using h'

end FurtherNotions
