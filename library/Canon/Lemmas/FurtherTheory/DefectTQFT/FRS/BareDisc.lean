/-
The double of the flat disc without insertions.
-/
import Canon.Lemmas.DefectTQFT.FRS.BareSphere
import Canon.Lemmas.DefectTQFT.FRS.FlatDouble
import Canon.Lemmas.DefectTQFT.FRS.FlatSquares

/-!
# The double of the bare flat disc

The round sphere without marked points is the double of the flat disc without insertions.

## Main definitions

* `FurtherTheory.FlatCoupon.bareDouble`: this double.
-/

open CategoryTheory MonoidalCategory MonObj Set AlgebraicTopology
open DefectTQFT DefectTQFT.FRS DefectTQFT.FlatDisc DefectTQFT.RoundSphere

noncomputable section

universe w v u

namespace FurtherTheory.FlatCoupon

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A]

/-- The round sphere without marked points is the double of the flat disc without insertions. -/
def bareDouble (M : Mod C A) : Double (bareSheet (k := k) M) where
  height := flatHeight
  isBoundaryDefining := isBoundaryDefining_flatHeight
  surface := BareSphere.unmarked
  incl := flatIncl
  contMDiff_incl := contMDiff_flatIncl
  injective_incl := injective_flatIncl
  injective_mfderiv_incl := injective_mfderiv_flatIncl
  range_incl := range_flatIncl
  upper_orientation s h := (orientation_flatProj s).1 h
  lower_orientation s h := (orientation_flatProj s).2 h
  lagrangian_eq := by
    have h : Subsingleton (singularCohomologyB ℝ S2 ℝ 1) :=
      subsingleton_singularCohomology_one_sphere ℝ ℝ (le_refl 2)
    exact SetLike.ext fun a => iff_of_true ((h.elim a 0) ▸ zero_mem _) ((h.elim a 0) ▸ zero_mem _)
  marks_bulk b := b.elim
  marks_bulk_opposite b := b.elim
  marks_bdry b := b.elim
  marks_over _ h := absurd h (Set.notMem_empty _)

end FurtherTheory.FlatCoupon
