/-
The part of degree one of the graded space of homology cylinders.
-/
import Canon.Lemmas.FurtherTheory.HomologyCylinders.DegreeOne.NonzeroClass
import Canon.Lemmas.FurtherTheory.HomologyCylinders.YSurgeryOrder

/-!
# Homology cylinders in degree one

In genus three and more the part of degree one of the graded space of the Y-filtration is not zero
at the product cobordism: the product and the result of one surgery along a Y-graph differ there.

## Main results

* `FurtherTheory.HomologyCylinders.exists_yGraded_one_ne_zero_identity`.
-/

open FiniteTypeFoundations

namespace FurtherTheory.HomologyCylinders

variable {g : ℕ}

/-- **Homology cylinders in degree one**: the graded space of the Y-filtration at the product
cobordism is not zero in degree one. -/
theorem exists_yGraded_one_ne_zero_identity (hg : 3 ≤ g) :
    ∃ x : YGraded (LagrangianClass.mk (Cobordism.identity g) (Cobordism.isLagrangian_identity g)) 1,
      x ≠ 0 := by
  obtain ⟨N, θ, hN, h1, h2⟩ := exists_isYGraphSurgery_not_extendsTo hg
  exact exists_yGraded_one_ne_zero (by omega) (Cobordism.firstHomologyMap_identity_ends g) hN h1 h2
    (a := ⟨_, .refl _⟩)
    (b := ⟨⟨_, N, rfl, hN.isLagrangian (Cobordism.isLagrangian_identity g)⟩,
      .rel _ _ ⟨_, _, rfl, rfl, hN⟩⟩) rfl rfl

end FurtherTheory.HomologyCylinders
