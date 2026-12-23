/-
The dimension of the space of conjugacy classes for the isometries of the circle.
-/
import Canon.Lemmas.Gauge.HalfTwistTorus.Group
import Canon.Lemmas.Goldman.Symplectic.QuotientManifold
import Canon.Published2.RepresentationSpace.Deformation

/-!
# The isometries of the circle

The group `O(2)` of the isometries of the circle has two components and a line as Lie algebra, which
is its own centre and on which the reflections act as `-1`.  So the centre of the group has Lie
algebra zero, and the dimension of the space of conjugacy classes in the proofs, which is made for
connected groups, exceeds the official one by two.

## Main results

* `Published2.Links.RepresentationSpace.CircleIsometries`: the Lie group.
* `Published2.Links.RepresentationSpace.CircleIsometries.orbitSpaceDim_eq`,
  `Published2.Links.RepresentationSpace.CircleIsometries.surfaceQuotientDim_eq`: the two dimensions.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.RepresentationSpace

open Gauge.HalfTwistTorus Published2.RepresentationSpace

/-- **The group `O(2)`** of the isometries of the circle, as a Lie group modelled on a line. -/
def CircleIsometries : Type := CircleFlip

namespace CircleIsometries

instance : Group CircleIsometries := inferInstanceAs (Group CircleFlip)

instance : TopologicalSpace CircleIsometries := inferInstanceAs (TopologicalSpace CircleFlip)

instance : ChartedSpace (R1 × E₀) CircleIsometries :=
  inferInstanceAs (ChartedSpace (ModelProd R1 E₀) CircleFlip)

instance : LieGroup 𝓘(ℝ, R1 × E₀) ∞ CircleIsometries := by
  rw [modelWithCornersSelf_prod]
  exact inferInstanceAs (LieGroup groupModel ∞ CircleFlip)

/-- The reflection in a diameter. -/
def reflection : CircleIsometries := CircleFlip.mk 0 (-1)

/-- The reflection acts on the Lie algebra as `-1`. -/
theorem adRepresentation_reflection (X : GroupLieAlgebra 𝓘(ℝ, R1 × E₀) CircleIsometries) :
    LieGroup.adRepresentation 𝓘(ℝ, R1 × E₀) CircleIsometries reflection X = -X := by
  have key : ∀ I : ModelWithCorners ℝ (R1 × E₀) (R1 × E₀), I = groupModel →
      @id (R1 × E₀) (@mfderiv ℝ _ (R1 × E₀) _ _ (R1 × E₀) _ I CircleIsometries _ _ (R1 × E₀) _ _
        (R1 × E₀) _ I CircleIsometries _ _ (fun x => reflection * x * reflection⁻¹) 1 X) =
        -(@id (R1 × E₀) X) := by
    rintro _ rfl
    refine (adjoint_eq (CircleFlip.mk 0 (-1)) X).trans ?_
    simp [signOf, CircleFlip.sign, CircleFlip.mk]
  exact key _ modelWithCornersSelf_prod

/-- The Lie algebra is a line. -/
theorem finrank_model : finrank ℝ (R1 × E₀) = 1 := by
  rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]

/-- The Lie algebra is its own centre. -/
theorem centerSubmodule_eq_top :
    Goldman.centerSubmodule 𝓘(ℝ, R1 × E₀) CircleIsometries = ⊤ := by
  have : IsAddTorsionFree (R1 × E₀) := .of_isTorsionFree ℝ _
  obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.1 finrank_model
  refine eq_top_iff.2 fun z _ => (Goldman.mem_centerSubmodule _).2 fun a => ?_
  obtain ⟨c, rfl⟩ := hv z
  obtain ⟨d, rfl⟩ := hv a
  have h := LieGroup.ChartCalculus.structureForm_swap 𝓘(ℝ, R1 × E₀) CircleIsometries v v
  rw [map_smul, map_smul, smul_apply, self_eq_neg.1 h, smul_zero, smul_zero]

/-- No vector is fixed by the group. -/
theorem invariants_eq_bot :
    (LieGroup.adRepresentation 𝓘(ℝ, R1 × E₀) CircleIsometries).invariants = ⊥ := by
  have : IsAddTorsionFree (GroupLieAlgebra 𝓘(ℝ, R1 × E₀) CircleIsometries) :=
    .of_isTorsionFree ℝ _
  exact eq_bot_iff.2 fun X hX =>
    self_eq_neg.1 ((hX reflection).symm.trans (adRepresentation_reflection X))

/-- For `O(2)` the dimension in the proofs is `2g`. -/
theorem orbitSpaceDim_eq (g : ℕ) :
    Goldman.orbitSpaceDim ℝ (R1 × E₀) CircleIsometries g = 2 * g := by
  rw [Goldman.orbitSpaceDim, centerSubmodule_eq_top, finrank_top, finrank_model]
  omega

/-- For `O(2)` the official dimension is `2g - 2`. -/
theorem surfaceQuotientDim_eq (g : ℕ) :
    surfaceQuotientDim 𝓘(ℝ, R1 × E₀) CircleIsometries g = 2 * g - 2 := by
  rw [surfaceQuotientDim, invariants_eq_bot, finrank_bot,
    show finrank ℝ (GroupLieAlgebra 𝓘(ℝ, R1 × E₀) CircleIsometries) = 1 from finrank_model]
  ring

end CircleIsometries

end Published2.Links.RepresentationSpace
