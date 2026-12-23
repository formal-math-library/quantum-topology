import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Have
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The linking number of the complex Hopf link

The two circles `t ↦ (e^{it}, 0)` and `t ↦ (0, e^{it})` of the complex Hopf link have linking
number `+1` for the orientation of the 3-sphere used by `Knot.Link.sphereLinkingNumber`.  The
second circle is moved, through the curves `t ↦ (cos s · e^{it}, sin s · e^{it})` with
`π/4 ≤ s ≤ π/2`, none of which meets the first circle, to the curve `t ↦ (e^{it}, e^{it}) / √2`;
this is the parallel of the first circle with respect to the once twisted tube, whose linking
number with the first circle is `1`.
-/

open Metric Real

noncomputable section

namespace FurtherProofs.DInvariant.Kirby

/-- The angle of the curve at the time `u` of the isotopy: it goes from `π/4` to `π/2`. -/
def hopfAngle (u : ℝ) : ℝ := π / 4 + π / 4 * u

/-- The radius in the first complex line of the component `i` at the time `u` of the isotopy. -/
def hopfRadiusFst (u : ℝ) (i : Fin 2) : ℝ := if i = 0 then 1 else cos (hopfAngle u)

/-- The radius in the second complex line of the component `i` at the time `u` of the
isotopy. -/
def hopfRadiusSnd (u : ℝ) (i : Fin 2) : ℝ := if i = 0 then 0 else sin (hopfAngle u)

/-- The great circle lies in the first complex line: its first radius is `1`. -/
theorem hopfRadiusFst_zero (u : ℝ) : hopfRadiusFst u 0 = 1 := if_pos rfl

/-- The first radius of the moving curve. -/
theorem hopfRadiusFst_one (u : ℝ) : hopfRadiusFst u 1 = cos (hopfAngle u) := if_neg (by decide)

/-- The great circle lies in the first complex line: its second radius is `0`. -/
theorem hopfRadiusSnd_zero (u : ℝ) : hopfRadiusSnd u 0 = 0 := if_pos rfl

/-- The second radius of the moving curve. -/
theorem hopfRadiusSnd_one (u : ℝ) : hopfRadiusSnd u 1 = sin (hopfAngle u) := if_neg (by decide)

/-- The squares of the two radii add up to one. -/
theorem hopfRadius_sq (u : ℝ) (i : Fin 2) : hopfRadiusFst u i ^ 2 + hopfRadiusSnd u i ^ 2 = 1 := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [hopfRadiusFst_zero, hopfRadiusSnd_zero]
    norm_num
  · rw [hopfRadiusFst_one, hopfRadiusSnd_one]
    exact cos_sq_add_sin_sq _

/-- During the isotopy the moving curve stays away from the first complex line. -/
theorem sin_hopfAngle_pos {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : 0 < sin (hopfAngle u) := by
  have hpi := pi_pos
  apply sin_pos_of_pos_of_lt_pi
  · unfold hopfAngle
    nlinarith [hu.1]
  · unfold hopfAngle
    nlinarith [hu.2]

/-- One of the two radii of each component does not vanish during the isotopy. -/
theorem hopfRadius_ne_zero {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (i : Fin 2) :
    hopfRadiusFst u i * 1 ≠ 0 ∨ hopfRadiusSnd u i * 1 ≠ 0 := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · left
    rw [hopfRadiusFst_zero]
    norm_num
  · right
    rw [hopfRadiusSnd_one, mul_one]
    exact (sin_hopfAngle_pos hu).ne'

end FurtherProofs.DInvariant.Kirby
