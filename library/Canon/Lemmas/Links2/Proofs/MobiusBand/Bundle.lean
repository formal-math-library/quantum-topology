import Canon.Lemmas.Links2.Proofs.MobiusBand.Basic
import Canon.Other.Proofs.Lemmas.Skein.MobiusBundle

/-!
# The two Möbius bundles

The homeomorphism of the two open Möbius bands is one of bundles over the circle: it carries the
projection of the one to that of the other, and the core circle to the core circle.
-/

noncomputable section

open Complex
open Published2 (OpenMobiusBand)
open scoped Real

namespace Published2.Links.MobiusBand

/-- **The projections onto the circle agree** under the homeomorphism of the bands. -/
theorem base_bandHomeomorph (x : OpenMobiusBand) :
    Canon.MobiusBand.base (bandHomeomorph x) = x.proj := by
  obtain ⟨s, t⟩ := x
  exact Canon.MobiusBand.base_wrap !₂[(s : ℝ), t]

/-- **The core circles agree** under the homeomorphism of the bands, point by point. -/
theorem bandHomeomorph_core (z : Circle) :
    bandHomeomorph (OpenMobiusBand.core z) = Canon.MobiusBand.core z := by
  have h : 2 * π * Int.fract (arg z / (2 * π)) = arg z - ⌊arg z / (2 * π)⌋ * (2 * π) := by
    rw [Int.fract, mul_sub, mul_div_cancel₀ _ Real.two_pi_pos.ne', mul_comm (2 * π) (_ : ℝ)]
  refine Subtype.ext (Prod.ext ?_ (by simp [OpenMobiusBand.core, bandHomeomorph_mk,
    Canon.MobiusBand.core, Canon.MobiusBand.wrap, Canon.MobiusBand.wrapAmbient,
    Set.rangeFactorization]))
  show exp ((2 * π * Int.fract (arg z / (2 * π)) : ℝ) * I) = z
  rw [← Circle.coe_exp, h, Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one, Circle.exp_arg]

end Published2.Links.MobiusBand
