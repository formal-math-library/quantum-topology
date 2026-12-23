/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.Crease

/-!
# Halves of a triangle

A triangle is cut from its first corner or its last one to the middle of the opposite side.

## Main definitions

* `FurtherTheorems.GraphHQFT.half`: half of a triangle.

## Main results

* `FurtherTheorems.GraphHQFT.diamondHalf_half`: the halves are sides of flat tetrahedra.
-/

open Function Set DefectTQFT FieldTheoryResults.RimSystem FieldTheoryResults.DeltaSurface
open scoped unitInterval

universe w' v'

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- **Half of a triangle**: it is cut from its first corner, if `front`, or from its last one, to
the middle of the opposite side.  The half has the upper or the lower end of this side. -/
def half (front upper : Bool) : C(stdSimplex ℝ (Fin 3), stdSimplex ℝ (Fin 3)) where
  toFun q := ⟨match front, upper with
      | true, false => ![q 0, q 1 + q 2 / 2, q 2 / 2]
      | true, true => ![q 0, q 1 / 2, q 1 / 2 + q 2]
      | false, false => ![q 0 + q 1 / 2, q 1 / 2, q 2]
      | false, true => ![q 0 / 2, q 0 / 2 + q 1, q 2], by
    have h := (Fin.sum_univ_three q).symm.trans q.2.2
    have h₀ : 0 ≤ q 0 := q.2.1 0
    have h₁ : 0 ≤ q 1 := q.2.1 1
    have h₂ : 0 ≤ q 2 := q.2.1 2
    cases front <;> cases upper <;>
      refine ⟨Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩,
        (Fin.sum_univ_three _).trans ?_⟩ <;>
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two] <;> linarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hc : ∀ i, Continuous fun q : stdSimplex ℝ (Fin 3) => q i := fun i =>
      (continuous_apply i).comp continuous_subtype_val
    have h₀ := hc 0
    have h₁ := hc 1
    have h₂ := hc 2
    refine continuous_pi (Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩) <;>
      cases front <;> cases upper
    exacts [h₀.add (h₁.div_const 2), h₀.div_const 2, h₀, h₀, h₁.div_const 2,
      (h₀.div_const 2).add h₁, h₁.add (h₂.div_const 2), h₁.div_const 2, h₂, h₂, h₂.div_const 2,
      (h₁.div_const 2).add h₂]

/-- The halves are sides of the flat tetrahedra. -/
theorem diamondHalf_half (front o upper : Bool) (q : stdSimplex ℝ (Fin 3)) :
    diamondHalf (cutSide front) o (half front upper q) =
      crease front o (tetraSide (endCorner front (!upper)) q) := by
  have hq : ∀ i, tetraSide (endCorner front (!upper)) q ((endCorner front (!upper)).succAbove i) =
      q i := stdSimplex.map_succAbove_apply _ q
  have hn := tetraSide_apply_self (endCorner front (!upper)) q
  have h₀ : 0 ≤ q 0 := q.2.1 0
  have h₁ : 0 ≤ q 1 := q.2.1 1
  have h₂ : 0 ≤ q 2 := q.2.1 2
  refine Subtype.ext (Prod.ext ?_ ?_)
  · cases front <;> cases upper
    · show hemisphere o * q 2 = min (tetraSide 2 q 0) (tetraSide 2 q 2) +
        hemisphere o * tetraSide 2 q 3
      rw [show tetraSide 2 q 0 = q 0 from hq 0, show tetraSide 2 q 2 = 0 from hn,
        show tetraSide 2 q 3 = q 2 from hq 2, min_eq_right h₀, zero_add]
    · show hemisphere o * q 2 = min (tetraSide 0 q 0) (tetraSide 0 q 2) +
        hemisphere o * tetraSide 0 q 3
      rw [show tetraSide 0 q 2 = q 1 from hq 1, show tetraSide 0 q 0 = 0 from hn,
        show tetraSide 0 q 3 = q 2 from hq 2, min_eq_left h₁, zero_add]
    · show hemisphere o * q 0 = min (tetraSide 3 q 1) (tetraSide 3 q 3) +
        hemisphere o * tetraSide 3 q 0
      rw [show tetraSide 3 q 1 = q 1 from hq 1, show tetraSide 3 q 3 = 0 from hn,
        show tetraSide 3 q 0 = q 0 from hq 0, min_eq_right h₁, zero_add]
    · show hemisphere o * q 0 = min (tetraSide 1 q 1) (tetraSide 1 q 3) +
        hemisphere o * tetraSide 1 q 0
      rw [show tetraSide 1 q 3 = q 2 from hq 2, show tetraSide 1 q 1 = 0 from hn,
        show tetraSide 1 q 0 = q 0 from hq 0, min_eq_left h₂, zero_add]
  · cases front <;> cases upper
    · show q 1 / 2 - (q 0 + q 1 / 2) = tetraSide 2 q 2 - tetraSide 2 q 0
      rw [show tetraSide 2 q 0 = q 0 from hq 0, show tetraSide 2 q 2 = 0 from hn]
      ring
    · show q 0 / 2 + q 1 - q 0 / 2 = tetraSide 0 q 2 - tetraSide 0 q 0
      rw [show tetraSide 0 q 2 = q 1 from hq 1, show tetraSide 0 q 0 = 0 from hn]
      ring
    · show q 2 / 2 - (q 1 + q 2 / 2) = tetraSide 3 q 3 - tetraSide 3 q 1
      rw [show tetraSide 3 q 1 = q 1 from hq 1, show tetraSide 3 q 3 = 0 from hn]
      ring
    · show q 1 / 2 + q 2 - q 1 / 2 = tetraSide 1 q 3 - tetraSide 1 q 1
      rw [show tetraSide 1 q 3 = q 2 from hq 2, show tetraSide 1 q 1 = 0 from hn]
      ring

end FurtherTheorems.GraphHQFT

end
