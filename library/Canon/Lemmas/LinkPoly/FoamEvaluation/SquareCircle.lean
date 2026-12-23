/-
A square circle as an example of a web.
-/
import Canon.LinkPoly.FoamEvaluation.Web
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A square circle

* `GlFoam.Witness.squareCorner`: the corners of the unit square, anticlockwise.
* `GlFoam.Witness.squareCircle`: the circle of thickness one along its sides.
-/

namespace GlFoam.Witness

/-- The corners of the unit square, anticlockwise. -/
def squareCorner : Fin 4 → ℝ × ℝ :=
  ![(0, 0), (1, 0), (1, 1), (0, 1)]

/-- The circle of thickness one along the sides of the unit square, anticlockwise. -/
noncomputable def squareCircle : PlaneWeb where
  numEdges := 4
  tail := squareCorner
  head j := squareCorner (j + 1)
  thickness _ := 1
  thickness_pos _ := Nat.one_pos
  tail_ne_head e := by fin_cases e <;> simp [squareCorner, Prod.ext_iff]
  meet e e' h := by
    rintro ⟨x, y⟩ ⟨⟨a, b, ha, hb, hab, hx⟩, ⟨a', b', ha', hb', hab', hy⟩⟩
    fin_cases e <;> fin_cases e' <;>
      first
        | exact absurd rfl h
        | (simp [squareCorner, Prod.ext_iff] at hx hy ⊢
           constructor <;>
             first
               | (left; constructor <;> linarith)
               | (right; constructor <;> linarith))
        | (simp [squareCorner, Prod.ext_iff] at hx hy ⊢; exfalso; linarith)
  degree p hp := by
    simp only [Finset.card_filter, Fin.sum_univ_four]
    rcases hp with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> fin_cases e <;>
      simp [squareCorner, Prod.ext_iff]
  flow p := by
    simp only [Finset.sum_filter, Fin.sum_univ_four]
    simp [squareCorner]
    by_cases h0 : ((0, 0) : ℝ × ℝ) = p <;> by_cases h1 : ((1, 0) : ℝ × ℝ) = p <;>
      by_cases h2 : ((1, 1) : ℝ × ℝ) = p <;> by_cases h3 : ((0, 1) : ℝ × ℝ) = p <;>
      simp_all [add_comm]

end GlFoam.Witness
