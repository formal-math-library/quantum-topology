/-
A circle along a quadrilateral that is not convex, as an example of a web.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.SquareCircle

/-!
# A circle along a dart

* `GlFoam.Witness.dartCorner`: the corners of a quadrilateral with one corner turned in.
* `GlFoam.Witness.dartCircle`: the circle of thickness one along its sides.
-/

namespace GlFoam.Witness

/-- The corners of a dart, anticlockwise: the third is turned in. -/
def dartCorner : Fin 4 → ℝ × ℝ :=
  ![(0, 0), (4, 0), (1, 1), (0, 4)]

/-- The circle of thickness one along the sides of the dart. -/
noncomputable def dartCircle : PlaneWeb where
  numEdges := 4
  tail := dartCorner
  head j := dartCorner (j + 1)
  thickness _ := 1
  thickness_pos _ := Nat.one_pos
  tail_ne_head e := by fin_cases e <;> simp [dartCorner, Prod.ext_iff]
  meet e e' h := by
    rintro ⟨x, y⟩ ⟨⟨a, b, ha, hb, hab, hx⟩, ⟨a', b', ha', hb', hab', hy⟩⟩
    fin_cases e <;> fin_cases e' <;>
      first
        | exact absurd rfl h
        | (simp [dartCorner, Prod.ext_iff] at hx hy ⊢
           constructor <;>
             first
               | (left; constructor <;> linarith)
               | (right; constructor <;> linarith))
  degree p hp := by
    simp only [Finset.card_filter, Fin.sum_univ_four]
    rcases hp with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> fin_cases e <;>
      simp [dartCorner, Prod.ext_iff]
  flow p := by
    simp only [Finset.sum_filter, Fin.sum_univ_four]
    simp [dartCorner]
    by_cases h0 : ((0, 0) : ℝ × ℝ) = p <;> by_cases h1 : ((4, 0) : ℝ × ℝ) = p <;>
      by_cases h2 : ((1, 1) : ℝ × ℝ) = p <;> by_cases h3 : ((0, 4) : ℝ × ℝ) = p <;>
      simp_all [add_comm]

end GlFoam.Witness
