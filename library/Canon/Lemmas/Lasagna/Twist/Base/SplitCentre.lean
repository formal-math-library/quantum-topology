/-
The two centres of a split diagram and their sides.
-/
import Canon.Lasagna.KhovanovTheory
import Canon.Lemmas.Lasagna.Twist.Base.SplitStretch

/-!
# The sides of a split diagram

The ball and the segments of each centre of a split diagram lie on its side of the hyperplane
`x₀ = 0`, so the two halves of the diagram are disjoint.

## Main results

* `Lasagna.inSplitHemisphere_of_mem_splitRay`, `Lasagna.inSplitHemisphere_of_mem_ball`.
* `Lasagna.eq_of_inSplitHemisphere`: a point is on one side at most.
-/

open scoped RealInnerProductSpace
open Metric

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

theorem norm_splitCentre (b : Bool) : ‖splitCentre b‖ = 1 / 2 := by
  cases b <;> simp [splitCentre]

theorem splitCentre_not (b : Bool) : splitCentre (!b) = -splitCentre b := by
  cases b <;> ext i <;> fin_cases i <;> simp [splitCentre]

/-- The points of a ray of a split diagram are on the side of its centre. -/
theorem inSplitHemisphere_add_smul {b : Bool} {p : E4} (hp : InSplitHemisphere b p) {t : ℝ}
    (ht : 0 ≤ t) : InSplitHemisphere b (splitCentre b + t • p) := by
  rw [InSplitHemisphere, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_splitCentre]
  nlinarith [mul_nonneg ht (le_of_lt hp)]

/-- The same for a point of the segment itself. -/
theorem inSplitHemisphere_of_mem_splitRay {b : Bool} {p x : E4} (hp : InSplitHemisphere b p)
    (hx : x ∈ splitRay b p) : InSplitHemisphere b x := by
  obtain ⟨-, t, ht, rfl⟩ := hx
  exact inSplitHemisphere_add_smul hp (by linarith)

/-- So are the points of its ball. -/
theorem inSplitHemisphere_of_mem_ball {b : Bool} {q : E4} (hq : ‖q‖ ≤ 1) :
    InSplitHemisphere b (splitCentre b + (1 / 4 : ℝ) • q) := by
  rw [InSplitHemisphere, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_splitCentre]
  nlinarith [(abs_le.1 (abs_real_inner_le_norm (splitCentre b) q)).1, norm_splitCentre b,
    norm_nonneg q]

theorem eq_of_inSplitHemisphere {b i : Bool} {x : E4} (hb : InSplitHemisphere b x)
    (hi : InSplitHemisphere i x) : b = i := by
  by_contra h
  rw [show i = !b by cases b <;> cases i <;> simp_all, InSplitHemisphere, splitCentre_not,
    inner_neg_left] at hi
  rw [InSplitHemisphere] at hb
  linarith

end Lasagna

end
