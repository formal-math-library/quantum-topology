/-
The ring in which one circle of a surface is slid over another one.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscTheorem
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The place of a slide

A circle of a system on a surface is slid over another one in a ring around this one. In a plane
chart of the ring the second circle is the unit circle, and the first one is a straight line which is
pushed over the disc.

## Main definitions

* `slideProfile`: the line after the push is the graph of this function.
* `slideRing`: the ring in the plane.
* `IsSlidePlace a b b' m j κ`: in the chart `κ` the circle `b j` is slid over `b m`, which gives
  `b' j`, and the circles `a` cross both in rays.
-/

open Set Metric
open scoped ContDiff

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The abscissa of the slid line at the height `y`: it leaves the line `x = 2` and passes the disc
of radius `2` on the other side. -/
def slideProfile (y : ℝ) : ℝ := 4 * Real.smoothTransition ((y ^ 2 - 4) / 5) - 2

theorem contDiff_slideProfile : ContDiff ℝ ∞ slideProfile :=
  (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (((contDiff_id.pow 2).sub contDiff_const).div_const 5))).sub contDiff_const

theorem slideProfile_of_le {y : ℝ} (hy : |y| ≤ 2) : slideProfile y = -2 := by
  rw [slideProfile, Real.smoothTransition.zero_of_nonpos]
  · norm_num
  · have := sq_le_sq' (abs_le.1 hy).1 (abs_le.1 hy).2
    linarith

theorem slideProfile_of_ge {y : ℝ} (hy : 3 ≤ |y|) : slideProfile y = 2 := by
  rw [slideProfile, Real.smoothTransition.one_of_one_le]
  · norm_num
  · have : 3 ^ 2 ≤ |y| ^ 2 := pow_le_pow_left₀ (by norm_num) hy 2
    rw [sq_abs] at this
    linarith

theorem slideProfile_mem (y : ℝ) : slideProfile y ∈ Icc (-2 : ℝ) 2 := by
  have h1 := Real.smoothTransition.nonneg ((y ^ 2 - 4) / 5)
  have h2 := Real.smoothTransition.le_one ((y ^ 2 - 4) / 5)
  constructor <;> rw [slideProfile] <;> linarith

theorem slideProfile_neg (y : ℝ) : slideProfile (-y) = slideProfile y := by
  rw [slideProfile, slideProfile, neg_sq]

/-- The slid line is off the disc of radius `2`. -/
theorem two_le_norm_slideProfile (y : ℝ) : 2 ≤ ‖(⟨slideProfile y, y⟩ : ℂ)‖ := by
  rcases le_total |y| 2 with h | h
  · refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [slideProfile_of_le h]
    norm_num
  · exact h.trans (Complex.abs_im_le_norm ⟨slideProfile y, y⟩)

/-- The ring in the plane in which a circle is slid. -/
def slideRing : Set ℂ := {v | 1 / 2 < ‖v‖ ∧ ‖v‖ < 10}

/-- The circle `b j` is slid over the circle `b m` in the chart `κ` of a ring of the surface around
`b m`. In the chart `b m` is the unit circle and `b j` is the line `x = 2`, which is pushed over the
disc; the circles `a` are rays near the negative axis. -/
structure IsSlidePlace {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n : ℕ}
    (a b b' : Fin n → Set S) (m j : Fin n) (κ : ℂ → S) : Prop where
  ne : m ≠ j
  isDisc : FloerAnalysis.BP.IsDisc κ slideRing
  circle : b m = κ '' sphere 0 1
  line : b j ∩ κ '' slideRing = κ '' {v ∈ slideRing | v.re = 2}
  disjoint : ∀ l, l ≠ m → l ≠ j → Disjoint (b l) (κ '' slideRing)
  eq : ∀ l, l ≠ j → b' l = b l
  graph : b' j = (b j \ κ '' {v ∈ slideRing | v.re = 2}) ∪
    κ '' {v ∈ slideRing | v.re = slideProfile v.im}
  rays : ∀ l, ∃ T : Set ℂ, T ⊆ sphere 0 1 ∧ (∀ v ∈ T, |v.im| < -v.re) ∧
    a l ∩ κ '' slideRing = κ '' {w ∈ slideRing | ∃ r : ℝ, 0 < r ∧ ∃ v ∈ T, w = r • v}

end FurtherProofs.KuperbergFramed
