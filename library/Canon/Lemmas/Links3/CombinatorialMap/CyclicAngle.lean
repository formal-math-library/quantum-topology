import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# The cyclic order of angles

Three angles with representatives in increasing order, within one turn, are in positive cyclic
order.
-/

namespace Published3

/-- If `a < b < c < a + 2π` then the angles `a`, `b`, `c` are in strict positive cyclic order. -/
theorem sbtw_coe_angle {a b c : ℝ} (h1 : a < b) (h2 : b < c) (h3 : c < a + 2 * Real.pi) :
    sbtw (a : Real.Angle) b c := by
  have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨hp⟩
  have e1 : toIcoMod hp a b = b :=
    (toIcoMod_eq_iff hp).2 ⟨⟨h1.le, by linarith⟩, 0, by simp⟩
  have e2 : toIocMod hp a c = c :=
    (toIocMod_eq_iff hp).2 ⟨⟨h1.trans h2, h3.le⟩, 0, by simp⟩
  have e3 : toIcoMod hp c b = b + 2 * Real.pi :=
    (toIcoMod_eq_iff hp).2 ⟨⟨by linarith, by linarith⟩, -1, by simp⟩
  have e4 : toIocMod hp c a = a + 2 * Real.pi :=
    (toIocMod_eq_iff hp).2 ⟨⟨by linarith, by linarith⟩, -1, by simp⟩
  rw [sbtw_iff_btw_not_btw]
  constructor
  · refine QuotientAddGroup.btw_coe_iff.2 ?_
    rw [e1, e2]
    exact h2.le
  · intro h
    have h' := QuotientAddGroup.btw_coe_iff.1 h
    rw [e3, e4] at h'
    linarith

/-- Turning counterclockwise from an angle `θ` one meets `θ + α` before `θ + β` if
`0 < α < β < 2π`. -/
theorem sbtw_add_angle (θ : Real.Angle) {α β : ℝ} (h1 : 0 < α) (h2 : α < β)
    (h3 : β < 2 * Real.pi) : sbtw θ (θ + α) (θ + β) := by
  induction θ using Real.Angle.induction_on with
  | _ x =>
    rw [← Real.Angle.coe_add, ← Real.Angle.coe_add]
    exact sbtw_coe_angle (by linarith) (by linarith) (by linarith)

end Published3
