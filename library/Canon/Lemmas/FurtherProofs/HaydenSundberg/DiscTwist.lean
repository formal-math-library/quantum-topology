/-
The full twist of three-space along a disc.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The full twist along a disc

The twist turns the points of `ℂ × ℝ` about the axis `{0} × ℝ`.  From the bottom to the top of the
cylinder `‖w‖ ≤ 1`, `0 ≤ t ≤ 1` the angle grows from zero to a full turn, and outside the cylinder
nothing moves.  The only discontinuities are on the circle `‖w‖ = 1`, `t = 0`, the boundary of the
bottom disc.

## Main definitions

* `FurtherProofs.HaydenSundberg.discTwist n`: the `n`-fold twist, with the cylinder
  `FurtherProofs.HaydenSundberg.twistCylinder` and the circle
  `FurtherProofs.HaydenSundberg.twistCircle`.
-/

noncomputable section

open Set Metric Topology
open scoped ContDiff

namespace FurtherProofs.HaydenSundberg

/-- The cylinder over the unit disc that contains all points moved by the twist. -/
def twistCylinder : Set (ℂ × ℝ) := closedBall 0 1 ×ˢ Icc 0 1

/-- The boundary circle of the bottom disc of the cylinder, where the twist is not continuous. -/
def twistCircle : Set (ℂ × ℝ) := {p | ‖p.1‖ = 1 ∧ p.2 = 0}

/-- The height at which the full turn is reached above the point `w` of the disc: one near the
axis and zero off the open disc. -/
def twistHeight (w : ℂ) : ℝ := Real.smoothTransition (2 * (1 - ‖w‖ ^ 2))

/-- The angle by which the twist turns a point. -/
def twistAngle (p : ℂ × ℝ) : ℝ := 2 * Real.pi * Real.smoothTransition (p.2 / twistHeight p.1)

/-- The `n`-fold full twist of `ℂ × ℝ` along the unit disc. -/
def discTwist (n : ℤ) (p : ℂ × ℝ) : ℂ × ℝ := (Circle.exp (n * twistAngle p) * p.1, p.2)

theorem isCompact_twistCylinder : IsCompact twistCylinder :=
  (isCompact_closedBall 0 1).prod isCompact_Icc

theorem twistCircle_subset : twistCircle ⊆ twistCylinder := fun _ hp =>
  ⟨mem_closedBall_zero_iff.2 hp.1.le, hp.2.ge, hp.2.le.trans zero_le_one⟩

theorem contDiff_twistHeight : ContDiff ℝ ∞ twistHeight :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ)))

theorem twistHeight_nonneg (w : ℂ) : 0 ≤ twistHeight w := Real.smoothTransition.nonneg _

theorem twistHeight_eq_zero {w : ℂ} (hw : 1 ≤ ‖w‖) : twistHeight w = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

theorem twistHeight_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < twistHeight w :=
  Real.smoothTransition.pos_of_pos (by nlinarith [norm_nonneg w])

/-- Near the axis the full turn is reached at height one. -/
theorem twistHeight_eq_one {w : ℂ} (hw : ‖w‖ ^ 2 ≤ 1 / 2) : twistHeight w = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Near the axis the angle depends on the height alone. -/
theorem twistAngle_eq {p : ℂ × ℝ} (hp : ‖p.1‖ ^ 2 ≤ 1 / 2) :
    twistAngle p = 2 * Real.pi * Real.smoothTransition p.2 := by
  rw [twistAngle, twistHeight_eq_one hp, div_one]

/-- There is no turn off the open disc. -/
theorem twistAngle_of_one_le_norm {p : ℂ × ℝ} (hp : 1 ≤ ‖p.1‖) : twistAngle p = 0 := by
  simp [twistAngle, twistHeight_eq_zero hp]

/-- There is no turn below the disc. -/
theorem twistAngle_of_nonpos {p : ℂ × ℝ} (hp : p.2 ≤ 0) : twistAngle p = 0 := by
  simp [twistAngle,
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hp (twistHeight_nonneg _))]

/-- The turn is full above the open disc from a certain height on. -/
theorem twistAngle_of_twistHeight_le {p : ℂ × ℝ} (hw : ‖p.1‖ < 1) (hp : twistHeight p.1 ≤ p.2) :
    twistAngle p = 2 * Real.pi := by
  rw [twistAngle, Real.smoothTransition.one_of_one_le ((one_le_div (twistHeight_pos hw)).2 hp),
    mul_one]

/-- The angle is smooth over the open disc. -/
theorem contDiffAt_twistAngle {p : ℂ × ℝ} (hw : ‖p.1‖ < 1) : ContDiffAt ℝ ∞ twistAngle p :=
  contDiffAt_const.mul (Real.smoothTransition.contDiffAt.comp p (contDiffAt_snd.div
    (contDiff_twistHeight.comp contDiff_fst).contDiffAt (twistHeight_pos hw).ne'))

@[simp] theorem discTwist_snd (n : ℤ) (p : ℂ × ℝ) : (discTwist n p).2 = p.2 := rfl

@[simp] theorem norm_discTwist_fst (n : ℤ) (p : ℂ × ℝ) : ‖(discTwist n p).1‖ = ‖p.1‖ := by
  simp [discTwist]

@[simp] theorem twistAngle_discTwist (n : ℤ) (p : ℂ × ℝ) :
    twistAngle (discTwist n p) = twistAngle p := by
  simp [twistAngle, twistHeight]

@[simp] theorem discTwist_zero (p : ℂ × ℝ) : discTwist 0 p = p := by
  simp [discTwist]

/-- Twists compose by adding their numbers of turns. -/
theorem discTwist_discTwist (m n : ℤ) (p : ℂ × ℝ) :
    discTwist m (discTwist n p) = discTwist (m + n) p := by
  refine Prod.ext ?_ rfl
  show (Circle.exp (m * twistAngle (discTwist n p)) : ℂ) * (Circle.exp (n * twistAngle p) * p.1) = _
  rw [twistAngle_discTwist, ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, ← add_mul,
    ← Int.cast_add]
  rfl

/-- The points of the axis do not move. -/
theorem discTwist_of_fst_eq_zero (n : ℤ) {p : ℂ × ℝ} (hp : p.1 = 0) : discTwist n p = p :=
  Prod.ext (by simp [discTwist, hp]) rfl

/-- Only the points strictly between the bottom disc and the height of the full turn move. -/
theorem discTwist_eq_self (n : ℤ) {p : ℂ × ℝ} (hp : p.2 ≤ 0 ∨ twistHeight p.1 ≤ p.2) :
    discTwist n p = p := by
  have h : Circle.exp (n * twistAngle p) = 1 := by
    rcases le_or_gt 1 ‖p.1‖ with hw | hw
    · simp [twistAngle_of_one_le_norm hw]
    rcases hp with hp | hp
    · simp [twistAngle_of_nonpos hp]
    · rw [twistAngle_of_twistHeight_le hw hp, Circle.exp_int_mul_two_pi]
  exact Prod.ext (by simp [discTwist, h]) rfl

/-- The points outside the cylinder do not move. -/
theorem discTwist_of_notMem (n : ℤ) {p : ℂ × ℝ} (hp : p ∉ twistCylinder) : discTwist n p = p := by
  refine discTwist_eq_self n ?_
  by_contra! h
  have hw : ‖p.1‖ < 1 := by
    by_contra! hw
    rw [twistHeight_eq_zero hw] at h
    exact h.1.not_gt h.2
  exact hp ⟨mem_closedBall_zero_iff.2 hw.le, h.1.le, h.2.le.trans (Real.smoothTransition.le_one _)⟩

/-- The twist preserves the cylinder. -/
theorem discTwist_mem_twistCylinder_iff (n : ℤ) {p : ℂ × ℝ} :
    discTwist n p ∈ twistCylinder ↔ p ∈ twistCylinder := by
  simp [twistCylinder]

/-- The twist preserves the circle of its discontinuities. -/
theorem discTwist_mem_twistCircle_iff (n : ℤ) {p : ℂ × ℝ} :
    discTwist n p ∈ twistCircle ↔ p ∈ twistCircle := by
  simp [twistCircle]

/-- The twist is smooth off the circle. -/
theorem contDiffAt_discTwist (n : ℤ) {p : ℂ × ℝ} (hp : p ∉ twistCircle) :
    ContDiffAt ℝ ∞ (discTwist n) p := by
  rcases lt_or_ge ‖p.1‖ 1 with hw | hw
  · have he : ContDiffAt ℝ ∞ (fun q => (Circle.exp (n * twistAngle q) : ℂ)) p := by
      simp only [Circle.coe_exp]
      exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp p
        (contDiffAt_const.mul (contDiffAt_twistAngle hw))).mul contDiffAt_const).cexp
    exact (he.mul contDiffAt_fst).prodMk contDiffAt_snd
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    have hev : ∀ᶠ q : ℂ × ℝ in 𝓝 p, 1 ≤ ‖q.1‖ ∨ twistHeight q.1 < |q.2| := by
      rcases hw.eq_or_lt with h | h
      · have h0 : 0 < |p.2| := abs_pos.2 fun h0 => hp ⟨h.symm, h0⟩
        have hh : Continuous fun q : ℂ × ℝ => twistHeight q.1 :=
          contDiff_twistHeight.continuous.comp continuous_fst
        filter_upwards [hh.continuousAt.eventually_lt
          (continuous_abs.comp continuous_snd).continuousAt
          (by simpa [twistHeight_eq_zero hw] using h0)] with q hq using .inr hq
      · filter_upwards [(continuous_norm.comp continuous_fst).continuousAt.eventually_const_lt
          h] with q hq using .inl (le_of_lt hq)
    filter_upwards [hev] with q hq
    refine discTwist_eq_self n ?_
    rcases hq with hq | hq
    · rw [twistHeight_eq_zero hq]
      exact le_total _ _
    · exact (le_total q.2 0).imp_right fun h => (abs_of_nonneg h ▸ hq).le

end FurtherProofs.HaydenSundberg

end
