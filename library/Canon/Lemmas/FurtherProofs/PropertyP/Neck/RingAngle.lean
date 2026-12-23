/-
An angle on a double torus which grows along the loops of one of the tori.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.CircleMap

/-!
# Angles on the two tori

On the upper torus there is an angle which grows by given amounts along the two loops and vanishes
about the hole.  In the coordinates of the lower torus it is a function with support near the hole,
which is extended such that it changes its sign along one of the loops.

## Main definitions

* `FurtherProofs.PropertyP.upperAngle a b`: the angle on the upper torus.
* `FurtherProofs.PropertyP.ringAngle a b`: its continuation to the lower torus.

## Main results

* `FurtherProofs.PropertyP.ringAngle_ringInversion`: they agree on the ring.
* `FurtherProofs.PropertyP.contDiffOn_ringAngle`: the continuation is smooth.
-/

open scoped ContDiff Topology
open Set Complex

noncomputable section

namespace FurtherProofs.PropertyP

variable {a b : ℝ} {z : ℂ}

variable (a b) in
/-- An angle which grows by `a` and `b` along the loops of a torus and vanishes about the hole. -/
def upperAngle (z : ℂ) : ℝ := a * turns z.re + b * turns z.im

theorem contDiff_upperAngle : ContDiff ℝ ∞ (upperAngle a b) :=
  (contDiff_const.mul (contDiff_turns.comp reCLM.contDiff)).add
    (contDiff_const.mul (contDiff_turns.comp imCLM.contDiff))

theorem upperAngle_add_one : upperAngle a b (z + 1) = upperAngle a b z + a := by
  have h := turns_add_int z.re 1
  rw [Int.cast_one] at h
  simp only [upperAngle, add_re, one_re, add_im, one_im, add_zero, h]
  ring

theorem upperAngle_add_I : upperAngle a b (z + I) = upperAngle a b z + b := by
  have h := turns_add_int z.im 1
  rw [Int.cast_one] at h
  simp only [upperAngle, add_re, I_re, add_im, I_im, add_zero, h]
  ring

theorem upperAngle_eq_zero (hz : max |z.re| |z.im| ≤ 3 / 8) : upperAngle a b z = 0 := by
  rw [upperAngle, turns_eq_zero ((le_max_left _ _).trans hz),
    turns_eq_zero ((le_max_right _ _).trans hz), mul_zero, mul_zero, add_zero]

/-- Off a neighbourhood of the hole of the lower torus the angle vanishes. -/
theorem upperAngle_ringInversion_eq_zero (hz : 1 / 4 ≤ max |z.re| |z.im|) :
    upperAngle a b (ringInversion z) = 0 := by
  refine upperAngle_eq_zero ?_
  have h1 := sq_max_le_normSq z
  have h2 : 0 < normSq z := by nlinarith
  rw [max_ringInversion, inv_mul_le_iff₀ (by positivity)]
  nlinarith

theorem contDiffAt_ringInversion (hz : z ≠ 0) : ContDiffAt ℝ ∞ ringInversion z := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ => 16 * normSq z := by
    simp only [normSq_eq_norm_sq]
    exact contDiff_const.mul (contDiff_norm_sq ℝ)
  exact (h1.contDiffAt.inv (mul_ne_zero (by norm_num) (normSq_pos.2 hz).ne')).smul contDiffAt_id

variable (a b) in
/-- The angle `upperAngle a b` in the coordinates of the other torus. -/
def ringAngle (z : ℂ) : ℝ :=
  (-1) ^ round z.im * upperAngle a b (ringInversion (z - ⟨round z.re, round z.im⟩))

theorem ringAngle_eq {m n : ℤ} (hm : |z.re - m| < 1 / 2) (hn : |z.im - n| < 1 / 2) :
    ringAngle a b z = (-1) ^ n * upperAngle a b (ringInversion (z - ⟨m, n⟩)) := by
  have key : ∀ {r : ℝ} {m : ℤ}, |r - m| < 1 / 2 → round r = m := fun {r m} h => by
    have h1 := abs_lt.1 h
    rw [← sub_eq_zero, ← round_sub_intCast, round_eq_zero_iff]
    exact ⟨by linarith, by linarith⟩
  rw [ringAngle, key hm, key hn]

theorem ringAngle_add_one : ringAngle a b (z + 1) = ringAngle a b z := by
  have h : z + 1 - ⟨(round z.re + 1 : ℤ), round z.im⟩ = z - ⟨round z.re, round z.im⟩ := by
    simp [Complex.ext_iff]
  rw [ringAngle, add_re, one_re, add_im, one_im, add_zero, round_add_one, h, ringAngle]

theorem ringAngle_add_I : ringAngle a b (z + I) = -ringAngle a b z := by
  have h : z + I - ⟨round z.re, (round z.im + 1 : ℤ)⟩ = z - ⟨round z.re, round z.im⟩ := by
    simp [Complex.ext_iff]
  rw [ringAngle, add_re, I_re, add_im, I_im, add_zero, round_add_one, h, ringAngle,
    zpow_add_one₀ (by norm_num)]
  ring

/-- **The angles agree on the ring.** -/
theorem ringAngle_ringInversion (hz : z ∈ gluingRing) :
    ringAngle a b (ringInversion z) = upperAngle a b z := by
  have h := max_lt_iff.1 (max_lt_of_mem_gluingRing (ringInversion_mem hz))
  rw [ringAngle_eq (m := 0) (n := 0) (by simpa using h.1) (by simpa using h.2)]
  have h1 : (⟨(0 : ℤ), (0 : ℤ)⟩ : ℂ) = 0 := by simp [Complex.ext_iff]
  rw [h1, sub_zero, ringInversion_ringInversion hz, zpow_zero, one_mul]

/-- **The continuation is smooth.** -/
theorem contDiffOn_ringAngle : ContDiffOn ℝ ∞ (ringAngle a b) holedPlane := by
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  have hc : ∀ r : ℝ, Continuous fun y : ℂ => |y.re - r| := fun r => by fun_prop
  have hc' : ∀ r : ℝ, Continuous fun y : ℂ => |y.im - r| := fun r => by fun_prop
  by_cases h : ∃ m n : ℤ, |z.re - m| < 1 / 2 ∧ |z.im - n| < 1 / 2
  · obtain ⟨m, n, hm, hn⟩ := h
    have h1 : z - ⟨m, n⟩ ≠ 0 := fun h0 => by
      have h2 := hz m n
      have h3 := congrArg Complex.re h0
      have h4 := congrArg Complex.im h0
      simp only [sub_re, sub_im, zero_re, zero_im] at h3 h4
      rw [h3, h4, abs_zero] at h2
      norm_num at h2
    have h2 : ContDiffAt ℝ ∞ (fun y => (-1) ^ n * upperAngle a b (ringInversion (y - ⟨m, n⟩))) z :=
      contDiffAt_const.mul (contDiff_upperAngle.contDiffAt.comp z
        ((contDiffAt_ringInversion h1).comp z (contDiffAt_id.sub contDiffAt_const)))
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (hc m) continuous_const).mem_nhds hm,
      (isOpen_lt (hc' n) continuous_const).mem_nhds hn] with y hy hy'
    exact ringAngle_eq hy hy'
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (hc z.re) continuous_const).mem_nhds
      (show |z.re - z.re| < 1 / 4 by norm_num), (isOpen_lt (hc' z.im) continuous_const).mem_nhds
      (show |z.im - z.im| < 1 / 4 by norm_num)] with y hy hy'
    rw [ringAngle, upperAngle_ringInversion_eq_zero, mul_zero]
    by_contra h1
    obtain ⟨h2, h3⟩ := max_lt_iff.1 (not_le.1 h1)
    refine h ⟨round y.re, round y.im, ?_, ?_⟩
    · have h4 := abs_sub_le z.re y.re (round y.re)
      rw [abs_sub_comm z.re y.re] at h4
      exact h4.trans_lt (by linarith [show |y.re - round y.re| < 1 / 4 from h2,
        show |y.re - z.re| < 1 / 4 from hy])
    · have h4 := abs_sub_le z.im y.im (round y.im)
      rw [abs_sub_comm z.im y.im] at h4
      exact h4.trans_lt (by linarith [show |y.im - round y.im| < 1 / 4 from h3,
        show |y.im - z.im| < 1 / 4 from hy'])

end FurtherProofs.PropertyP
