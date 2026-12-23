/-
The distance to the axis of the branch set of a pretzel cover, seen from the pole.
-/
import Canon.Lemmas.Knot.PretzelCover.StrandParam
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The radius of the branch set under stereographic projection

Projected from `(0, 0, 0, 1)`, the point of the branch set at `(s, a)` has distance
`stereoRadius s a` from the vertical axis and height `stereoHeight s a`.  When `σ` is small the
distance is strictly increasing along every strand.

## Main results

* `Knot.PretzelCover.exists_forall_deriv_radiusAlong_pos`
-/

open Real Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Knot.PretzelCover

/-- The distance to the axis of the projection of the point at `(s, a)`. -/
def stereoRadius (s a : ℝ) : ℝ := √(1 - s ^ 2) * √(1 - a ^ 2 / 4) / (1 - √(1 + 3 * s ^ 2) * a / 2)

/-- The height of the projection of the point at `(s, a)`. -/
def stereoHeight (s a : ℝ) : ℝ := s * √(1 - a ^ 2) / (1 - √(1 + 3 * s ^ 2) * a / 2)

/-- The distance to the axis along a strand with `p` half twists. -/
def radiusAlong (σ : ℝ) (p : ℤ) (a : ℝ) : ℝ := stereoRadius (σ * halfHeight p a) a

theorem stereoDenom_pos {s a : ℝ} (hs : s ^ 2 < 1) (ha : |a| ≤ 1) :
    0 < 1 - √(1 + 3 * s ^ 2) * a / 2 := by
  have h : √(1 + 3 * s ^ 2) < 2 := by
    rw [sqrt_lt' two_pos]
    linarith
  have : √(1 + 3 * s ^ 2) * a ≤ √(1 + 3 * s ^ 2) * 1 :=
    mul_le_mul_of_nonneg_left ((le_abs_self a).trans ha) (sqrt_nonneg _)
  linarith

theorem stereoRadius_pos {s a : ℝ} (hs : s ^ 2 < 1) (ha : |a| ≤ 1) : 0 < stereoRadius s a := by
  have : a ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one a).2 ha
  exact div_pos (mul_pos (sqrt_pos.2 (by linarith)) (sqrt_pos.2 (by linarith)))
    (stereoDenom_pos hs ha)

theorem stereoRadius_neg (s a : ℝ) : stereoRadius (-s) a = stereoRadius s a := by
  simp [stereoRadius]

theorem contDiffAt_stereoRadius {s a : ℝ} (hs : s ^ 2 < 1) (ha : |a| ≤ 1) :
    ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => stereoRadius x.1 x.2) (s, a) := by
  have : a ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one a).2 ha
  have h3 : (0 : ℝ) < 1 + 3 * s ^ 2 := by positivity
  exact ((((contDiffAt_const.sub (contDiffAt_fst.pow 2)).sqrt (by simp only; linarith)).mul
    ((contDiffAt_const.sub ((contDiffAt_snd.pow 2).div_const 4)).sqrt
      (by simp only; linarith))).div
    (contDiffAt_const.sub ((((contDiffAt_const.add (contDiffAt_const.mul
      (contDiffAt_fst.pow 2))).sqrt (by simp only; linarith)).mul contDiffAt_snd).div_const 2))
    (stereoDenom_pos hs ha).ne')

theorem sq_mul_halfHeight_lt {σ : ℝ} (hσ : |σ| ≤ 1) (p : ℤ) (a : ℝ) :
    (σ * halfHeight p a) ^ 2 < 1 := by
  rw [sq_lt_one_iff_abs_lt_one, abs_mul]
  have := mul_le_mul hσ (abs_halfHeight_le p a) (abs_nonneg _) zero_le_one
  linarith

theorem contDiffAt_radiusAlong {σ a : ℝ} (hσ : |σ| ≤ 1) (p : ℤ) (ha : |a| ≤ 1) :
    ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => radiusAlong x.1 p x.2) (σ, a) := by
  have h : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => (x.1 * halfHeight p x.2, x.2)) (σ, a) :=
    (contDiffAt_fst.mul ((contDiff_halfHeight p).contDiffAt.comp (σ, a) contDiffAt_snd)).prodMk
      contDiffAt_snd
  exact ContDiffAt.comp (g := fun x : ℝ × ℝ => stereoRadius x.1 x.2) (σ, a)
    (contDiffAt_stereoRadius (sq_mul_halfHeight_lt hσ p a) ha) h

theorem deriv_stereoRadius_zero_pos {a : ℝ} (ha : |a| ≤ 1) :
    0 < deriv (fun x => stereoRadius 0 x) a := by
  have hq : 0 < 1 - a ^ 2 / 4 := by linarith [(sq_le_one_iff_abs_le_one a).2 ha]
  have hd : 0 < 1 - a / 2 := by linarith [(le_abs_self a).trans ha]
  have he : (fun x => stereoRadius 0 x) = fun x : ℝ => √(1 - x ^ 2 / 4) / (1 - x / 2) := by
    funext x
    simp [stereoRadius]
  have h : HasDerivAt (fun x : ℝ => √(1 - x ^ 2 / 4) / (1 - x / 2)) _ a :=
    ((((hasDerivAt_id a).pow 2).div_const 4).const_sub 1).sqrt hq.ne' |>.div
      (((hasDerivAt_id a).div_const 2).const_sub 1) hd.ne'
  rw [he, h.deriv]
  refine div_pos ?_ (pow_pos hd 2)
  simp only [id, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
  have hs : 0 < √(1 - a ^ 2 / 4) := sqrt_pos.2 hq
  have key : -(2 * a / 4) / (2 * √(1 - a ^ 2 / 4)) * (1 - a / 2) -
      √(1 - a ^ 2 / 4) * -(1 / 2) = (1 - a / 2) / (2 * √(1 - a ^ 2 / 4)) := by
    have hr := sq_sqrt hq.le
    generalize √(1 - a ^ 2 / 4) = r at hs hr ⊢
    field_simp
    linear_combination 8 * hr
  rw [key]
  positivity

/-- For small `σ` the distance to the axis grows along every strand. -/
theorem exists_forall_deriv_radiusAlong_pos (p : Fin 3 → ℤ) : ∃ σ₀ : ℝ, 0 < σ₀ ∧ σ₀ ≤ 1 ∧
    ∀ σ : ℝ, |σ| ≤ σ₀ → ∀ i a, |a| ≤ 1 → 0 < deriv (radiusAlong σ (p i)) a := by
  have hslice : ∀ (σ a : ℝ) (i : Fin 3), |σ| ≤ 1 → |a| ≤ 1 → deriv (radiusAlong σ (p i)) a =
      fderiv ℝ (fun x : ℝ × ℝ => radiusAlong x.1 (p i) x.2) (σ, a) (0, 1) := fun σ a i hσ ha =>
    (((contDiffAt_radiusAlong hσ (p i) ha).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt a
      (HasDerivAt.prodMk (hasDerivAt_const a σ) (hasDerivAt_id a))).deriv
  have key : ∀ i, ∀ᶠ σ in 𝓝 (0 : ℝ), ∀ a ∈ Icc (-1 : ℝ) 1,
      0 < fderiv ℝ (fun x : ℝ × ℝ => radiusAlong x.1 (p i) x.2) (σ, a) (0, 1) := fun i =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun a ha => by
      have ha' : |a| ≤ 1 := abs_le.2 ha
      refine continuousAt_const.eventually_lt ?_ ?_
      · exact (((contDiffAt_radiusAlong (by simp) (p i) ha').fderiv_right (m := 0)
          (by simp)).continuousAt).clm_apply continuousAt_const
      · rw [← hslice 0 a i (by simp) ha']
        have : radiusAlong 0 (p i) = fun x => stereoRadius 0 x := funext fun x => by
          simp [radiusAlong]
        rw [this]
        exact deriv_stereoRadius_zero_pos ha'
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 key)
  refine ⟨min (r / 2) 1, lt_min (by linarith) one_pos, min_le_right _ _, fun σ hσ i a ha => ?_⟩
  rw [hslice σ a i (hσ.trans (min_le_right _ _)) ha]
  exact hball (by
    rw [dist_zero_right, norm_eq_abs]
    linarith [hσ.trans (min_le_left _ _)]) i a (abs_le.1 ha)

end Knot.PretzelCover
