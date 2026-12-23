/-
The angle of a map to the circle from minus one, and its square cut off near one.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.SquareRootDouble.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Folding a map to the circle

A smooth map `E` of a manifold to the circle has an angle `arg (-E)` from `-1`, smooth where `E` is
not `1`.  If `0 < r < π` and the values at which the angle is `r` or `-r` are regular, then the
region where the angle is at most `r` is the region `0 ≤ f` of a smooth function `f` with regular
value `0`, which on the region is `r² - arg (-E)²`.

## Main definitions and results

* `FurtherProofs.PropertyP.IsFold`
* `FurtherProofs.PropertyP.IsFold.regularZero`
-/

noncomputable section

open Set Filter Topology Complex
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.PropertyP

/-- The square of the angle from `-1`, cut off near `1`. -/
def squaredAngle (r : ℝ) (z : ℂ) : ℝ :=
  arg (-z) ^ 2 + Real.smoothTransition ((2 * (Real.cos r - 1) + 4 * z.re) / (Real.cos r + 1)) *
    (Real.pi ^ 2 - arg (-z) ^ 2)

variable {r : ℝ} {z : ℂ}

/-- The real part of a unit number in terms of its angle from `-1`. -/
theorem cos_arg_neg (hz : ‖z‖ = 1) : Real.cos (arg (-z)) = -z.re := by
  rw [cos_arg (neg_ne_zero.2 (norm_pos_iff.1 (hz ▸ one_pos)))]
  simp [hz]

/-- The imaginary part of a unit number in terms of its angle from `-1`. -/
theorem sin_arg_neg (hz : ‖z‖ = 1) : Real.sin (arg (-z)) = -z.im := by
  rw [sin_arg]
  simp [hz]

/-- The angle from `-1` is at most `r` where the real part tells. -/
theorem abs_arg_neg_le_iff (hr : r ∈ Icc 0 Real.pi) (hz : ‖z‖ = 1) :
    |arg (-z)| ≤ r ↔ Real.cos r ≤ -z.re := by
  rw [← cos_arg_neg hz, ← Real.cos_abs (arg (-z)),
    Real.strictAntiOn_cos.le_iff_ge hr ⟨abs_nonneg _, abs_arg_le_pi _⟩]

/-- The negative of a unit number other than `1` is in the slit plane. -/
theorem neg_mem_slitPlane (hz : ‖z‖ = 1) (h1 : z ≠ 1) : -z ∈ slitPlane := by
  rw [mem_slitPlane_iff, neg_re, neg_im, neg_ne_zero, or_iff_not_imp_right, not_not]
  refine fun him => neg_pos.2 (lt_of_not_ge fun hre => h1 ?_)
  have h2 : (z.re : ℂ) = z := ext rfl him.symm
  rw [← h2, norm_real, Real.norm_of_nonneg hre] at hz
  rw [← h2, hz, ofReal_one]

/-- The cosine is more than `-1` inside. -/
theorem cos_add_one_pos (hr : r ∈ Ioo 0 Real.pi) : 0 < Real.cos r + 1 := by
  have := Real.cos_lt_cos_of_nonneg_of_le_pi hr.1.le le_rfl hr.2
  rw [Real.cos_pi] at this
  linarith

/-- The squared angle is smooth near the circle. -/
theorem contDiffAt_squaredAngle (hr : r ∈ Ioo 0 Real.pi) (hz : ‖z‖ = 1) :
    ContDiffAt ℝ ∞ (squaredAngle r) z := by
  have hc := cos_add_one_pos hr
  rcases eq_or_ne z 1 with rfl | h1
  · refine (contDiffAt_const (c := Real.pi ^ 2)).congr_of_eventuallyEq ?_
    have h2 : ∀ᶠ w : ℂ in 𝓝 1, (3 - Real.cos r) / 4 < w.re :=
      continuous_re.continuousAt.eventually_const_lt (by rw [one_re]; linarith)
    filter_upwards [h2] with w hw
    rw [squaredAngle, Real.smoothTransition.one_of_one_le ((one_le_div hc).2 (by linarith))]
    ring
  · have h2 : ContDiffAt ℝ ∞ (fun w : ℂ => arg (-w)) z :=
      (Manifold.contDiffAt_arg (neg_mem_slitPlane hz h1)).comp z contDiffAt_id.neg
    have h3 : ContDiffAt ℝ ∞ (fun w : ℂ => (2 * (Real.cos r - 1) + 4 * w.re) / (Real.cos r + 1))
        z := (contDiff_const.add (contDiff_const.mul reCLM.contDiff)).contDiffAt.div_const _
    exact (h2.pow 2).add ((Real.smoothTransition.contDiffAt.comp z h3).mul
      (contDiffAt_const.sub (h2.pow 2)))

/-- Where the angle is less than a little more than `r` the squared angle is not cut off. -/
theorem squaredAngle_eq (hr : r ∈ Ioo 0 Real.pi) (hz : (Real.cos r - 1) / 2 ≤ -z.re) :
    squaredAngle r z = arg (-z) ^ 2 := by
  rw [squaredAngle, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by linarith) (cos_add_one_pos hr).le), zero_mul, add_zero]

/-- The squared angle is at most `r²` where the angle is at most `r`. -/
theorem squaredAngle_le_iff (hr : r ∈ Ioo 0 Real.pi) (hz : ‖z‖ = 1) :
    squaredAngle r z ≤ r ^ 2 ↔ |arg (-z)| ≤ r := by
  refine ⟨fun h => abs_le_of_sq_le_sq ((le_add_of_nonneg_right (mul_nonneg
    (Real.smoothTransition.nonneg _) (sub_nonneg.2 ?_))).trans h) hr.1.le, fun h => ?_⟩
  · exact sq_le_sq' (neg_pi_lt_arg _).le (arg_le_pi _)
  · have h1 := (abs_arg_neg_le_iff (Ioo_subset_Icc_self hr) hz).1 h
    rw [squaredAngle_eq hr (by linarith [cos_add_one_pos hr]), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2

variable {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  {E : N → ℂ}

variable (n) in
/-- The map `E` to the circle can be folded at the angle `r` from `-1`: it is smooth, and the values
at this angle are regular. -/
structure IsFold (E : N → ℂ) (r : ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ E
  norm_eq_one : ∀ x, ‖E x‖ = 1
  mem_Ioo : r ∈ Ioo 0 Real.pi
  mfderiv_ne_zero : ∀ x, |arg (-E x)| = r → mfderiv (𝓡 n) 𝓘(ℝ, ℂ) E x ≠ 0

/-- The derivative of the angle from `-1` of a map to the circle. -/
theorem hasMFDerivAt_arg_neg {x : N} {L : TangentSpace (𝓡 n) x →L[ℝ] ℂ}
    (hL : HasMFDerivAt (𝓡 n) 𝓘(ℝ, ℂ) E x L) (hx : ‖E x‖ = 1) (h1 : E x ≠ 1) :
    HasMFDerivAt (𝓡 n) 𝓘(ℝ, ℝ) (fun y => arg (-E y)) x
      (imCLM.comp ((conj (E x) • (1 : ℂ →L[ℝ] ℂ)).comp L)) := by
  have h2 : HasFDerivAt (fun w : ℂ => log (-w)) (conj (E x) • (1 : ℂ →L[ℝ] ℂ)) (E x) := by
    refine ((hasStrictFDerivAt_log_real (neg_mem_slitPlane hx h1)).hasFDerivAt.comp (E x)
      (hasFDerivAt_id (𝕜 := ℝ) (E x)).neg).congr_fderiv ?_
    ext
    simp [← inv_eq_conj hx, inv_neg]
  exact ((imCLM.hasFDerivAt.comp (E x) h2).hasMFDerivAt.comp x hL).congr_of_eventuallyEq
    (Eventually.of_forall fun y => (log_im _).symm)

/-- The derivative of a map to the circle is tangent to the circle. -/
theorem re_conj_mul_eq_zero (h1 : ∀ y, ‖E y‖ = 1) {x : N} {L : TangentSpace (𝓡 n) x →L[ℝ] ℂ}
    (hL : HasMFDerivAt (𝓡 n) 𝓘(ℝ, ℂ) E x L) (v : TangentSpace (𝓡 n) x) :
    (conj (E x) * L v).re = 0 := by
  have h2 := ((hasStrictFDerivAt_norm_sq (E x)).hasFDerivAt.hasMFDerivAt.comp x hL).mfderiv
  rw [show (fun w : ℂ => ‖w‖ ^ 2) ∘ E = fun _ => (1 : ℝ) from funext fun y => by simp [h1],
    mfderiv_const] at h2
  have h3 : (0 : ℝ) = 2 • inner ℝ (E x) (L v) := DFunLike.congr_fun h2 v
  rw [Complex.inner, mul_comm, two_nsmul] at h3
  linarith

namespace IsFold

variable (H : IsFold n E r)
include H

/-- The values at the angle `r` are not `1`. -/
theorem ne_one {x : N} (hx : |arg (-E x)| ≤ r) : E x ≠ 1 := fun h => by
  rw [h, arg_neg_one, abs_of_pos Real.pi_pos] at hx
  exact hx.not_gt H.mem_Ioo.2

/-- Near the region the squared angle is not cut off. -/
theorem eventually_squaredAngle_eq {x : N} (hx : |arg (-E x)| ≤ r) :
    ∀ᶠ y in 𝓝 x, squaredAngle r (E y) = arg (-E y) ^ 2 := by
  have h1 := (abs_arg_neg_le_iff (Ioo_subset_Icc_self H.mem_Ioo) (H.norm_eq_one x)).1 hx
  have hc := cos_add_one_pos H.mem_Ioo
  filter_upwards [((reCLM.continuous.comp H.contMDiff.continuous).neg.continuousAt
    (x := x)).eventually_const_lt (show (Real.cos r - 1) / 2 < -(E x).re by linarith)] with y hy
  exact squaredAngle_eq H.mem_Ioo hy.le

/-- The derivative of the function that cuts out the region. -/
theorem mvfderiv_sub_squaredAngle {x : N} (hx : |arg (-E x)| ≤ r) (v : TangentSpace (𝓡 n) x) :
    mvfderiv (𝓡 n) (fun y => r ^ 2 - squaredAngle r (E y)) x v =
      -(2 * arg (-E x) * mvfderiv (𝓡 n) (fun y => arg (-E y)) x v) := by
  have hL := (H.contMDiff.mdifferentiableAt (by simp) : MDifferentiableAt _ _ _ x).hasMFDerivAt
  have hA := hasMFDerivAt_arg_neg hL (H.norm_eq_one x) (H.ne_one hx)
  have hf := (((hasDerivAt_pow 2 (arg (-E x))).const_sub (r ^ 2)).hasFDerivAt.hasMFDerivAt.comp x
    hA).congr_of_eventuallyEq (f₁ := fun y => r ^ 2 - squaredAngle r (E y)) (by
      filter_upwards [H.eventually_squaredAngle_eq hx] with y hy
      simp [hy])
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ := mfderiv (𝓡 n) 𝓘(ℝ, ℂ) E x
  have h1 : mvfderiv (𝓡 n) (fun y => arg (-E y)) x v = (conj (E x) * L v).im := by
    rw [mvfderiv, hA.mfderiv]
    rfl
  rw [h1, mvfderiv, hf.mfderiv]
  show (conj (E x) * L v).im • -((2 : ℕ) * arg (-E x) ^ (2 - 1) : ℝ) = _
  rw [smul_eq_mul, pow_one, Nat.cast_ofNat]
  ring

/-- The region where the angle is at most `r` is cut out regularly. -/
theorem regularZero : Manifold.RegularZero n fun x => r ^ 2 - squaredAngle r (E x) where
  contMDiff x := contMDiffAt_const.sub
    ((contDiffAt_squaredAngle H.mem_Ioo (H.norm_eq_one x)).contMDiffAt.comp x (H.contMDiff x))
  mvfderiv_ne_zero x hx := by
    have hle := (squaredAngle_le_iff H.mem_Ioo (H.norm_eq_one x)).1 (sub_eq_zero.1 hx).ge
    have habs : |arg (-E x)| = r := by
      rw [(H.eventually_squaredAngle_eq hle).self_of_nhds, sub_eq_zero, ← sq_abs (arg _)] at hx
      exact ((sq_eq_sq₀ H.mem_Ioo.1.le (abs_nonneg _)).1 hx).symm
    have hL := (H.contMDiff.mdifferentiableAt (by simp) : MDifferentiableAt _ _ _ x).hasMFDerivAt
    intro h0
    refine H.mfderiv_ne_zero x habs (ContinuousLinearMap.ext fun v => ?_)
    have h2 := H.mvfderiv_sub_squaredAngle hle v
    rw [h0, mvfderiv, (hasMFDerivAt_arg_neg hL (H.norm_eq_one x) (H.ne_one hle)).mfderiv] at h2
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ := mfderiv (𝓡 n) 𝓘(ℝ, ℂ) E x
    have h3 : (0 : ℝ) = -(2 * arg (-E x) * (conj (E x) * L v).im) := h2
    have harg : 2 * arg (-E x) ≠ 0 := fun h => by
      rw [show arg (-E x) = 0 by linarith, abs_zero] at habs
      exact H.mem_Ioo.1.ne habs
    have h4 : conj (E x) * L v = 0 := Complex.ext (re_conj_mul_eq_zero H.norm_eq_one hL v)
      ((mul_eq_zero.1 (neg_eq_zero.1 h3.symm)).resolve_left harg)
    exact (mul_eq_zero.1 h4).resolve_left ((map_ne_zero _).2 (norm_pos_iff.1
      (H.norm_eq_one x ▸ one_pos)))

end IsFold

end FurtherProofs.PropertyP
