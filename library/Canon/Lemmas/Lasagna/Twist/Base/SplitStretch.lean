/-
The stretch of a shell onto the ball outside a smaller ball about an inner point.
-/
import Canon.Lemmas.Lasagna.Twist.Base.SphereShift

/-!
# The shell seen from an inner point

For `‖c‖ ≤ 1/2` the segments from the sphere of radius `1/4` about `c` to the unit sphere are
the images of the radii between `1/2` and `1`, stretched affinely.  The map is smooth with a
smooth left inverse outside the radius `9/20`.

## Main results

* `Lasagna.stretchFrom`: the map.
* `Lasagna.injective_mfderiv_stretchFrom`: it is an immersion there.
* `Lasagna.tangentMap_stretchFrom_radial`: it keeps the radial direction.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Metric Set Filter

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {c : E4}

theorem norm_lt_one_of_le_half (hc : ‖c‖ ≤ 1 / 2) : ‖c‖ < 1 := by linarith

theorem half_le_reach (hc : ‖c‖ ≤ 1 / 2) {p : E4} (hp : ‖p‖ = 1) : 1 / 2 ≤ reach c p := by
  have h := norm_add_le c (reach c p • p)
  rw [norm_add_reach_smul (norm_lt_one_of_le_half hc) hp, norm_smul, hp, mul_one,
    Real.norm_of_nonneg (reach_pos (norm_lt_one_of_le_half hc) p).le] at h
  linarith

theorem reach_le (hc : ‖c‖ ≤ 1 / 2) {p : E4} (hp : ‖p‖ = 1) : reach c p ≤ 3 / 2 := by
  have h := norm_sub_le (c + reach c p • p) c
  rw [norm_add_reach_smul (norm_lt_one_of_le_half hc) hp, add_sub_cancel_left, norm_smul, hp,
    mul_one, Real.norm_of_nonneg (reach_pos (norm_lt_one_of_le_half hc) p).le] at h
  linarith

theorem inner_add_reach_smul_pos (hc : ‖c‖ < 1) {p : E4} (hp : ‖p‖ = 1) :
    0 < ⟪p, c + reach c p • p⟫ := by
  have hpos : 0 < 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hp, real_inner_comm,
    reach]
  have : 0 < Real.sqrt (⟪c, p⟫ ^ 2 + (1 - ‖c‖ ^ 2)) :=
    Real.sqrt_pos.2 (by nlinarith [sq_nonneg ⟪c, p⟫])
  linarith

/-- The points `c + t • p` with `t` up to the reach lie in the ball. -/
theorem norm_add_smul_le (hc : ‖c‖ < 1) {p : E4} (hp : ‖p‖ = 1) {t : ℝ} (h0 : 0 ≤ t)
    (ht : t ≤ reach c p) : ‖c + t • p‖ ≤ 1 := by
  have hR := reach_pos hc p
  have hconv := (convex_closedBall (0 : E4) 1) (mem_closedBall_zero_iff.2 hc.le)
    (mem_closedBall_zero_iff.2 (norm_add_reach_smul hc hp).le)
    (a := 1 - t / reach c p) (b := t / reach c p)
    (by rw [sub_nonneg, div_le_one hR]; exact ht) (by positivity) (by ring)
  rwa [mem_closedBall_zero_iff, smul_add, smul_smul, div_mul_cancel₀ _ hR.ne', ← add_assoc,
    ← add_smul, sub_add_cancel, one_smul] at hconv

/-- A point of the ball on a ray from `c` is at most at the reach. -/
theorem le_reach (hc : ‖c‖ < 1) {p : E4} (hp : ‖p‖ = 1) {t : ℝ} (ht : ‖c + t • p‖ ≤ 1) :
    t ≤ reach c p := by
  by_contra h
  have hR := reach_pos hc p
  have hlt : reach c p < t := not_le.1 h
  have ht0 : 0 < t := hR.trans hlt
  have hs : reach c p / t < 1 := (div_lt_one ht0).2 hlt
  have hs0 : 0 < reach c p / t := div_pos hR ht0
  have e : c + reach c p • p = (1 - reach c p / t) • c + (reach c p / t) • (c + t • p) := by
    rw [smul_add, smul_smul, div_mul_cancel₀ _ ht0.ne', ← add_assoc, ← add_smul, sub_add_cancel,
      one_smul]
  have hn := norm_add_le ((1 - reach c p / t) • c) ((reach c p / t) • (c + t • p))
  rw [← e, norm_add_reach_smul hc hp, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
    Real.norm_of_nonneg hs0.le] at hn
  nlinarith [mul_lt_mul_of_pos_left hc (show 0 < 1 - reach c p / t by linarith)]

/-- The segments from the small sphere about `c` to the unit sphere as images of radii. -/
def stretchFrom (c x : E4) : E4 :=
  c + (1 / 4 + (2 * ‖x‖ - 1) * (reach c (‖x‖⁻¹ • x) - 1 / 4)) • ‖x‖⁻¹ • x

theorem stretchFrom_smul (c : E4) {ρ : ℝ} (hρ : 0 < ρ) {p : E4} (hp : ‖p‖ = 1) :
    stretchFrom c (ρ • p) = c + (1 / 4 + (2 * ρ - 1) * (reach c p - 1 / 4)) • p := by
  rw [stretchFrom, inv_norm_smul_smul hp hρ, norm_smul, hp, mul_one, Real.norm_of_nonneg hρ.le]

theorem stretchFrom_half_smul (c : E4) {p : E4} (hp : ‖p‖ = 1) :
    stretchFrom c ((1 / 2 : ℝ) • p) = c + (1 / 4 : ℝ) • p := by
  rw [stretchFrom_smul c (by norm_num) hp]
  norm_num

theorem stretchFrom_of_norm_eq_one (c : E4) {p : E4} (hp : ‖p‖ = 1) :
    stretchFrom c p = c + reach c p • p := by
  have h := stretchFrom_smul c one_pos hp
  rw [one_smul] at h
  rw [h]
  congr 2
  ring

theorem contDiffAt_reach (hc : ‖c‖ < 1) (p : E4) : ContDiffAt ℝ ∞ (reach c) p := by
  have hin : ContDiff ℝ ∞ fun x : E4 => ⟪c, x⟫ := contDiff_const.inner ℝ contDiff_id
  have h : ContDiff ℝ ∞ fun x : E4 => reach c x :=
    hin.neg.add (((hin.pow 2).add contDiff_const).sqrt fun x => by
      nlinarith [norm_nonneg c, sq_nonneg ⟪c, x⟫])
  exact h.contDiffAt

theorem contDiffAt_stretchFrom (hc : ‖c‖ < 1) {x : E4} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (stretchFrom c) x := by
  have hu : ContDiffAt ℝ ∞ (fun x : E4 => ‖x‖⁻¹ • x) x :=
    ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).smul contDiffAt_id
  have hR : ContDiffAt ℝ ∞ (fun x : E4 => reach c (‖x‖⁻¹ • x)) x :=
    (contDiffAt_reach hc _).comp x hu
  have hg : ContDiffAt ℝ ∞
      (fun x : E4 => 1 / 4 + (2 * ‖x‖ - 1) * (reach c (‖x‖⁻¹ • x) - 1 / 4)) x :=
    contDiffAt_const.add (((contDiffAt_const.mul (contDiffAt_norm ℝ hx)).sub contDiffAt_const).mul
      (hR.sub contDiffAt_const))
  exact contDiffAt_const.add (hg.smul hu)

/-- The left inverse of `stretchFrom c`. -/
def shrinkTo (c y : E4) : E4 :=
  ((1 + (‖y - c‖ - 1 / 4) / (reach c (‖y - c‖⁻¹ • (y - c)) - 1 / 4)) / 2) •
    ‖y - c‖⁻¹ • (y - c)

/-- The height of the image of a point far from the origin is positive. -/
theorem stretchFrom_height_pos (hc : ‖c‖ ≤ 1 / 2) {x : E4} (hx : 9 / 20 < ‖x‖) :
    0 < 1 / 4 + (2 * ‖x‖ - 1) * (reach c (‖x‖⁻¹ • x) - 1 / 4) := by
  have hp : ‖‖x‖⁻¹ • x‖ = 1 := norm_inv_norm_smul (norm_pos_iff.1 (by linarith))
  nlinarith [half_le_reach hc hp, reach_le hc hp]

theorem shrinkTo_stretchFrom (hc : ‖c‖ ≤ 1 / 2) {x : E4} (hx : 9 / 20 < ‖x‖) :
    shrinkTo c (stretchFrom c x) = x := by
  have hx0 : x ≠ 0 := norm_pos_iff.1 (by linarith)
  have hp : ‖‖x‖⁻¹ • x‖ = 1 := norm_inv_norm_smul hx0
  have hg := stretchFrom_height_pos hc hx
  set g : ℝ := 1 / 4 + (2 * ‖x‖ - 1) * (reach c (‖x‖⁻¹ • x) - 1 / 4)
  have e : stretchFrom c x - c = g • ‖x‖⁻¹ • x := by simp [stretchFrom, g]
  rw [shrinkTo, e, inv_norm_smul_smul hp hg, norm_smul, hp, mul_one, Real.norm_of_nonneg hg.le]
  have hR : reach c (‖x‖⁻¹ • x) - 1 / 4 ≠ 0 := by linarith [half_le_reach hc hp]
  have e2 : (1 + (g - 1 / 4) / (reach c (‖x‖⁻¹ • x) - 1 / 4)) / 2 = ‖x‖ := by
    simp only [g]
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hR]
    ring
  rw [e2, smul_inv_smul₀ (norm_ne_zero_iff.2 hx0)]

theorem isOpen_stretchDomain : IsOpen {x : E4 | 9 / 20 < ‖x‖} :=
  isOpen_lt continuous_const continuous_norm

theorem injOn_stretchFrom (hc : ‖c‖ ≤ 1 / 2) : InjOn (stretchFrom c) {x : E4 | 9 / 20 < ‖x‖} :=
  fun x hx y hy h => by
    rw [← shrinkTo_stretchFrom hc hx, h, shrinkTo_stretchFrom hc hy]

/-- **The stretch is an immersion.** -/
theorem injective_mfderiv_stretchFrom (hc : ‖c‖ ≤ 1 / 2) {x : E4} (hx : 9 / 20 < ‖x‖) :
    Function.Injective (mfderiv (𝓡 4) (𝓡 4) (stretchFrom c) x) := by
  have hc1 := norm_lt_one_of_le_half hc
  have hx0 : x ≠ 0 := norm_pos_iff.1 (by linarith)
  have hp : ‖‖x‖⁻¹ • x‖ = 1 := norm_inv_norm_smul hx0
  have hd : stretchFrom c x - c ≠ 0 := by
    intro h
    rw [stretchFrom, add_sub_cancel_left, smul_eq_zero] at h
    rcases h with h | h
    · exact (stretchFrom_height_pos hc hx).ne' h
    · rw [h, norm_zero] at hp
      exact zero_ne_one hp
  have hs : ContDiffAt ℝ ∞ (shrinkTo c) (stretchFrom c x) := by
    have hsub : ContDiffAt ℝ ∞ (fun y : E4 => y - c) (stretchFrom c x) :=
      contDiffAt_id.sub contDiffAt_const
    have hu : ContDiffAt ℝ ∞ (fun y : E4 => ‖y - c‖⁻¹ • (y - c)) (stretchFrom c x) :=
      ((hsub.norm ℝ hd).inv (norm_ne_zero_iff.2 hd)).smul hsub
    have hR : ContDiffAt ℝ ∞ (fun y : E4 => reach c (‖y - c‖⁻¹ • (y - c))) (stretchFrom c x) :=
      (contDiffAt_reach hc1 _).comp _ hu
    have hden : reach c (‖stretchFrom c x - c‖⁻¹ • (stretchFrom c x - c)) - 1 / 4 ≠ 0 := by
      linarith [half_le_reach hc (norm_inv_norm_smul hd)]
    exact ((contDiffAt_const.add (((hsub.norm ℝ hd).sub contDiffAt_const).div
      (hR.sub contDiffAt_const) hden)).div_const 2).smul hu
  have hcomp : (shrinkTo c ∘ stretchFrom c) =ᶠ[𝓝 x] id :=
    Filter.eventually_of_mem (isOpen_stretchDomain.mem_nhds hx) fun y hy =>
      shrinkTo_stretchFrom hc hy
  have h1 := (hs.differentiableAt (by simp)).hasFDerivAt.comp x
    ((contDiffAt_stretchFrom hc1 hx0).differentiableAt (by simp)).hasFDerivAt
  have h2 := h1.unique ((hasFDerivAt_id x).congr_of_eventuallyEq hcomp)
  rw [mfderiv_eq_fderiv]
  intro u v huv
  have hu := congrArg (fderiv ℝ (shrinkTo c) (stretchFrom c x)) huv
  have e := fun w => DFunLike.congr_fun h2 w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id_eq] at e
  exact (e u).symm.trans (hu.trans (e v))

/-- **The stretch keeps the radial direction.** -/
theorem tangentMap_stretchFrom_radial (hc : ‖c‖ < 1) {ρ : ℝ} (hρ : 0 < ρ) {p : E4} (hp : ‖p‖ = 1) :
    tangentMap (𝓡 4) (𝓡 4) (stretchFrom c) (⟨ρ • p, p⟩ : TangentBundle (𝓡 4) E4) =
      ⟨stretchFrom c (ρ • p), (2 * (reach c p - 1 / 4)) • p⟩ := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv (𝓡 4) (𝓡 4) (stretchFrom c) (ρ • p) p = (2 * (reach c p - 1 / 4)) • p
  have hx : ρ • p ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_smul, hp, mul_one, norm_ne_zero_iff]
    exact hρ.ne'
  have hd := ((contDiffAt_stretchFrom hc hx).differentiableAt (by simp)).hasFDerivAt
  have h0 : HasDerivAt (fun s : ℝ => s • p) p ρ := by
    simpa using (hasDerivAt_id ρ).smul_const p
  have h1 := hd.comp_hasDerivAt ρ h0
  have h2 : HasDerivAt (fun s : ℝ => stretchFrom c (s • p))
      ((2 * (reach c p - 1 / 4)) • p) ρ := by
    have h := ((((((hasDerivAt_id ρ).const_mul 2).sub_const 1).mul_const
      (reach c p - 1 / 4)).const_add (1 / 4)).smul_const p).const_add c
    simp only [mul_one, id_eq] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hρ] with s hs
    rw [stretchFrom_smul c hs hp]
  rw [mfderiv_eq_fderiv]
  exact h1.unique h2

end Lasagna

end
