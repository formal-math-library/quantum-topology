/-
Radial profiles for pushing the trace of a slice knot into the trace of the unknot.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Profiles of the pushed handle

`depth s r` is the distance from the centre of the 0-handle at which a point of radius `r` of the
core is placed: it decreases, is `2 - r` near the centre of the core and `s * (2 - r)` outside the
unit disc.  `rounding L b` corrects a distance `L ≤ 1` by the factor that carries the flat
coordinates of `ℂ²` to those of the standard tube, and does not change large distances.

## Main results

* `Kirby.ExoticTrace.exists_hasDerivAt_depth`, `Kirby.ExoticTrace.exists_hasDerivAt_rounding`:
  the derivatives have constant sign.
-/

open Set
open scoped Topology ContDiff

noncomputable section

namespace Kirby.ExoticTrace

/-- The distance from the centre at which the radius `r` of the core is placed. -/
def depth (s r : ℝ) : ℝ := (2 - r) * (1 - (1 - s) * Real.smoothTransition (2 * r - 1))

/-- A distance, corrected near the unit sphere by the height of the standard tube over `b`. -/
def rounding (L : ℝ) (b : ℂ) : ℝ :=
  L * (1 - Real.smoothTransition (3 - 2 * L) * (1 - (√(1 + ‖b‖ ^ 2))⁻¹))

variable {s : ℝ}

/-- The depth is smooth. -/
theorem contDiff_depth (s : ℝ) : ContDiff ℝ ∞ (depth s) :=
  (contDiff_const.sub contDiff_id).mul (contDiff_const.sub (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))))

/-- Near the centre of the core the depth is `2 - r`. -/
theorem depth_of_le (s : ℝ) {r : ℝ} (hr : r ≤ 1 / 2) : depth s r = 2 - r := by
  rw [depth, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- Outside the unit disc the depth is `s * (2 - r)`. -/
theorem depth_of_ge (s : ℝ) {r : ℝ} (hr : 1 ≤ r) : depth s r = s * (2 - r) := by
  rw [depth, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The depth is positive below the radius `2`. -/
theorem depth_pos (hs : 0 < s) (hs1 : s < 1) {r : ℝ} (hr : r < 2) : 0 < depth s r := by
  have h1 := Real.smoothTransition.nonneg (2 * r - 1)
  have h2 := Real.smoothTransition.le_one (2 * r - 1)
  exact mul_pos (by linarith) (by nlinarith)

/-- The depth has negative derivative below the radius `2`. -/
theorem exists_hasDerivAt_depth (hs : 0 < s) (hs1 : s < 1) {r : ℝ} (hr : r < 2) :
    ∃ c < 0, HasDerivAt (depth s) c r := by
  set σ : ℝ → ℝ := fun t => Real.smoothTransition (2 * t - 1)
  have hσm : Monotone σ := fun a b h => Real.smoothTransition.monotone (by linarith)
  have hσd : HasDerivAt σ (deriv σ r) r :=
    ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub
      contDiff_const) : ContDiff ℝ ∞ σ).differentiable (by simp) r).hasDerivAt
  refine ⟨_, ?_, ((hasDerivAt_id r).const_sub 2).mul ((hσd.const_mul (1 - s)).const_sub 1)⟩
  have h1 : σ r ≤ 1 := Real.smoothTransition.le_one _
  have h2 : 0 ≤ σ r := Real.smoothTransition.nonneg _
  have h3 : 0 ≤ (2 - r) * ((1 - s) * deriv σ r) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) hσm.deriv_nonneg)
  simp only [id, mul_neg]
  nlinarith

/-- The depth decreases. -/
theorem strictAntiOn_depth (hs : 0 < s) (hs1 : s < 1) : StrictAntiOn (depth s) (Iio 2) := by
  refine strictAntiOn_of_deriv_neg (convex_Iio 2) (contDiff_depth s).continuous.continuousOn
    fun r hr => ?_
  rw [interior_Iio] at hr
  obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_depth hs hs1 hr
  rwa [hd.deriv]

/-- The rounding is smooth in both variables. -/
theorem contDiff_rounding : ContDiff ℝ ∞ fun p : ℝ × ℂ => rounding p.1 p.2 := by
  have hpos : ∀ p : ℝ × ℂ, 0 < 1 + ‖p.2‖ ^ 2 := fun p => by positivity
  have hμ : ContDiff ℝ ∞ fun p : ℝ × ℂ => (√(1 + ‖p.2‖ ^ 2))⁻¹ :=
    ((contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_snd)).sqrt
      fun p => (hpos p).ne').inv fun p => (Real.sqrt_pos.2 (hpos p)).ne'
  exact contDiff_fst.mul (contDiff_const.sub ((Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_fst))).mul (contDiff_const.sub hμ)))

/-- Below the distance `1` the rounding divides by the height of the standard tube. -/
theorem rounding_of_le {L : ℝ} (b : ℂ) (hL : L ≤ 1) :
    rounding L b = L * (√(1 + ‖b‖ ^ 2))⁻¹ := by
  rw [rounding, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- Large distances are not changed. -/
theorem rounding_of_ge {L : ℝ} (b : ℂ) (hL : 3 / 2 ≤ L) : rounding L b = L := by
  rw [rounding, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The correcting factor lies in `(0, 1]`. -/
theorem inv_sqrt_mem (b : ℂ) : (√(1 + ‖b‖ ^ 2))⁻¹ ∈ Ioc (0 : ℝ) 1 :=
  ⟨by positivity, inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by nlinarith [norm_nonneg b]))⟩

/-- The rounding does not increase distances. -/
theorem rounding_le {L : ℝ} (b : ℂ) (hL : 0 ≤ L) : rounding L b ≤ L := by
  have h1 := Real.smoothTransition.nonneg (3 - 2 * L)
  have h2 := (inv_sqrt_mem b).2
  exact mul_le_of_le_one_right hL (by nlinarith)

/-- The rounding keeps more than half of a distance over the unit disc. -/
theorem half_le_rounding {L : ℝ} {b : ℂ} (hL : 0 ≤ L) (hb : ‖b‖ ≤ 1) :
    L / 2 ≤ rounding L b := by
  have h1 := Real.smoothTransition.nonneg (3 - 2 * L)
  have h2 := Real.smoothTransition.le_one (3 - 2 * L)
  have h3 : (1 / 2 : ℝ) ≤ (√(1 + ‖b‖ ^ 2))⁻¹ := by
    rw [one_div, inv_le_inv₀ (by norm_num) (by positivity), Real.sqrt_le_iff]
    constructor <;> nlinarith [norm_nonneg b]
  have h4 := (inv_sqrt_mem b).2
  rw [rounding, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (by nlinarith) hL

/-- The rounding has positive derivative in the distance. -/
theorem exists_hasDerivAt_rounding {L : ℝ} (b : ℂ) (hL : 0 ≤ L) :
    ∃ c > 0, HasDerivAt (fun t => rounding t b) c L := by
  set σ : ℝ → ℝ := fun t => Real.smoothTransition (3 - 2 * t)
  have hσm : Antitone σ := fun x y h => Real.smoothTransition.monotone (by linarith)
  have hσd : HasDerivAt σ (deriv σ L) L :=
    ((Real.smoothTransition.contDiff.comp (contDiff_const.sub
      (contDiff_const.mul contDiff_id)) : ContDiff ℝ ∞ σ).differentiable (by simp) L).hasDerivAt
  refine ⟨_, ?_, (hasDerivAt_id L).mul
    ((hσd.mul_const (1 - (√(1 + ‖b‖ ^ 2))⁻¹)).const_sub 1)⟩
  obtain ⟨h1, h2⟩ := inv_sqrt_mem b
  have h3 : σ L ≤ 1 := Real.smoothTransition.le_one _
  have h4 : 0 ≤ σ L := Real.smoothTransition.nonneg _
  have h5 : 0 ≤ L * -(deriv σ L * (1 - (√(1 + ‖b‖ ^ 2))⁻¹)) :=
    mul_nonneg hL (neg_nonneg.2 (mul_nonpos_iff.2 (Or.inr ⟨hσm.deriv_nonpos, by linarith⟩)))
  simp only [id]
  nlinarith

/-- The rounding increases with the distance. -/
theorem strictMonoOn_rounding (b : ℂ) : StrictMonoOn (fun t => rounding t b) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (contDiff_rounding.comp (contDiff_id.prodMk contDiff_const)).continuous.continuousOn
    fun t ht => ?_
  rw [interior_Ici] at ht
  obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_rounding b (le_of_lt ht)
  rwa [hd.deriv]

end Kirby.ExoticTrace

end
