/-
Squeezing the plane radially into a disc.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A radial squeeze of the plane which fixes the unit disc

The normal coordinate of a tube is squeezed into a disc of radius two by a radial diffeomorphism
which is the identity on the closed unit disc, so that a shrunk tube is exactly linear there.

## Main definitions

* `HandleCalculus.Cerf.squeeze`: the radial map.

## Main results

* `HandleCalculus.Cerf.injective_squeezeMix`, `injective_fderiv_squeezeMix`: the maps
  `w ↦ (c + d * squeezeFactor ‖w‖²) • w` are embeddings of the plane.
* `HandleCalculus.Cerf.squeeze_of_norm_le`, `norm_squeeze_lt`.
-/

noncomputable section

open Set Filter Real MeasureTheory
open scoped ContDiff Topology

namespace HandleCalculus.Cerf

/-- The stretch of the squeeze, as a function of the squared norm: `0` up to `1`, of slope `1/4`
from `2` on. -/
def squeezeStretch (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, smoothTransition (t - 1) / 4

/-- The derivative of the stretch. -/
theorem hasDerivAt_squeezeStretch (x : ℝ) :
    HasDerivAt squeezeStretch (smoothTransition (x - 1) / 4) x := by
  have hc : Continuous fun t : ℝ => smoothTransition (t - 1) / 4 :=
    (smoothTransition.continuous.comp (continuous_id.sub continuous_const)).div_const 4
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

/-- The stretch is smooth. -/
theorem contDiff_squeezeStretch : ContDiff ℝ ∞ squeezeStretch := by
  refine contDiff_infty_iff_deriv.2
    ⟨fun x => (hasDerivAt_squeezeStretch x).differentiableAt, ?_⟩
  rw [funext fun x => (hasDerivAt_squeezeStretch x).deriv]
  exact (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).div_const 4

/-- The stretch vanishes up to `1`. -/
theorem squeezeStretch_of_le {x : ℝ} (hx : x ≤ 1) : squeezeStretch x = 0 := by
  refine intervalIntegral.integral_zero_ae ?_
  refine Eventually.of_forall fun t ht => ?_
  have ht1 : t ≤ 1 := by
    rcases le_total 0 x with h | h
    · rw [uIoc_of_le h] at ht; linarith [ht.2]
    · rw [uIoc_of_ge h] at ht; linarith [ht.2]
  simp [smoothTransition.zero_of_nonpos (by linarith : t - 1 ≤ 0)]

/-- The stretch increases. -/
theorem monotone_squeezeStretch : Monotone squeezeStretch :=
  monotone_of_deriv_nonneg (fun x => (hasDerivAt_squeezeStretch x).differentiableAt) fun x => by
    rw [(hasDerivAt_squeezeStretch x).deriv]
    exact div_nonneg (smoothTransition.nonneg _) (by norm_num)

/-- From `2` on the stretch has slope `1/4`. -/
theorem squeezeStretch_of_ge {x : ℝ} (hx : 2 ≤ x) :
    squeezeStretch x = squeezeStretch 2 + (x - 2) / 4 := by
  have hc : Continuous fun t : ℝ => smoothTransition (t - 1) / 4 :=
    (smoothTransition.continuous.comp (continuous_id.sub continuous_const)).div_const 4
  rw [squeezeStretch, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 2) (hc.intervalIntegrable 2 x)]
  rw [intervalIntegral.integral_congr (g := fun _ => (1 / 4 : ℝ)) (a := 2) (fun t ht => ?_)]
  · simp [squeezeStretch]
    ring
  · rw [uIcc_of_le hx] at ht
    simp [smoothTransition.one_of_one_le (by linarith [ht.1] : 1 ≤ t - 1)]

/-- The stretch is not negative on the half line. -/
theorem squeezeStretch_nonneg (x : ℝ) : 0 ≤ squeezeStretch x := by
  rcases le_total x 1 with h | h
  · rw [squeezeStretch_of_le h]
  · have := monotone_squeezeStretch h
    rwa [squeezeStretch_of_le le_rfl] at this

/-- The factor of the squeeze at the squared norm `x`. -/
def squeezeFactor (x : ℝ) : ℝ := (√(1 + squeezeStretch x))⁻¹

/-- The factor is smooth. -/
theorem contDiff_squeezeFactor : ContDiff ℝ ∞ squeezeFactor :=
  ((contDiff_const.add contDiff_squeezeStretch).sqrt fun x => by
    linarith [squeezeStretch_nonneg x]).inv fun x =>
      Real.sqrt_ne_zero'.2 (by linarith [squeezeStretch_nonneg x])

/-- The factor is positive. -/
theorem squeezeFactor_pos (x : ℝ) : 0 < squeezeFactor x :=
  inv_pos.2 (Real.sqrt_pos.2 (by linarith [squeezeStretch_nonneg x]))

/-- The radial slope of the factor is positive. -/
theorem squeezeFactor_slope_pos {x : ℝ} (hx : 0 ≤ x) :
    0 < squeezeFactor x + 2 * x * deriv squeezeFactor x := by
  set k := squeezeStretch x with hk
  have hk0 : 0 ≤ k := squeezeStretch_nonneg x
  have h1 : HasDerivAt (fun y => √(1 + squeezeStretch y))
      (smoothTransition (x - 1) / 4 / (2 * √(1 + k))) x :=
    ((hasDerivAt_squeezeStretch x).const_add 1).sqrt (by linarith)
  have hne : √(1 + k) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
  have h2 : HasDerivAt squeezeFactor
      (-(smoothTransition (x - 1) / 4 / (2 * √(1 + k))) / √(1 + k) ^ 2) x := h1.inv hne
  rw [h2.deriv]
  have key : x * (smoothTransition (x - 1) / 4) < 1 + k := by
    rcases le_total x 2 with h | h
    · nlinarith [smoothTransition.le_one (x - 1), smoothTransition.nonneg (x - 1)]
    · rw [hk, squeezeStretch_of_ge h]
      rw [smoothTransition.one_of_one_le (by linarith : 1 ≤ x - 1)]
      linarith [squeezeStretch_nonneg 2]
  have hs : 0 < √(1 + k) := Real.sqrt_pos.2 (by linarith)
  have hsq : √(1 + k) ^ 2 = 1 + k := Real.sq_sqrt (by linarith)
  have e : squeezeFactor x + 2 * x * (-(smoothTransition (x - 1) / 4 / (2 * √(1 + k))) /
      √(1 + k) ^ 2) = (1 + k - x * (smoothTransition (x - 1) / 4)) / (√(1 + k) * (1 + k)) := by
    rw [squeezeFactor, hsq, ← hk]
    field_simp
    ring
  rw [e]
  exact div_pos (by linarith) (mul_pos hs (by linarith))

/-- A combination of the plane and its squeeze. -/
def squeezeMix (c d : ℝ) (w : ℂ) : ℂ := (c + d * squeezeFactor (‖w‖ ^ 2)) • w

/-- The radial squeeze. -/
def squeeze : ℂ → ℂ := squeezeMix 0 1

/-- The combinations depend smoothly on the weights and the point. -/
theorem contDiff_squeezeMix :
    ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℂ => squeezeMix p.1.1 p.1.2 p.2 :=
  ((contDiff_fst.comp contDiff_fst).add ((contDiff_snd.comp contDiff_fst).mul
    (contDiff_squeezeFactor.comp (contDiff_snd.norm_sq ℝ)))).smul contDiff_snd

/-- A radial map with positive factor and slope has injective differential. -/
theorem injective_fderiv_squeezeMix {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : 0 < c + d)
    (w : ℂ) : Function.Injective (fderiv ℝ (squeezeMix c d) w) := by
  set x := ‖w‖ ^ 2
  set h := fun y => c + d * squeezeFactor y
  have hh : HasDerivAt h (d * deriv squeezeFactor x) x :=
    (((contDiff_squeezeFactor.differentiable (by simp)) x).hasDerivAt.const_mul d).const_add c
  have hg : HasFDerivAt (fun v : ℂ => h (‖v‖ ^ 2))
      ((d * deriv squeezeFactor x) • (2 • innerSL ℝ w)) w :=
    HasDerivAt.comp_hasFDerivAt (h₂ := h) (f := fun v : ℂ => ‖v‖ ^ 2) w hh (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have hf : HasFDerivAt (squeezeMix c d)
      (h x • ContinuousLinearMap.id ℝ ℂ +
        ((d * deriv squeezeFactor x) • (2 • innerSL ℝ w)).smulRight w) w :=
    hg.smul (hasFDerivAt_id w)
  rw [hf.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat] at hv
  have hpos : 0 < h x := by
    rcases eq_or_lt_of_le hd with rfl | hd'
    · simpa [h] using hcd
    · exact add_pos_of_nonneg_of_pos hc (mul_pos hd' (squeezeFactor_pos x))
  have hslope : 0 < h x + 2 * x * (d * deriv squeezeFactor x) := by
    have := squeezeFactor_slope_pos (sq_nonneg ‖w‖)
    rcases eq_or_lt_of_le hd with rfl | hd'
    · simpa [h] using hcd
    · have := mul_pos hd' this
      simp only [h]
      nlinarith
  have hin := congrArg (fun z => inner ℝ w z) hv
  simp only [inner_add_right, inner_smul_right, inner_zero_right, real_inner_self_eq_norm_sq]
    at hin
  have h0 : (inner ℝ w v : ℝ) = 0 := by
    have : (h x + 2 * x * (d * deriv squeezeFactor x)) * inner ℝ w v = 0 := by
      simp only [x] at hin ⊢
      linarith
    exact (mul_eq_zero.1 this).resolve_left hslope.ne'
  rw [h0] at hv
  simpa [hpos.ne'] using hv

/-- A radial map with positive factor and slope is injective. -/
theorem injective_squeezeMix {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : 0 < c + d) :
    Function.Injective (squeezeMix c d) := by
  have hpos : ∀ y, 0 < c + d * squeezeFactor y := fun y => by
    rcases eq_or_lt_of_le hd with rfl | hd'
    · simpa using hcd
    · exact add_pos_of_nonneg_of_pos hc (mul_pos hd' (squeezeFactor_pos y))
  have hmono : StrictMonoOn (fun t : ℝ => (c + d * squeezeFactor (t ^ 2)) * t) (Ici 0) := by
    have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (c + d * squeezeFactor (t ^ 2)) * t)
        (d * (deriv squeezeFactor (t ^ 2) * (2 * t)) * t + (c + d * squeezeFactor (t ^ 2))) t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => squeezeFactor (t ^ 2))
          (deriv squeezeFactor (t ^ 2) * (2 * t)) t := by
        have := ((contDiff_squeezeFactor.differentiable (by simp)) (t ^ 2)).hasDerivAt.comp t
          (hasDerivAt_pow 2 t)
        simpa [Function.comp_def] using this
      simpa using ((h1.const_mul d).const_add c).fun_mul (hasDerivAt_id' t)
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ => (hder t).continuousAt.continuousWithinAt) fun t _ => ?_
    rw [(hder t).deriv]
    rcases eq_or_lt_of_le hd with rfl | hd'
    · simpa using hcd
    · nlinarith [mul_pos hd' (squeezeFactor_slope_pos (sq_nonneg t))]
  intro w w' hw
  simp only [squeezeMix] at hw
  have hn := congrArg (fun z : ℂ => ‖z‖) hw
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (hpos _)] at hn
  have e : ‖w‖ = ‖w'‖ := hmono.injOn (norm_nonneg w) (norm_nonneg w') hn
  rw [e] at hw
  exact smul_right_injective ℂ (hpos _).ne' hw

/-- The squeeze fixes the closed unit disc. -/
theorem squeeze_of_norm_le {w : ℂ} (hw : ‖w‖ ≤ 1) : squeeze w = w := by
  have h : squeezeStretch (‖w‖ ^ 2) = 0 :=
    squeezeStretch_of_le ((sq_le_one_iff₀ (norm_nonneg w)).2 hw)
  simp [squeeze, squeezeMix, squeezeFactor, h]

/-- The squeeze takes values in the disc of radius two. -/
theorem norm_squeeze_lt (w : ℂ) : ‖squeeze w‖ < 2 := by
  set k := squeezeStretch (‖w‖ ^ 2) with hk
  have hk0 : 0 ≤ k := squeezeStretch_nonneg _
  have hle : ‖w‖ ^ 2 < 4 * (1 + k) := by
    rcases le_total (‖w‖ ^ 2) 2 with h | h
    · linarith
    · rw [hk, squeezeStretch_of_ge h]
      linarith [squeezeStretch_nonneg 2]
  have hs : 0 < √(1 + k) := Real.sqrt_pos.2 (by linarith)
  simp only [squeeze, squeezeMix, squeezeFactor, zero_add, one_mul, norm_smul, norm_inv,
    Real.norm_eq_abs, ← hk]
  rw [abs_of_pos hs]
  rw [inv_mul_lt_iff₀ hs]
  nlinarith [Real.sq_sqrt (show 0 ≤ 1 + k by linarith), norm_nonneg w]

end HandleCalculus.Cerf

end
