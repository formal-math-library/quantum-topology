/-
The rounded bidisc as the image of the round ball under a positive diffeomorphism of `ℝ⁴`.
-/
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The rounded bidisc

Write a point of `ℝ⁴` as `(x, y)` with `x = (p₀, p₁)` and `y = (p₂, p₃)`.  The gauge is positively
homogeneous, equals `‖x‖` where `2 ‖y‖ ≤ ‖x‖` and `‖y‖` where `2 ‖x‖ ≤ ‖y‖`, and is smooth off the
origin.  The rounded bidisc is where the gauge is at most one; near its two core circles its
boundary is a piece of `‖x‖ = 1` resp. `‖y‖ = 1`.

## Main results

* `Lasagna.RoundedBidisc.bidiscMap`: a positive injective smooth map of `ℝ⁴`.
* `Lasagna.RoundedBidisc.image_closedBall`: it carries the unit ball onto the rounded bidisc.
* `Lasagna.RoundedBidisc.image_sphere`: it carries the unit sphere onto gauge one, by `p ↦ p / ν p`.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function

noncomputable section

namespace Lasagna.RoundedBidisc

/-- Four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The squared length of the first pair of coordinates. -/
def fstSq (p : E4) : ℝ := p 0 ^ 2 + p 1 ^ 2

/-- The squared length of the second pair of coordinates. -/
def sndSq (p : E4) : ℝ := p 2 ^ 2 + p 3 ^ 2

theorem fstSq_nonneg (p : E4) : 0 ≤ fstSq p := by unfold fstSq; positivity

theorem sndSq_nonneg (p : E4) : 0 ≤ sndSq p := by unfold sndSq; positivity

theorem fstSq_add_sndSq (p : E4) : fstSq p + sndSq p = ‖p‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, fstSq, sndSq]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

theorem fstSq_smul (t : ℝ) (p : E4) : fstSq (t • p) = t ^ 2 * fstSq p := by
  simp only [fstSq, PiLp.smul_apply, smul_eq_mul]
  ring

theorem sndSq_smul (t : ℝ) (p : E4) : sndSq (t • p) = t ^ 2 * sndSq p := by
  simp only [sndSq, PiLp.smul_apply, smul_eq_mul]
  ring

theorem contDiff_fstSq : ContDiff ℝ ∞ fstSq := by unfold fstSq; fun_prop

theorem contDiff_sndSq : ContDiff ℝ ∞ sndSq := by unfold sndSq; fun_prop

theorem fstSq_add_sndSq_pos {p : E4} (hp : p ≠ 0) : 0 < fstSq p + sndSq p := by
  rw [fstSq_add_sndSq]
  exact pow_pos (norm_pos_iff.2 hp) 2

/-- The weight of the first coordinate in the gauge. -/
def weight (p : E4) : ℝ :=
  Real.smoothTransition ((fstSq p - sndSq p) / (fstSq p + sndSq p) + 1 / 2)

theorem weight_eq_zero {p : E4} (hp : p ≠ 0) (h : 3 * fstSq p ≤ sndSq p) : weight p = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  rw [div_add' _ _ _ (fstSq_add_sndSq_pos hp).ne']
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (fstSq_add_sndSq_pos hp).le

theorem weight_eq_one {p : E4} (hp : p ≠ 0) (h : 3 * sndSq p ≤ fstSq p) : weight p = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [div_add' _ _ _ (fstSq_add_sndSq_pos hp).ne', le_div_iff₀ (fstSq_add_sndSq_pos hp)]
  linarith

theorem weight_smul {t : ℝ} (ht : t ≠ 0) (p : E4) : weight (t • p) = weight p := by
  rw [weight, weight, fstSq_smul, sndSq_smul, ← mul_sub, ← mul_add,
    mul_div_mul_left _ _ (pow_ne_zero 2 ht)]

theorem contDiffAt_weight {p : E4} (hp : p ≠ 0) : ContDiffAt ℝ ∞ weight p :=
  Real.smoothTransition.contDiffAt.comp p
    ((((contDiff_fstSq.sub contDiff_sndSq).contDiffAt).div
      (contDiff_fstSq.add contDiff_sndSq).contDiffAt (fstSq_add_sndSq_pos hp).ne').add
      contDiffAt_const)

/-- The gauge of the rounded bidisc. -/
def gauge (p : E4) : ℝ :=
  weight p * √(fstSq p) + (1 - weight p) * √(sndSq p)

theorem gauge_zero : gauge 0 = 0 := by simp [gauge, fstSq, sndSq]

theorem gauge_smul {t : ℝ} (ht : 0 ≤ t) (p : E4) : gauge (t • p) = t * gauge p := by
  rcases ht.eq_or_lt with rfl | h
  · simp [gauge_zero]
  rw [gauge, gauge, weight_smul h.ne', fstSq_smul, sndSq_smul, Real.sqrt_mul (sq_nonneg t),
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  ring

theorem gauge_eq_fst {p : E4} (h : 3 * sndSq p ≤ fstSq p) : gauge p = √(fstSq p) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [gauge_zero, fstSq]
  rw [gauge, weight_eq_one hp h]
  ring

theorem gauge_eq_snd {p : E4} (h : 3 * fstSq p ≤ sndSq p) : gauge p = √(sndSq p) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [gauge_zero, sndSq]
  rw [gauge, weight_eq_zero hp h]
  ring

theorem gauge_le_norm (p : E4) : gauge p ≤ ‖p‖ := by
  have h := fstSq_add_sndSq p
  have h1 : √(fstSq p) ≤ ‖p‖ := Real.sqrt_le_iff.2 ⟨norm_nonneg p, by linarith [sndSq_nonneg p]⟩
  have h2 : √(sndSq p) ≤ ‖p‖ := Real.sqrt_le_iff.2 ⟨norm_nonneg p, by linarith [fstSq_nonneg p]⟩
  calc gauge p ≤ weight p * ‖p‖ + (1 - weight p) * ‖p‖ :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (Real.smoothTransition.nonneg _))
          (mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 (Real.smoothTransition.le_one _)))
    _ = ‖p‖ := by ring

theorem norm_le_two_mul_gauge (p : E4) : ‖p‖ ≤ 2 * gauge p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [gauge_zero]
  have h := fstSq_add_sndSq p
  have key : ∀ a b : ℝ, a + b = ‖p‖ ^ 2 → b < 3 * a → ‖p‖ ≤ 2 * √a := fun a b hab hb => by
    have ha : 0 ≤ a := by nlinarith [sq_nonneg ‖p‖]
    nlinarith [Real.sq_sqrt ha, Real.sqrt_nonneg a, norm_nonneg p]
  rcases le_or_gt (3 * fstSq p) (sndSq p) with hs | hs
  · rw [gauge_eq_snd hs]
    exact key (sndSq p) (fstSq p) (by linarith)
      (by linarith [fstSq_nonneg p, sndSq_nonneg p, fstSq_add_sndSq_pos hp])
  rcases le_or_gt (3 * sndSq p) (fstSq p) with hf | hf
  · rw [gauge_eq_fst hf]
    exact key _ _ h hs
  calc ‖p‖ = weight p * ‖p‖ + (1 - weight p) * ‖p‖ := by ring
    _ ≤ weight p * (2 * √(fstSq p)) + (1 - weight p) * (2 * √(sndSq p)) :=
      add_le_add (mul_le_mul_of_nonneg_left (key (fstSq p) (sndSq p) h hs)
          (Real.smoothTransition.nonneg _))
        (mul_le_mul_of_nonneg_left (key (sndSq p) (fstSq p) (by linarith) hf)
          (sub_nonneg.2 (Real.smoothTransition.le_one _)))
    _ = 2 * gauge p := by rw [gauge]; ring

theorem gauge_pos {p : E4} (hp : p ≠ 0) : 0 < gauge p := by
  linarith [norm_le_two_mul_gauge p, norm_pos_iff.2 hp]

theorem contDiffAt_gauge {p : E4} (hp : p ≠ 0) : ContDiffAt ℝ ∞ gauge p := by
  have h := fstSq_add_sndSq_pos hp
  rcases eq_or_ne (fstSq p) 0 with hf | hf
  · have hs : 0 < sndSq p := by linarith
    have he : ∀ᶠ q in 𝓝 p, 3 * fstSq q < sndSq q :=
      (continuous_const.mul contDiff_fstSq.continuous).continuousAt.eventually_lt
        contDiff_sndSq.continuous.continuousAt (by simpa [hf] using hs)
    exact (contDiff_sndSq.contDiffAt.sqrt hs.ne').congr_of_eventuallyEq
      (he.mono fun q hq => gauge_eq_snd hq.le)
  rcases eq_or_ne (sndSq p) 0 with hs | hs
  · have hf' : 0 < fstSq p := by linarith
    have he : ∀ᶠ q in 𝓝 p, 3 * sndSq q < fstSq q :=
      (continuous_const.mul contDiff_sndSq.continuous).continuousAt.eventually_lt
        contDiff_fstSq.continuous.continuousAt (by simpa [hs] using hf')
    exact (contDiff_fstSq.contDiffAt.sqrt hf'.ne').congr_of_eventuallyEq
      (he.mono fun q hq => gauge_eq_fst hq.le)
  exact ((contDiffAt_weight hp).mul (contDiff_fstSq.contDiffAt.sqrt hf)).add
    ((contDiffAt_const.sub (contDiffAt_weight hp)).mul (contDiff_sndSq.contDiffAt.sqrt hs))

/-- The cut-off in the distance from the origin. -/
def cutOff (t : ℝ) : ℝ := Real.smoothTransition (4 * t - 1)

theorem cutOff_eq_zero {t : ℝ} (ht : t ≤ 1 / 4) : cutOff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cutOff_eq_one {t : ℝ} (ht : 1 / 2 ≤ t) : cutOff t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem monotone_cutOff : Monotone cutOff := fun _ _ h =>
  Real.smoothTransition.monotone (by linarith)

/-- The factor of the radial map. -/
def scale (p : E4) : ℝ := 1 / 2 + (‖p‖ / gauge p - 1 / 2) * cutOff ‖p‖

theorem one_le_ratio {p : E4} (hp : p ≠ 0) : 1 ≤ ‖p‖ / gauge p := by
  rw [le_div_iff₀ (gauge_pos hp), one_mul]
  exact gauge_le_norm p

theorem half_le_scale (p : E4) : 1 / 2 ≤ scale p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [scale, cutOff_eq_zero]
  · exact le_add_of_nonneg_right
      (mul_nonneg (by linarith [one_le_ratio hp]) (Real.smoothTransition.nonneg _))

theorem scale_pos (p : E4) : 0 < scale p := lt_of_lt_of_le (by norm_num) (half_le_scale p)

theorem scale_smul {t : ℝ} (ht : 0 < t) (p : E4) :
    scale (t • p) = 1 / 2 + (‖p‖ / gauge p - 1 / 2) * cutOff (t * ‖p‖) := by
  rw [scale, gauge_smul ht.le, norm_smul, Real.norm_of_nonneg ht.le,
    mul_div_mul_left _ _ ht.ne']

theorem scale_le_scale_smul {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (p : E4) :
    scale (s • p) ≤ scale (t • p) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  rw [scale_smul hs, scale_smul (hs.trans_le hst)]
  have h := monotone_cutOff (mul_le_mul_of_nonneg_right hst (norm_nonneg p))
  have h1 := one_le_ratio hp
  nlinarith

theorem scale_eq_of_half_le {p : E4} (hp : 1 / 2 ≤ ‖p‖) : scale p = ‖p‖ / gauge p := by
  rw [scale, cutOff_eq_one hp]
  ring

theorem contDiff_scale : ContDiff ℝ ∞ scale := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  rcases eq_or_ne p 0 with rfl | hp
  · refine (contDiffAt_const (c := (1 / 2 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [closedBall_mem_nhds (0 : E4) (by norm_num : (0 : ℝ) < 1 / 4)] with q hq
    rw [scale, cutOff_eq_zero (mem_closedBall_zero_iff.1 hq), mul_zero, add_zero]
  · exact contDiffAt_const.add ((((contDiffAt_norm ℝ hp).div (contDiffAt_gauge hp)
      (gauge_pos hp).ne').sub contDiffAt_const).mul
      (Real.smoothTransition.contDiffAt.comp p
        ((contDiffAt_const.mul (contDiffAt_norm ℝ hp)).sub contDiffAt_const)))

/-- The map of the unit ball onto the rounded bidisc. -/
def bidiscMap (p : E4) : E4 := scale p • p

theorem contDiff_bidiscMap : ContDiff ℝ ∞ bidiscMap := contDiff_scale.smul contDiff_id

theorem injective_bidiscMap : Injective bidiscMap := by
  intro p q h
  rcases eq_or_ne p 0 with rfl | hp
  · simp only [bidiscMap, smul_zero] at h
    exact ((smul_eq_zero.1 h.symm).resolve_left (scale_pos q).ne').symm
  simp only [bidiscMap] at h
  set t := scale p / scale q with ht
  have ht0 : 0 < t := div_pos (scale_pos p) (scale_pos q)
  have hq : q = t • p := by
    rw [ht, div_eq_inv_mul, mul_smul, h, smul_smul, inv_mul_cancel₀ (scale_pos q).ne', one_smul]
  have hn : scale p = scale (t • p) * t := by
    rw [← hq, ht, mul_div_cancel₀ _ (scale_pos q).ne']
  rcases lt_trichotomy t 1 with h1 | h1 | h1
  · have := scale_le_scale_smul ht0 h1.le p
    rw [one_smul] at this
    nlinarith [scale_pos (t • p)]
  · rw [hq, h1, one_smul]
  · have := scale_le_scale_smul one_pos h1.le p
    rw [one_smul] at this
    nlinarith [scale_pos p]

theorem fderiv_scale_self_nonneg (p : E4) : 0 ≤ fderiv ℝ scale p p := by
  have hm : Monotone fun s : ℝ => scale (Real.exp s • p) := fun a b hab =>
    scale_le_scale_smul (Real.exp_pos a) (Real.exp_le_exp.2 hab) p
  have hd : HasDerivAt (fun s : ℝ => scale (Real.exp s • p)) (fderiv ℝ scale p p) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => Real.exp s • p) p 0 := by
      simpa using (Real.hasDerivAt_exp 0).smul_const p
    exact ((contDiff_scale.differentiable (by simp)) p).hasFDerivAt.comp_hasDerivAt_of_eq 0 h1
      (by simp)
  exact hd.deriv ▸ hm.deriv_nonneg

theorem hasFDerivAt_bidiscMap (p : E4) : HasFDerivAt bidiscMap
    (scale p • ContinuousLinearMap.id ℝ E4 + (fderiv ℝ scale p).smulRight p) p :=
  ((contDiff_scale.differentiable (by simp)) p).hasFDerivAt.smul (hasFDerivAt_id p)

theorem det_fderiv_bidiscMap_pos (p : E4) :
    0 < LinearMap.det
      ((scale p • ContinuousLinearMap.id ℝ E4 + (fderiv ℝ scale p).smulRight p : E4 →L[ℝ] E4) :
        E4 →ₗ[ℝ] E4) := by
  set b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hk := (scale_pos p).ne'
  have hM : LinearMap.toMatrix b b
      ((scale p • ContinuousLinearMap.id ℝ E4 + (fderiv ℝ scale p).smulRight p : E4 →L[ℝ] E4) :
        E4 →ₗ[ℝ] E4) =
      scale p • (1 + Matrix.replicateCol Unit (fun i => (scale p)⁻¹ * p i) *
        Matrix.replicateRow Unit fun j => fderiv ℝ scale p (b j)) := by
    ext i j
    by_cases hij : i = j <;>
      · simp [b, LinearMap.toMatrix_apply, Matrix.mul_apply, hij]
        field_simp
  rw [hM, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow]
  refine mul_pos (pow_pos (scale_pos p) _) ?_
  have hs : (fun j => fderiv ℝ scale p (b j)) ⬝ᵥ (fun i => (scale p)⁻¹ * p i) =
      (scale p)⁻¹ * fderiv ℝ scale p p := by
    have hp : fderiv ℝ scale p p = ∑ i, b.repr p i * fderiv ℝ scale p (b i) := by
      simpa only [map_sum, map_smul, smul_eq_mul] using
        congrArg (fderiv ℝ scale p) (b.sum_repr p).symm
    rw [hp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [b]
    ring
  rw [hs]
  have := mul_nonneg (inv_nonneg.2 (scale_pos p).le) (fderiv_scale_self_nonneg p)
  linarith

theorem preservesAt_bidiscMap (p : E4) :
    (Manifold.Orientation.euclidean 4).PreservesAt (Manifold.Orientation.euclidean 4)
      bidiscMap p :=
  Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
    (mfderiv_eq_fderiv.trans (hasFDerivAt_bidiscMap p).fderiv) (det_fderiv_bidiscMap_pos p)

theorem gauge_bidiscMap (p : E4) : gauge (bidiscMap p) = scale p * gauge p :=
  gauge_smul (scale_pos p).le p

theorem gauge_bidiscMap_of_half_le {p : E4} (hp : 1 / 2 ≤ ‖p‖) :
    gauge (bidiscMap p) = ‖p‖ := by
  rw [gauge_bidiscMap, scale_eq_of_half_le hp]
  exact div_mul_cancel₀ _ (gauge_pos (by rintro rfl; simp at hp; linarith)).ne'

theorem gauge_bidiscMap_lt {p : E4} (hp : ‖p‖ < 1 / 2) : gauge (bidiscMap p) ≤ 1 / 2 := by
  rcases eq_or_ne p 0 with rfl | h0
  · simp [bidiscMap, gauge_zero]
  rw [gauge_bidiscMap]
  have h1 := one_le_ratio h0
  have hle : scale p ≤ ‖p‖ / gauge p := by
    rw [scale]
    nlinarith [Real.smoothTransition.le_one (4 * ‖p‖ - 1), show cutOff ‖p‖ =
      Real.smoothTransition (4 * ‖p‖ - 1) from rfl]
  calc scale p * gauge p ≤ ‖p‖ / gauge p * gauge p :=
        mul_le_mul_of_nonneg_right hle (gauge_pos h0).le
    _ = ‖p‖ := div_mul_cancel₀ _ (gauge_pos h0).ne'
    _ ≤ 1 / 2 := hp.le

theorem gauge_bidiscMap_le_one_iff (p : E4) : gauge (bidiscMap p) ≤ 1 ↔ ‖p‖ ≤ 1 := by
  rcases lt_or_ge ‖p‖ (1 / 2) with h | h
  · exact iff_of_true ((gauge_bidiscMap_lt h).trans (by norm_num)) (by linarith)
  · rw [gauge_bidiscMap_of_half_le h]

theorem gauge_bidiscMap_eq_one_iff (p : E4) : gauge (bidiscMap p) = 1 ↔ ‖p‖ = 1 := by
  rcases lt_or_ge ‖p‖ (1 / 2) with h | h
  · exact iff_of_false (by linarith [gauge_bidiscMap_lt h]) (by linarith)
  · rw [gauge_bidiscMap_of_half_le h]

theorem surjective_bidiscMap : Surjective bidiscMap := by
  intro q
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨0, smul_zero _⟩
  have hc : Continuous fun t : ℝ => t * scale (t • q) :=
    continuous_id.mul (contDiff_scale.continuous.comp (continuous_id.smul continuous_const))
  obtain ⟨t, ht, he⟩ : (1 : ℝ) ∈ (fun t : ℝ => t * scale (t • q)) '' Icc 0 2 :=
    intermediate_value_Icc (by norm_num) hc.continuousOn
      ⟨by simp, by linarith [half_le_scale ((2 : ℝ) • q)]⟩
  exact ⟨t • q, by rw [bidiscMap, smul_smul, mul_comm, show t * scale (t • q) = 1 from he, one_smul]⟩

/-- **The closed unit ball goes onto the rounded bidisc.** -/
theorem image_closedBall : bidiscMap '' closedBall 0 1 = {q | gauge q ≤ 1} := by
  ext q
  obtain ⟨p, rfl⟩ := surjective_bidiscMap q
  simp [injective_bidiscMap.mem_set_image, gauge_bidiscMap_le_one_iff]

/-- **The unit sphere goes onto the boundary of the rounded bidisc.** -/
theorem image_sphere : bidiscMap '' sphere 0 1 = {q | gauge q = 1} := by
  ext q
  obtain ⟨p, rfl⟩ := surjective_bidiscMap q
  simp [injective_bidiscMap.mem_set_image, gauge_bidiscMap_eq_one_iff]

/-- On the unit sphere the map divides by the gauge. -/
theorem bidiscMap_of_norm_eq_one {p : E4} (hp : ‖p‖ = 1) : bidiscMap p = (gauge p)⁻¹ • p := by
  rw [bidiscMap, scale_eq_of_half_le (by rw [hp]; norm_num), hp, one_div]

/-- The point of the unit sphere over a point of the boundary of the rounded bidisc. -/
theorem bidiscMap_inv_norm_smul {q : E4} (hq : gauge q = 1) : bidiscMap (‖q‖⁻¹ • q) = q := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp [gauge_zero] at hq
  rw [bidiscMap_of_norm_eq_one (by rw [norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hq0)]), gauge_smul (by positivity), hq, mul_one,
    inv_inv, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hq0), one_smul]

end Lasagna.RoundedBidisc

end
