/-
The flat disc in the circle of a birth and its meridian.
-/
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.OneTwo.Space

/-!
# The flat disc in the circle of a birth

In the coordinates of the graph the circle of a birth of indices one and two bounds a flat disc,
which a meridian of the tube about the circle crosses once.

## Main definitions

* `HandleCalculus.ringDisc`: the disc.

## Main results

* `HandleCalculus.exists_ringDisc_crossing`: the meridian crosses it once, transversally.
-/

noncomputable section

open Set Metric Function Real
open scoped ContDiff
open Canon (unitPoint)
open Kirby

namespace HandleCalculus

open Cerf

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The flat disc bounded by the circle of a birth, in the coordinates of the graph. -/
def ringDisc (z : ℂ) : E3 := ringDiscMap (√2 • squash z, 0)

/-- The disc is smooth. -/
theorem contDiff_ringDisc : ContDiff ℝ ∞ ringDisc :=
  ringDiscMap.contDiff.comp ((contDiff_squash.const_smul √2).prodMk contDiff_const)

/-- The disc lies in the ball of radius eight. -/
theorem norm_ringDisc_le (z : ℂ) : ‖ringDisc z‖ ≤ 8 := by
  refine norm_ringDiscMap_le ⟨?_, by simp⟩
  show ‖√2 • squash z‖ < 4
  rw [norm_smul, Real.norm_of_nonneg (sqrt_nonneg _)]
  nlinarith [norm_squash_lt_one z, norm_nonneg (squash z), sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
    sqrt_nonneg 2]

/-- The coordinates of the disc. -/
theorem ringDisc_apply (z : ℂ) :
    ringDisc z = !₂[0, √(4 / 3) * (√2 * (squash z).re), √(4 / 3) * (√2 * (squash z).im)] := by
  simp [ringDisc, ringDiscMap_apply]

/-- The disc is injective. -/
theorem injective_ringDisc : Injective ringDisc := fun a b e => by
  rw [ringDisc_apply, ringDisc_apply] at e
  have h1 := congrArg (fun v : E3 => v 1) e
  have h2 := congrArg (fun v : E3 => v 2) e
  simp at h1 h2
  rw [← unsquash_squash a, Complex.ext h1 h2, unsquash_squash]

/-- The differential of the disc is injective and flat. -/
theorem fderiv_ringDisc (z : ℂ) :
    Injective (fderiv ℝ ringDisc z) ∧ ∀ v, fderiv ℝ ringDisc z v 0 = 0 := by
  have h : HasFDerivAt (fun z => √2 • squash z) (√2 • fderiv ℝ squash z) z :=
    (contDiff_squash.differentiable (by simp) z).hasFDerivAt.const_smul √2
  have hd : fderiv ℝ ringDisc z = ringDiscMap.comp ((√2 • fderiv ℝ squash z).prod 0) :=
    (ringDiscMap.hasFDerivAt.comp z (h.prodMk (hasFDerivAt_const (0 : ℝ) z))).fderiv
  have hv : ∀ v, fderiv ℝ ringDisc z v =
      !₂[0, √(4 / 3) * (√2 * (fderiv ℝ squash z v).re),
        √(4 / 3) * (√2 * (fderiv ℝ squash z v).im)] := fun v => by
    rw [hd]
    simp [ringDiscMap_apply]
  refine ⟨fun a b e => squash_immersion.1 z ?_, fun v => by simp [hv]⟩
  rw [hv, hv] at e
  have h1 := congrArg (fun v : E3 => v 1) e
  have h2 := congrArg (fun v : E3 => v 2) e
  simp at h1 h2
  exact Complex.ext h1 h2

/-- The edge of the disc is the core of the tube. -/
theorem ringDisc_exp (t : ℝ) :
    ringDisc (Complex.exp (t * Complex.I)) = ringCoord ((2 * π)⁻¹ * t, 0) := by
  rw [ringCoord_core, Canon.rimPoint_eq, ringDisc, squash, Complex.norm_exp_ofReal_mul_I]
  norm_num [smul_smul]
  congr 3
  field_simp

/-- The meridian in the coordinates of the graph. -/
theorem ringCoord_meridian (θ : ℝ) :
    ringCoord (0, (1 : ℝ) • (unitPoint ((2 * π)⁻¹ * θ) : ℂ)) =
      !₂[(8 * √2)⁻¹ * cos θ, √(sheet ⟨-1 - (8 * √2)⁻¹ * sin θ, (8 * √2)⁻¹ * cos θ⟩), 0] := by
  have hu : (unitPoint ((2 * π)⁻¹ * θ) : ℂ) = Complex.exp (θ * Complex.I) := by
    rw [unitPoint, Circle.coe_exp]
    congr 2
    push_cast
    field_simp
  have hp : ringPoint (Complex.exp (θ * Complex.I)) =
      ⟨-1 - (8 * √2)⁻¹ * sin θ, (8 * √2)⁻¹ * cos θ⟩ := by
    refine Complex.ext ?_ ?_ <;>
      simp [ringPoint, squash, Complex.norm_exp_ofReal_mul_I, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, one_add_one_eq_two] <;>
      field_simp <;> ring_nf <;> rw [sq_sqrt (by norm_num)] <;> ring
  rw [one_smul, hu, ringCoord, ringTube, hp]
  ext i
  fin_cases i <;> simp [flatCoord, Straightening.join, unitPoint]

/-- A meridian of the tube crosses the disc exactly once, transversally. -/
theorem exists_ringDisc_crossing {d : ℝ} (hd : d = 1 ∨ d = -1) :
    ∃ z₀ ∈ ball (0 : ℂ) 1, ∃ (s : ℝ) (v : E3), v 0 ≠ 0 ∧
      HasDerivAt (fun t => ringCoord (0, (1 : ℝ) • (unitPoint (d * ((2 * π)⁻¹ * t)) : ℂ))) v s ∧
      ringCoord (0, (1 : ℝ) • (unitPoint (d * ((2 * π)⁻¹ * s)) : ℂ)) = ringDisc z₀ ∧
      ∀ w ∈ closedBall (0 : ℂ) 1, ∀ t,
        ringCoord (0, (1 : ℝ) • (unitPoint (d * ((2 * π)⁻¹ * t)) : ℂ)) = ringDisc w → w = z₀ := by
  set c : ℝ := (8 * √2)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 / 8 := by
    rw [hc, mul_inv, one_div]
    refine mul_le_of_le_one_right (by norm_num) (inv_le_one_of_one_le₀ ?_)
    exact one_le_sqrt.2 one_le_two
  have hd2 : d * d = 1 := by rcases hd with rfl | rfl <;> norm_num
  set γ : ℝ → E3 := fun t => ringCoord (0, (1 : ℝ) • (unitPoint (d * ((2 * π)⁻¹ * t)) : ℂ))
  have hγ : ∀ t, γ t = !₂[c * cos (d * t), √(sheet ⟨-1 - c * sin (d * t), c * cos (d * t)⟩), 0] :=
    fun t => by rw [← ringCoord_meridian, mul_left_comm]
  -- the crossing
  set s : ℝ := -(d * (π / 2))
  have hs : cos (d * s) = 0 ∧ sin (d * s) = -1 := by
    rw [show d * s = -(π / 2) by simp only [s]; linear_combination (-(π / 2)) * hd2]
    simp
  set S₀ : ℝ := sheet ⟨-1 + c, 0⟩
  have hS : 0 ≤ S₀ ∧ S₀ < 4 / 3 := by
    simp only [S₀, sheet]
    constructor <;> nlinarith [sq_nonneg c, mul_pos hc0 hc0]
  have hγs : γ s = !₂[0, √S₀, 0] := by
    rw [hγ, hs.1, hs.2]
    simp [S₀]
  -- its point of the disc
  set κ : ℝ := √S₀ / (√(4 / 3) * √2)
  have hκ0 : 0 ≤ κ := by positivity
  have hκ : κ ^ 2 < 1 / 2 := by
    simp only [κ, div_pow, mul_pow, sq_sqrt hS.1, sq_sqrt (show (0 : ℝ) ≤ 4 / 3 by norm_num),
      sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    rw [div_lt_iff₀ (by norm_num)]
    linarith [hS.2]
  have hκn : ‖(κ : ℂ)‖ < 1 := by
    rw [Complex.norm_real, norm_of_nonneg hκ0]
    nlinarith
  set z₀ : ℂ := unsquash (κ : ℂ)
  have hz₀ : ringDisc z₀ = γ s := by
    rw [hγs, ringDisc_apply, squash_unsquash hκn, Complex.ofReal_re, Complex.ofReal_im]
    ext i
    fin_cases i <;> simp [κ]
    field_simp
  have hz₀1 : z₀ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    have h1 : ‖squash z₀‖ ^ 2 < 1 / 2 := by
      rw [squash_unsquash hκn, Complex.norm_real, norm_of_nonneg hκ0]
      exact hκ
    have h2 := one_sub_norm_squash z₀
    have h3 : (1 + ‖z₀‖ ^ 2)⁻¹ * (1 + ‖z₀‖ ^ 2) = 1 := inv_mul_cancel₀ (by positivity)
    nlinarith [norm_nonneg z₀]
  have hdiff : DifferentiableAt ℝ γ s :=
    (contDiff_ringCoord.differentiable (by simp) _).comp s ((differentiableAt_const _).prodMk
      (show DifferentiableAt ℝ (fun t => (1 : ℝ) • (unitPoint (d * ((2 * π)⁻¹ * t)) : ℂ)) s by
        simp only [one_smul, unitPoint, Circle.coe_exp]
        fun_prop))
  refine ⟨z₀, hz₀1, s, deriv γ s, ?_, hdiff.hasDerivAt, hz₀.symm, ?_⟩
  · have h : HasDerivAt (fun t => γ t 0) (c * (-sin (d * s) * d)) s := by
      refine (((hasDerivAt_cos (d * s)).comp s ?_).const_mul c).congr_of_eventuallyEq
        (.of_forall fun t => by simp [hγ])
      simpa using (hasDerivAt_id s).const_mul d
    have h' : HasDerivAt (fun t => γ t 0) (deriv γ s 0) s :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hdiff.hasDerivAt
    rw [h'.unique h, hs.2, neg_neg, one_mul]
    exact mul_ne_zero hc0.ne' fun h => by simp [h] at hd2
  · intro w hw t e
    have e' : γ t = ringDisc w := e
    rw [hγ, ringDisc_apply] at e'
    have h0 := congrArg (fun v : E3 => v 0) e'
    have h1 := congrArg (fun v : E3 => v 1) e'
    simp [hc0.ne'] at h0 h1
    rw [h0, mul_zero] at h1
    have hsin : sin (d * t) = -1 := by
      have h := sin_sq_add_cos_sq (d * t)
      rw [h0] at h
      rcases sq_eq_one_iff.1 (by linarith : sin (d * t) ^ 2 = 1) with hp | hp
      · exfalso
        rw [hp] at h1
        have hw1 : √2 * ‖squash w‖ ≤ 1 := by
          have h3 := one_sub_norm_squash w
          have h4 : (1 + ‖w‖ ^ 2)⁻¹ * (1 + ‖w‖ ^ 2) = 1 := inv_mul_cancel₀ (by positivity)
          have h5 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
          have h6 : ‖squash w‖ ^ 2 ≤ 1 / 2 := by nlinarith [norm_nonneg w]
          nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg 2,
            norm_nonneg (squash w)]
        have hbig : √(4 / 3) < √(sheet ⟨-1 - c * 1, 0⟩) := by
          refine (sqrt_lt_sqrt_iff (by norm_num)).2 ?_
          simp only [sheet]
          nlinarith [mul_pos hc0 hc0]
        rw [h1, ← sqrt_div (by norm_num : (0 : ℝ) ≤ 4)] at hbig
        nlinarith [mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (Complex.abs_re_le_norm (squash w))) (sqrt_nonneg 2)).trans hw1)
          (sqrt_nonneg (4 / 3 : ℝ))]
      · exact hp
    refine injective_ringDisc (e.symm.trans ?_)
    rw [hz₀]
    show γ t = γ s
    rw [hγ, hγ, hs.1, hs.2, h0, hsin]

end HandleCalculus

end
