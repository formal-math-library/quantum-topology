/-
A function on a half-space through which a bend is swept.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthModel
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The sweep of a bend

In the half-space `0 ≤ z` over the model of a birth, the cut-off of the birth is faded out with the
depth: at `z = 0` the function is the birth, deep down it is the regular function. Its only
critical point is at the depth at which the two critical points of the birth cancel; there it has
index two, and along `z = 0` it rises into the half-space at the critical point of the lower side
and out of it at that of the upper one. So a piece whose boundary is split by a bend has a
function with one critical point of index two more.

## Main definitions

* `HandleCalculus.PieceSplitting.bendSweep`: the function.

## Main results

* `HandleCalculus.PieceSplitting.bendSweep_zero`: at `z = 0` it is the birth.
* `HandleCalculus.PieceSplitting.fderiv_bendSweep_eq_zero_iff`: the only critical point.
* `HandleCalculus.PieceSplitting.exists_depth`: the depth of that point.
-/

open Set Function Filter
open scoped ContDiff Topology

noncomputable section

namespace HandleCalculus.PieceSplitting

open Canon Canon.BirthModel

/-- The share of the birth at the depth `z`: it falls from `1` and vanishes from `1` on. -/
def sweepWeight (z : ℝ) : ℝ := expNegInvGlue (1 - z) / expNegInvGlue 1

/-- The birth faded out with the depth. -/
def bendSweep (q : Space × ℝ) : ℝ :=
  flat 1 (-1) q.1 - 2 * sweepWeight q.2 * cutoff q.1 * q.1 0

/-- The share is smooth. -/
theorem contDiff_sweepWeight : ContDiff ℝ ∞ sweepWeight :=
  (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)).div_const _

/-- At the top the share is whole. -/
theorem sweepWeight_zero : sweepWeight 0 = 1 := by
  rw [sweepWeight, sub_zero, div_self (expNegInvGlue.pos_of_pos one_pos).ne']

/-- From depth one on there is no share. -/
theorem sweepWeight_of_one_le {z : ℝ} (hz : 1 ≤ z) : sweepWeight z = 0 := by
  rw [sweepWeight, expNegInvGlue.zero_of_nonpos (by linarith), zero_div]

/-- The share falls strictly before depth one. -/
theorem deriv_sweepWeight_neg {z : ℝ} (hz : z < 1) : deriv sweepWeight z < 0 := by
  have hg : HasDerivAt expNegInvGlue ((1 - z)⁻¹ ^ 2 * expNegInvGlue (1 - z)) (1 - z) := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (1 - z)
  have h : HasDerivAt sweepWeight
      ((1 - z)⁻¹ ^ 2 * expNegInvGlue (1 - z) * (-1) / expNegInvGlue 1) z :=
    (hg.comp z ((hasDerivAt_id z).const_sub 1)).div_const _
  rw [h.deriv]
  have := expNegInvGlue.pos_of_pos (show 0 < 1 - z by linarith)
  have := expNegInvGlue.pos_of_pos one_pos
  have : (0 : ℝ) < (1 - z)⁻¹ := inv_pos.2 (by linarith)
  refine div_neg_of_neg_of_pos ?_ (by assumption)
  rw [mul_neg, mul_one, neg_lt_zero]
  positivity

/-- The sweep is smooth. -/
theorem contDiff_bendSweep : ContDiff ℝ ∞ bendSweep :=
  ((contDiff_flat 1 (-1)).comp contDiff_fst).sub
    (((contDiff_const.mul (contDiff_sweepWeight.comp contDiff_snd)).mul
      (contDiff_cutoff.comp contDiff_fst)).mul
      ((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).contDiff.comp contDiff_fst))

/-- At the top the sweep is the birth. -/
theorem bendSweep_zero (p : Space) : bendSweep (p, 0) = height 1 (-1) 0 p := by
  simp [bendSweep, sweepWeight_zero, height, flat, coeff]
  ring

/-- Outside the cut-off and from depth one on the sweep is the regular function. -/
theorem bendSweep_eq_flat {q : Space × ℝ} (hq : 2048 ≤ ‖q.1‖ ^ 2 ∨ 1 ≤ q.2) :
    bendSweep q = flat 1 (-1) q.1 := by
  rcases hq with h | h
  · simp [bendSweep, cutoff_eq_zero h]
  · simp [bendSweep, sweepWeight_of_one_le h]

/-- The derivative of the sweep. -/
theorem fderiv_bendSweep_apply (q v : Space × ℝ) :
    fderiv ℝ bendSweep q v = (q.1 0 ^ 2 + 1 - 2 * sweepWeight q.2 * cutoff q.1) * v.1 0 +
      (2 * q.1 1 * v.1 1 - 2 * q.1 2 * v.1 2) -
        2 * sweepWeight q.2 * q.1 0 * fderiv ℝ cutoff q.1 v.1 -
          2 * deriv sweepWeight q.2 * cutoff q.1 * q.1 0 * v.2 := by
  have hP := fun i => ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt (x := q.1)).comp q
    (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
  have hw : HasFDerivAt (fun q : Space × ℝ => sweepWeight q.2)
      (deriv sweepWeight q.2 • ContinuousLinearMap.snd ℝ Space ℝ) q :=
    ((contDiff_sweepWeight.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt q
      hasFDerivAt_snd
  have hc := ((contDiff_cutoff.differentiable (by simp) q.1).hasFDerivAt).comp q
    (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
  have h := (((((hP 0).pow 3).mul_const (3 : ℝ)⁻¹).add (hP 0)).add
    ((((hP 1).pow 2).const_mul (1 : ℝ)).add (((hP 2).pow 2).const_mul (-1 : ℝ)))).sub
    (((hw.const_mul 2).mul hc).mul (hP 0))
  rw [(h.congr_of_eventuallyEq (Eventually.of_forall fun x => by
    simp [bendSweep, flat, div_eq_mul_inv])).fderiv]
  simp
  ring

/-- The critical point of the sweep is the origin at the depth of the share one half. -/
theorem fderiv_bendSweep_eq_zero_iff (q : Space × ℝ) :
    fderiv ℝ bendSweep q = 0 ↔ q.1 = 0 ∧ sweepWeight q.2 = 1 / 2 := by
  constructor
  · intro h
    have hd := fun v => DFunLike.congr_fun h v
    simp only [fderiv_bendSweep_apply, zero_apply] at hd
    have h0 := hd (EuclideanSpace.single 0 1, 0)
    have h1 := hd (EuclideanSpace.single 1 1, 0)
    have h2 := hd (EuclideanSpace.single 2 1, 0)
    have h3 := hd (0, 1)
    simp at h0 h1 h2 h3
    have hρ := cutoff_mem_Icc q.1
    have hnot : sweepWeight q.2 = 0 ∨ cutoff q.1 = 0 → False := fun hor => by
      rcases hor with e | e
      · simp [e] at h0; nlinarith [sq_nonneg (q.1 0)]
      · have hz : fderiv ℝ cutoff q.1 = 0 := IsLocalMin.fderiv_eq_zero (Eventually.of_forall
          fun y => show cutoff q.1 ≤ cutoff y by rw [e]; exact (cutoff_mem_Icc y).1)
        simp [e, hz] at h0
        nlinarith [sq_nonneg (q.1 0)]
    have hz1 : q.2 < 1 := not_le.1 fun e => hnot (.inl (sweepWeight_of_one_le e))
    have hp0 : q.1 0 = 0 := by
      rcases h3 with ((e | e) | e)
      · exact absurd e (deriv_sweepWeight_neg hz1).ne
      · exact (hnot (.inr e)).elim
      · exact e
    simp [hp0] at h0 h1 h2
    have hp : q.1 = 0 := by ext i; fin_cases i <;> simp [hp0, h1, h2]
    rw [hp, cutoff_eq_one (by simp)] at h0
    exact ⟨hp, by linarith⟩
  · rintro ⟨hp, hw⟩
    refine ContinuousLinearMap.ext fun v => ?_
    rw [fderiv_bendSweep_apply, hp, hw, cutoff_eq_one (by simp)]
    simp

/-- There is one depth of the share one half, between the top and depth one. -/
theorem exists_depth : ∃ z₀ ∈ Ioo (0 : ℝ) 1, sweepWeight z₀ = 1 / 2 ∧
    ∀ z, sweepWeight z = 1 / 2 → z = z₀ := by
  obtain ⟨z₀, hz₀, hw⟩ := intermediate_value_Ioo' (show (0 : ℝ) ≤ 1 by norm_num)
    contDiff_sweepWeight.continuous.continuousOn
    (show (1 / 2 : ℝ) ∈ Ioo (sweepWeight 1) (sweepWeight 0) by
      rw [sweepWeight_zero, sweepWeight_of_one_le le_rfl]; norm_num)
  refine ⟨z₀, hz₀, hw, fun z hz => ?_⟩
  have hz1 : z < 1 := not_le.1 fun e => by rw [sweepWeight_of_one_le e] at hz; norm_num at hz
  have hanti : StrictAntiOn sweepWeight (Iio 1) :=
    strictAntiOn_of_deriv_neg (convex_Iio 1) contDiff_sweepWeight.continuous.continuousOn
      fun x hx => by rw [interior_Iio] at hx; exact deriv_sweepWeight_neg hx
  exact hanti.injOn hz1 hz₀.2 (hz.trans hw.symm)

/-- At the top the depth derivative has the sign of the first coordinate wherever the cut-off is
positive. -/
theorem fderiv_bendSweep_depth (p : Space) :
    fderiv ℝ bendSweep (p, 0) (0, 1) = -2 * deriv sweepWeight 0 * (cutoff p * p 0) := by
  rw [fderiv_bendSweep_apply]
  simp
  ring

/-- At the top it rises downwards at the critical point below and upwards at the one above. -/
theorem fderiv_bendSweep_depth_axisPoint {u : ℝ} (hu : u ^ 2 = 1) :
    fderiv ℝ bendSweep (axisPoint u, 0) (0, 1) = -2 * deriv sweepWeight 0 * u := by
  have hn : ‖axisPoint u‖ ^ 2 ≤ 1024 := by
    simp [axisPoint, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hu]
  rw [fderiv_bendSweep_depth, cutoff_eq_one hn, one_mul]
  simp [axisPoint]

end HandleCalculus.PieceSplitting

end
