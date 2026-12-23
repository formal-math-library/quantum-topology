/-
A homeomorphism of `S² × D²` that is not smooth in the handle of the 0-trace of the unknot.
-/
import Canon.Lemmas.Kirby.ZeroTraceUnknot
import Mathlib.Analysis.Calculus.FDeriv.Norm

/-!
# A twist of `S² × D²` that is not smooth

Over a point `y` of the 2-sphere the disc is turned by the angle whose sine is
`|y₀| max(0, -y₂)`.  The turn is trivial over the northern hemisphere, so the map fixes the ball
of the 0-trace of the unknot; composed with the map of the handle it is continuous and, at the
point `(0, 1/2)` of the handle, not differentiable.

## Main results

* `Kirby.UnknotZeroTrace.twist`: the homeomorphism.
* `Kirby.UnknotZeroTrace.twist_ballMap`: it fixes the ball.
* `Kirby.UnknotZeroTrace.not_contMDiffWithinAt_twist_handleMap`: it spoils the map of the handle.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Module

noncomputable section

namespace Kirby.UnknotZeroTrace

/-- The sine of the angle of the turn over a point of `ℝ³`. -/
def twistSin (y : R3) : ℝ := |y 0| * max 0 (-y 2)

/-- The cosine of the angle of the turn over a point of `ℝ³`. -/
def twistCos (y : R3) : ℝ := √(1 - twistSin y ^ 2)

/-- Over the sphere the sine is at most one in absolute value. -/
theorem twistSin_sq_le {y : R3} (hy : ‖y‖ = 1) : twistSin y ^ 2 ≤ 1 := by
  have h : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three] at hy
    simpa only [Real.norm_eq_abs, sq_abs] using hy
  have h1 : (max 0 (-y 2)) ^ 2 ≤ y 2 ^ 2 := by
    rcases le_total 0 (-y 2) with h2 | h2
    · rw [max_eq_right h2, neg_sq]
    · rw [max_eq_left h2]
      nlinarith [sq_nonneg (y 2)]
  rw [twistSin, mul_pow, sq_abs]
  nlinarith [sq_nonneg (y 1), sq_nonneg (y 2), mul_le_mul_of_nonneg_left h1 (sq_nonneg (y 0))]

/-- The turn of a vector of the plane with the sine `w` and the cosine `c`. -/
def turn (c w : ℝ) (v : R2) : R2 := !₂[c * v 0 - w * v 1, w * v 0 + c * v 1]

/-- A turn keeps the norm. -/
theorem norm_turn {c w : ℝ} (h : c ^ 2 + w ^ 2 = 1) (v : R2) : ‖turn c w v‖ = ‖v‖ := by
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [turn, Real.norm_eq_abs, sq_abs]
  simp
  linear_combination (v 0 ^ 2 + v 1 ^ 2) * h

/-- The turn with the opposite sine undoes a turn. -/
theorem turn_turn {c w : ℝ} (h : c ^ 2 + w ^ 2 = 1) (v : R2) : turn c (-w) (turn c w v) = v := by
  ext i
  fin_cases i <;> simp [turn]
  · linear_combination v 0 * h
  · linear_combination v 1 * h

/-- Over the sphere the squares of cosine and sine add up to one. -/
theorem sq_add_sq {y : R3} (hy : ‖y‖ = 1) : twistCos y ^ 2 + twistSin y ^ 2 = 1 := by
  rw [twistCos, Real.sq_sqrt (by linarith [twistSin_sq_le hy])]
  ring

/-- The turn of the disc over a point of the sphere, with the sign `e` of the sine. -/
def turnDisc (e : ℝ) (he : e ^ 2 = 1) (x : Space) : Disc :=
  Disc.mk (turn (twistCos x.1.1) (e * twistSin x.1.1) x.2.val) (by
    rw [norm_turn (by rw [mul_pow, he, one_mul]; exact sq_add_sq (mem_sphere_zero_iff_norm.1 x.1.2))]
    exact x.2.norm_val_le)

/-- The turned point of the disc depends continuously on the point of `S² × D²`. -/
theorem continuous_turnDisc (e : ℝ) (he : e ^ 2 = 1) : Continuous (turnDisc e he) := by
  rw [Disc.isEmbedding_val.continuous_iff,
    show Disc.val ∘ turnDisc e he =
        fun x : Space => turn (twistCos x.1.1) (e * twistSin x.1.1) x.2.val from
      funext fun x => Disc.val_mk _ _]
  have hy : ∀ i : Fin 3, Continuous fun x : Space => x.1.1 i := fun i =>
    (PiLp.continuous_apply 2 _ i).comp
      (continuous_subtype_val.comp continuous_fst)
  have hv : ∀ i : Fin 2, Continuous fun x : Space => x.2.val i := fun i =>
    (PiLp.continuous_apply 2 _ i).comp
      (Disc.continuous_val.comp continuous_snd)
  have hs : Continuous fun x : Space => twistSin x.1.1 :=
    (hy 0).abs.mul (continuous_const.max (hy 2).neg)
  have hc : Continuous fun x : Space => twistCos x.1.1 :=
    (continuous_const.sub (hs.pow 2)).sqrt
  have he' : Continuous fun x : Space => e * twistSin x.1.1 := continuous_const.mul hs
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (hc.mul (hv 0)).sub (he'.mul (hv 1))
  · exact (he'.mul (hv 0)).add (hc.mul (hv 1))

/-- **The twist**: over every point of the sphere the disc is turned. -/
def twist : Space ≃ₜ Space where
  toFun x := (x.1, turnDisc 1 (by norm_num) x)
  invFun x := (x.1, turnDisc (-1) (by norm_num) x)
  left_inv x := Prod.ext rfl (Disc.ext (by
    simp only [turnDisc, Disc.val_mk, one_mul, neg_mul]
    exact turn_turn (sq_add_sq (mem_sphere_zero_iff_norm.1 x.1.2)) _))
  right_inv x := Prod.ext rfl (Disc.ext (by
    simp only [turnDisc, Disc.val_mk, one_mul, neg_mul]
    have h := turn_turn (w := -twistSin x.1.1) (c := twistCos x.1.1)
      (by rw [neg_sq]; exact sq_add_sq (mem_sphere_zero_iff_norm.1 x.1.2)) x.2.val
    rwa [neg_neg] at h))
  continuous_toFun := continuous_fst.prodMk (continuous_turnDisc 1 (by norm_num))
  continuous_invFun := continuous_fst.prodMk (continuous_turnDisc (-1) (by norm_num))

/-- The twist fixes every point over the northern hemisphere, so it fixes the ball. -/
theorem twist_ballMap {p : R4} (hp : ‖p‖ ≤ 1) : twist (ballMap p) = ballMap p := by
  have h2 : 0 ≤ (ballMap p).1.1 2 := by
    change 0 ≤ capVec 1 (uCoord p) 2
    rw [(capVec_apply _ _).2.2]
    have := pow_le_one₀ (n := 2) (norm_nonneg _) (norm_uCoord_le hp)
    positivity
  have hs : twistSin (ballMap p).1.1 = 0 := by
    rw [twistSin, max_eq_left (by linarith), mul_zero]
  refine Prod.ext rfl (Disc.ext ?_)
  change (turnDisc 1 (by norm_num) (ballMap p)).val = _
  rw [turnDisc, Disc.val_mk, twistCos, hs]
  ext i
  fin_cases i <;> simp [turn]

/-- The handle map followed by the twist is not smooth at the point `(0, 1/2)`, which is not on
the boundary of the handle. -/
theorem not_contMDiffWithinAt_twist_handleMap :
    ¬ ContMDiffWithinAt 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡∂ 2)) ∞ (twist ∘ handleMap)
      (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) (0, 1 / 2) := by
  intro h
  have hmem : closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 ∈ 𝓝 ((0 : ℂ), (1 / 2 : ℂ)) :=
    prod_mem_nhds (closedBall_mem_nhds _ one_pos)
      (Filter.mem_of_superset (isOpen_ball.mem_nhds (by simp; norm_num)) ball_subset_closedBall)
  have hc : DifferentiableAt ℝ (coords ∘ twist ∘ handleMap) (((0 : ℝ) : ℂ), (1 / 2 : ℂ)) := by
    simp only [Complex.ofReal_zero]
    exact mdifferentiableAt_iff_differentiableAt.1
      (((contMDiff_coords _).comp _ (h.contMDiffAt hmem)).mdifferentiableAt (by simp))
  have hline : DifferentiableAt ℝ (fun t : ℝ => ((t : ℂ), (1 / 2 : ℂ))) 0 :=
    Complex.ofRealCLM.differentiableAt.prodMk (differentiableAt_const _)
  have hf : DifferentiableAt ℝ
      (fun t : ℝ => ((coords ∘ twist ∘ handleMap) ((t : ℂ), (1 / 2 : ℂ))).2 1) 0 :=
    (contDiff_piLp_apply (p := 2) (n := ∞) (i := (1 : Fin 2))).differentiable (by simp) _
      |>.comp (0 : ℝ) (differentiableAt_snd.comp (0 : ℝ) (DifferentiableAt.comp (g := coords ∘ twist ∘ handleMap) (0 : ℝ) hc hline))
  set k : ℝ := √(2 / (1 + ‖(1 / 2 : ℂ)‖ ^ 2)) * (1 / 2) with hk
  have hk0 : k ≠ 0 := by rw [hk]; positivity
  have hval : ∀ t ∈ Ioo (-1 : ℝ) 1,
      ((coords ∘ twist ∘ handleMap) ((t : ℂ), (1 / 2 : ℂ))).2 1 =
        k * (2 * (1 - t ^ 2) / (1 + t ^ 2) ^ 2) * |t| := by
    intro t ht
    have hn : 0 < 1 + t ^ 2 := by positivity
    have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hb : ‖stretch (1 / 2 : ℂ)‖ ≤ 1 := norm_stretch_le (by norm_num)
    change (turnDisc 1 (by norm_num) (handleMap _)).val 1 = _
    rw [turnDisc, Disc.val_mk, one_mul]
    obtain ⟨h0, -, h2⟩ := capVec_apply (-1) (t : ℂ)
    have hsin : twistSin (handleMap ((t : ℂ), (1 / 2 : ℂ))).1.1 =
        2 * |t| * (1 - t ^ 2) / (1 + t ^ 2) ^ 2 := by
      change |capVec (-1) (t : ℂ) 0| * max 0 (-capVec (-1) (t : ℂ) 2) = _
      rw [h0, h2, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        max_eq_right (by field_simp; nlinarith), abs_mul, abs_mul, abs_inv,
        abs_of_pos hn, abs_two]
      field_simp
    have hvec : (handleMap ((t : ℂ), (1 / 2 : ℂ))).2.val = stretch (1 / 2 : ℂ) :=
      val_toDisc hb
    rw [hsin, hvec]
    simp [turn, stretch, toPlane, hk]
    ring
  have hden : DifferentiableAt ℝ (fun t : ℝ => k * (2 * (1 - t ^ 2) / (1 + t ^ 2) ^ 2)) 0 := by
    refine DifferentiableAt.const_mul (DifferentiableAt.div ?_ ?_ (by norm_num)) k <;> fun_prop
  have hne : k * (2 * (1 - (0 : ℝ) ^ 2) / (1 + (0 : ℝ) ^ 2) ^ 2) ≠ 0 := by simp [hk0]
  refine not_differentiableAt_abs_zero ((hf.div hden hne).congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos,
    hden.continuousAt.eventually_ne hne] with t ht h0
  simp only [Pi.div_apply]
  rw [hval t ht]
  exact (mul_div_cancel_left₀ |t| h0).symm

end Kirby.UnknotZeroTrace

end
