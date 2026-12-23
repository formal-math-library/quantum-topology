/-
A homeomorphism of Euclidean 3-space for the saddle: the squeeze of the unit ball, made linear
near the origin.
-/
import Canon.Lemmas.Knot.UnorientedSkeinTriple.Squeeze
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The squeeze for the saddle

The homeomorphism `Knot.ballSqueeze` flattens arcs at the unit sphere, but near the origin it
moves a point `p` to about `‖p‖ • p` and is no diffeomorphism there.  The homeomorphism of this
file agrees with it outside the ball of radius `1/2` and is the scaling by `1/8` near the origin.

## Main definitions and results

* `Knot.saddleSqueezeProfile`, `Knot.saddleSqueeze`: the profile and the homeomorphism.
* `Knot.saddleSqueezeFactor`: the factor by which the homeomorphism scales a point of the open unit ball,
  a positive smooth function there.
* `Knot.saddleDefect`: `1 - e²` as a smooth function of the profile `r` at `e`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Knot

/-- The distance from the origin of the image under `Knot.saddleSqueeze` of a point at the
distance `e`: `e / 8` for `e ≤ 1/4`, `Knot.ballProfile e` for `e ≥ 1/2`, and a smooth blend
between. -/
def saddleSqueezeProfile (e : ℝ) : ℝ :=
  (1 - Real.smoothTransition (4 * e - 1)) * (e / 8) +
    Real.smoothTransition (4 * e - 1) * ballProfile e

/-- The saddle profile is `e / 8` for `e ≤ 1/4`. -/
theorem saddleSqueezeProfile_of_le {e : ℝ} (h : e ≤ 1 / 4) : saddleSqueezeProfile e = e / 8 := by
  rw [saddleSqueezeProfile, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The saddle profile is the squeeze profile for `e ≥ 1/2`. -/
theorem saddleSqueezeProfile_of_half_le {e : ℝ} (h : 1 / 2 ≤ e) : saddleSqueezeProfile e = ballProfile e := by
  rw [saddleSqueezeProfile, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The saddle profile vanishes at `0`. -/
theorem saddleSqueezeProfile_zero : saddleSqueezeProfile 0 = 0 := by
  rw [saddleSqueezeProfile_of_le (by norm_num), zero_div]

/-- The squeeze profile is strictly increasing on the non-negative reals. -/
theorem ballProfile_lt {x y : ℝ} (hx : 0 ≤ x) (h : x < y) : ballProfile x < ballProfile y := by
  rcases lt_or_ge y 1 with hy | hy
  · rw [ballProfile_of_lt_one hx (h.trans hy), ballProfile_of_lt_one (hx.trans h.le) hy,
      sub_lt_sub_iff_left]
    have h1 : 0 < 1 - y ^ 2 := by nlinarith
    have h2 : Real.log (1 - y ^ 2) < Real.log (1 - x ^ 2) := Real.log_lt_log h1 (by nlinarith)
    have h3 : Real.log (1 - x ^ 2) ≤ 0 :=
      Real.log_nonpos (by nlinarith) (by nlinarith [sq_nonneg x])
    exact inv_strictAnti₀ (by linarith) (by linarith)
  · rw [ballProfile_of_one_le hy]
    rcases lt_or_ge x 1 with hx1 | hx1
    · exact (ballProfile_mem_Ico hx hx1).2.trans_le hy
    · rwa [ballProfile_of_one_le hx1]

/-- From `1/4` on the squeeze profile is at least an eighth of the distance. -/
theorem div_eight_le_ballProfile {y : ℝ} (h : 1 / 4 ≤ y) : y / 8 ≤ ballProfile y := by
  rcases lt_or_ge y 1 with hy | hy
  · rw [ballProfile_of_lt_one (by linarith) hy]
    have h1 : 0 < 1 - y ^ 2 := by nlinarith
    have h2 : Real.log (1 - y ^ 2) ≤ -(y ^ 2) :=
      le_trans (Real.log_le_sub_one_of_pos h1) (by linarith)
    have h3 : (1 - Real.log (1 - y ^ 2))⁻¹ ≤ (1 + y ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    have h4 : (1 + y ^ 2)⁻¹ ≤ 1 - y / 8 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hy.le)]
    linarith
  · rw [ballProfile_of_one_le hy]
    linarith

/-- The saddle profile is strictly increasing. -/
theorem strictMono_saddleSqueezeProfile : StrictMono saddleSqueezeProfile := by
  intro x y h
  set a := Real.smoothTransition (4 * x - 1) with ha
  set b := Real.smoothTransition (4 * y - 1) with hb
  rcases le_or_gt y (1 / 4) with hy | hy
  · rw [saddleSqueezeProfile_of_le hy, saddleSqueezeProfile_of_le (h.le.trans hy)]
    linarith
  have hab : a ≤ b := Real.smoothTransition.monotone (by linarith)
  have ha0 : 0 ≤ a := Real.smoothTransition.nonneg _
  have ha1 : a ≤ 1 := Real.smoothTransition.le_one _
  have hB := div_eight_le_ballProfile hy.le
  have step : (1 - a) * (y / 8) + a * ballProfile y ≤ saddleSqueezeProfile y := by
    rw [saddleSqueezeProfile, ← hb]
    nlinarith
  refine lt_of_lt_of_le ?_ step
  rw [saddleSqueezeProfile, ← ha]
  rcases le_or_gt x (1 / 4) with hx | hx
  · have : a = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [this]
    linarith
  · have hlt := ballProfile_lt (by linarith) h
    rcases ha0.eq_or_lt with h0 | h0
    · rw [← h0]
      linarith
    · nlinarith [mul_lt_mul_of_pos_left hlt h0,
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h.le (by norm_num : (0 : ℝ) ≤ 8))
          (sub_nonneg.2 ha1)]

/-- The saddle profile is continuous. -/
theorem continuous_saddleSqueezeProfile : Continuous saddleSqueezeProfile := by
  have h1 : Continuous fun e : ℝ => Real.smoothTransition (4 * e - 1) :=
    Real.smoothTransition.continuous.comp (by fun_prop)
  exact ((continuous_const.sub h1).mul (continuous_id.div_const 8)).add
    (h1.mul continuous_ballProfile)

/-- The saddle profile takes every real value. -/
theorem surjective_saddleSqueezeProfile : Function.Surjective saddleSqueezeProfile := by
  refine continuous_saddleSqueezeProfile.surjective ?_ ?_
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with e he
    rw [saddleSqueezeProfile_of_half_le (by linarith), ballProfile_of_one_le he, id]
  · refine (tendsto_id.atBot_div_const (by norm_num : (0 : ℝ) < 8)).congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with e he
    rw [saddleSqueezeProfile_of_le (by linarith), id]

/-- The saddle profile as a homeomorphism of the line. -/
def saddleProfileHomeo : ℝ ≃ₜ ℝ :=
  (strictMono_saddleSqueezeProfile.orderIsoOfSurjective _ surjective_saddleSqueezeProfile).toHomeomorph

/-- The homeomorphism of the line is the saddle profile. -/
theorem saddleProfileHomeo_apply (e : ℝ) : saddleProfileHomeo e = saddleSqueezeProfile e := rfl

/-- The inverse of the saddle profile vanishes at `0`. -/
theorem saddleProfileHomeo_symm_zero : saddleProfileHomeo.symm 0 = 0 :=
  saddleProfileHomeo.injective (by
    rw [Homeomorph.apply_symm_apply, saddleProfileHomeo_apply, saddleSqueezeProfile_zero])

/-- The saddle profile is non-negative on the non-negative reals. -/
theorem saddleSqueezeProfile_nonneg {e : ℝ} (h : 0 ≤ e) : 0 ≤ saddleSqueezeProfile e := by
  rw [← saddleSqueezeProfile_zero]
  exact strictMono_saddleSqueezeProfile.monotone h

/-- The inverse of the saddle profile is non-negative on the non-negative reals. -/
theorem saddleProfileHomeo_symm_nonneg {r : ℝ} (h : 0 ≤ r) : 0 ≤ saddleProfileHomeo.symm r :=
  strictMono_saddleSqueezeProfile.le_iff_le.1 (by
    rw [saddleSqueezeProfile_zero, ← saddleProfileHomeo_apply, Homeomorph.apply_symm_apply]
    exact h)

/-- The homeomorphism of `ℝ³` that moves a point at the distance `e` from the origin along its ray
to the distance `Knot.saddleSqueezeProfile e`. -/
def saddleSqueeze : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun := radialMap saddleSqueezeProfile
  invFun := radialMap saddleProfileHomeo.symm
  left_inv := radialMap_radialMap saddleProfileHomeo_symm_zero (fun _ h => saddleSqueezeProfile_nonneg h)
    fun e _ => saddleProfileHomeo.symm_apply_apply e
  right_inv := radialMap_radialMap saddleSqueezeProfile_zero
    (fun _ h => saddleProfileHomeo_symm_nonneg h)
    fun e _ => saddleProfileHomeo.apply_symm_apply e
  continuous_toFun := continuous_radialMap continuous_saddleSqueezeProfile saddleSqueezeProfile_zero
  continuous_invFun := continuous_radialMap saddleProfileHomeo.symm.continuous
    saddleProfileHomeo_symm_zero

/-- The saddle squeeze moves a point along its ray to the distance given by the saddle profile. -/
theorem saddleSqueeze_apply (p : EuclideanSpace ℝ (Fin 3)) :
    saddleSqueeze p = (saddleSqueezeProfile ‖p‖ * ‖p‖⁻¹) • p := rfl

/-- The distance of the image under the saddle squeeze. -/
theorem norm_saddleSqueeze (p : EuclideanSpace ℝ (Fin 3)) :
    ‖saddleSqueeze p‖ = saddleSqueezeProfile ‖p‖ := by
  by_cases hp : p = 0
  · subst hp
    simp [saddleSqueeze_apply, saddleSqueezeProfile_zero]
  · exact (norm_radialMap hp).trans (abs_of_nonneg (saddleSqueezeProfile_nonneg (norm_nonneg p)))

/-- The saddle squeeze is the ball squeeze outside the ball of radius `1/2`. -/
theorem saddleSqueeze_eq_ballSqueeze {p : EuclideanSpace ℝ (Fin 3)} (h : 1 / 2 ≤ ‖p‖) :
    saddleSqueeze p = ballSqueeze p := by
  rw [saddleSqueeze_apply, ballSqueeze_apply, saddleSqueezeProfile_of_half_le h]

/-- The saddle squeeze fixes the points of norm at least `1`. -/
theorem saddleSqueeze_of_one_le_norm {p : EuclideanSpace ℝ (Fin 3)} (h : 1 ≤ ‖p‖) :
    saddleSqueeze p = p := by
  rw [saddleSqueeze_eq_ballSqueeze (by linarith), ballSqueeze_of_one_le_norm h]

/-- The saddle squeeze commutes with linear isometries. -/
theorem saddleSqueeze_map (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3)) : saddleSqueeze (R p) = R (saddleSqueeze p) := by
  rw [saddleSqueeze_apply, saddleSqueeze_apply, R.norm_map, map_smul]

/-- The saddle squeeze maps the open unit ball into itself. -/
theorem norm_saddleSqueeze_lt_one {p : EuclideanSpace ℝ (Fin 3)} (h : ‖p‖ < 1) :
    ‖saddleSqueeze p‖ < 1 := by
  rw [norm_saddleSqueeze]
  refine lt_of_lt_of_eq (strictMono_saddleSqueezeProfile h) ?_
  rw [saddleSqueezeProfile_of_half_le (by norm_num), ballProfile_of_one_le le_rfl]

/-- The saddle squeeze maps the closed unit ball into itself. -/
theorem norm_saddleSqueeze_le_one {p : EuclideanSpace ℝ (Fin 3)} (h : ‖p‖ ≤ 1) :
    ‖saddleSqueeze p‖ ≤ 1 := by
  rcases h.lt_or_eq with h | h
  · exact (norm_saddleSqueeze_lt_one h).le
  · rw [saddleSqueeze_of_one_le_norm h.ge, h]

/-! ### The factor -/

/-- The factor by which the saddle squeeze scales a point of the open unit ball. -/
def saddleSqueezeFactor (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if p = 0 then 1 / 8 else saddleSqueezeProfile ‖p‖ * ‖p‖⁻¹

/-- The saddle squeeze is the scaling by `Knot.saddleSqueezeFactor`. -/
theorem saddleSqueeze_eq_smul (p : EuclideanSpace ℝ (Fin 3)) :
    saddleSqueeze p = saddleSqueezeFactor p • p := by
  by_cases hp : p = 0
  · simp [saddleSqueeze_apply, hp]
  · rw [saddleSqueeze_apply, saddleSqueezeFactor, if_neg hp]

/-- The factor is positive. -/
theorem saddleSqueezeFactor_pos (p : EuclideanSpace ℝ (Fin 3)) : 0 < saddleSqueezeFactor p := by
  unfold saddleSqueezeFactor
  split
  · norm_num
  · rename_i hp
    have h : 0 < ‖p‖ := norm_pos_iff.2 hp
    refine mul_pos ?_ (inv_pos.2 h)
    rw [← saddleSqueezeProfile_zero]
    exact strictMono_saddleSqueezeProfile h

/-- The factor is smooth on the open unit ball. -/
theorem contDiffAt_saddleSqueezeFactor {p : EuclideanSpace ℝ (Fin 3)} (h : ‖p‖ < 1) :
    ContDiffAt ℝ ∞ saddleSqueezeFactor p := by
  by_cases hp : p = 0
  · subst hp
    refine (contDiffAt_const (c := (1 / 8 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 3))
      (by norm_num : (0 : ℝ) < 1 / 4)] with q hq
    rw [mem_ball_zero_iff] at hq
    unfold saddleSqueezeFactor
    split
    · rfl
    · rename_i hq0
      rw [saddleSqueezeProfile_of_le hq.le]
      field_simp [norm_ne_zero_iff.2 hq0]
  · have hn : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) => ‖q‖) p := contDiffAt_norm ℝ hp
    have h1 : 0 < 1 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
    have hl : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) => Real.log (1 - ‖q‖ ^ 2)) p :=
      (contDiffAt_const.sub (hn.pow 2)).log h1.ne'
    have h2 : Real.log (1 - ‖p‖ ^ 2) ≤ 0 := Real.log_nonpos h1.le (by nlinarith [sq_nonneg ‖p‖])
    have hB : ContDiffAt ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin 3) => 1 - (1 - Real.log (1 - ‖q‖ ^ 2))⁻¹) p :=
      contDiffAt_const.sub ((contDiffAt_const.sub hl).inv (by linarith))
    have hs : ContDiffAt ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin 3) => Real.smoothTransition (4 * ‖q‖ - 1)) p :=
      (Real.smoothTransition.contDiff.contDiffAt).comp p
        ((contDiffAt_const.mul hn).sub contDiffAt_const)
    refine (((((contDiffAt_const (c := (1 : ℝ))).sub hs).mul (hn.div_const 8)).add
      (hs.mul hB)).mul
      (hn.inv (norm_ne_zero_iff.2 hp))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hp,
      (isOpen_lt continuous_norm continuous_const).mem_nhds h] with q hq hq1
    rw [saddleSqueezeFactor, if_neg hq, saddleSqueezeProfile, ballProfile_of_lt_one (norm_nonneg q) hq1]
    rfl

/-! ### The defect -/

/-- The number `1 - e²` as a function of the squeeze profile `r` at `e`: `exp (1 - 1/(1 - r))` for
`r < 1` and `0` for `r ≥ 1`. -/
def saddleDefect (r : ℝ) : ℝ := Real.exp 1 * expNegInvGlue (1 - r)

/-- The defect is smooth. -/
theorem contDiff_saddleDefect : ContDiff ℝ ∞ saddleDefect :=
  contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

/-- The defect vanishes from `1` on. -/
theorem saddleDefect_of_one_le {r : ℝ} (h : 1 ≤ r) : saddleDefect r = 0 := by
  rw [saddleDefect, expNegInvGlue.zero_of_nonpos (by linarith), mul_zero]

/-- The defect is non-negative. -/
theorem saddleDefect_nonneg (r : ℝ) : 0 ≤ saddleDefect r :=
  mul_nonneg (Real.exp_pos 1).le (expNegInvGlue.nonneg _)

/-- The defect is positive below `1`. -/
theorem saddleDefect_pos {r : ℝ} (h : r < 1) : 0 < saddleDefect r :=
  mul_pos (Real.exp_pos 1) (expNegInvGlue.pos_of_pos (by linarith))

/-- From `3/4` on the defect is less than `1/8`. -/
theorem saddleDefect_lt {r : ℝ} (h : 3 / 4 < r) : saddleDefect r < 1 / 8 := by
  have hm : expNegInvGlue (1 - r) ≤ expNegInvGlue (1 / 4) :=
    expNegInvGlue.monotone (by linarith)
  have he : expNegInvGlue (1 / 4) = Real.exp (-4) := by
    rw [expNegInvGlue, if_neg (by norm_num)]
    norm_num
  have h3 : (8 : ℝ) < Real.exp 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ < Real.exp 1 ^ 3 := pow_lt_pow_left₀
          (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]) (by norm_num)
          three_ne_zero
  calc saddleDefect r ≤ Real.exp 1 * Real.exp (-4) :=
        mul_le_mul_of_nonneg_left (hm.trans he.le) (Real.exp_pos 1).le
    _ = (Real.exp 3)⁻¹ := by rw [← Real.exp_add, ← Real.exp_neg]; norm_num
    _ < 1 / 8 := by rw [one_div]; exact inv_strictAnti₀ (by norm_num) h3

/-- A point at the distance `e` from the origin that the squeeze takes to a distance between
`3/4` and `1` has `e² = 1 - Knot.saddleDefect r`. -/
theorem sq_eq_of_saddleSqueezeProfile_eq {e r : ℝ} (h : saddleSqueezeProfile e = r) (hr : 3 / 4 < r)
    (hr1 : r < 1) : e ^ 2 = 1 - saddleDefect r := by
  have hd := saddleDefect_lt hr
  have hb : ballProfileInv r = √(1 - saddleDefect r) := by
    rw [ballProfileInv, max_eq_right hr1.le, one_mul, saddleDefect]
  have h2 : 1 / 2 ≤ ballProfileInv r := by
    rw [hb, Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have h3 : e = ballProfileInv r := by
    refine strictMono_saddleSqueezeProfile.injective ?_
    rw [h, saddleSqueezeProfile_of_half_le h2, ballProfile_ballProfileInv (by linarith)]
  rw [h3, hb, Real.sq_sqrt (by linarith)]

/-- A point at the distance `√(1 - Knot.saddleDefect r)` is taken to the distance `r`, for `r`
between `3/4` and `1`. -/
theorem saddleSqueezeProfile_eq_of_sq {e r : ℝ} (he : 0 ≤ e) (h : e ^ 2 = 1 - saddleDefect r)
    (hr : 3 / 4 < r) (hr1 : r < 1) : saddleSqueezeProfile e = r := by
  obtain ⟨e', he'⟩ := surjective_saddleSqueezeProfile r
  have h' := sq_eq_of_saddleSqueezeProfile_eq he' hr hr1
  have he'0 : 0 ≤ e' := strictMono_saddleSqueezeProfile.le_iff_le.1 (by
    rw [saddleSqueezeProfile_zero, he']
    linarith)
  have : e = e' := (pow_left_inj₀ he he'0 two_ne_zero).1 (h.trans h'.symm)
  rw [this, he']

end Knot
