import Canon.Lemmas.HigherFusion.GappedBoundary.DiscChart
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bending the cap into a collar of the circle

The part of the cap at positive height is a thickened disc.  A family bends it: at the end the
height `x₀` is also the coordinate of the direction `1`, and the outer part of the disc has gone
to the product of the unit circle of two further coordinates with a half-interval, so that
cutting in the direction `1` leaves the collar of the circle.

## Main definitions

* `HigherFusion.Bend.chart`: the chart of the family.

## Main results

* `HigherFusion.Bend.isCell_bend`, `HigherFusion.Bend.isCell_collar`
* `HigherFusion.Bend.frame_one`: the frame on the collar.
-/

open CategoryTheory Simplicial Opposite
open scoped ContDiff Topology

noncomputable section

namespace HigherFusion.Bend

open HigherCat HigherBord CobordismProgram BdryChart Snake Cap

/-- A smooth function which vanishes on the negative half-line and grows linearly. -/
def ramp (x : ℝ) : ℝ := x * expNegInvGlue x

/-- The ramp is smooth. -/
theorem contDiff_ramp : ContDiff ℝ ∞ ramp := contDiff_id.mul expNegInvGlue.contDiff

/-- The ramp vanishes on the negative half-line. -/
theorem ramp_of_nonpos {x : ℝ} (h : x ≤ 0) : ramp x = 0 := by
  rw [ramp, expNegInvGlue.zero_of_nonpos h, mul_zero]

/-- The ramp is nonnegative. -/
theorem ramp_nonneg (x : ℝ) : 0 ≤ ramp x := by
  rcases le_total x 0 with h | h
  · exact (ramp_of_nonpos h).ge
  · exact mul_nonneg h (expNegInvGlue.nonneg x)

/-- The ramp is at most `1` up to `1`. -/
theorem ramp_le_one {x : ℝ} (h : x ≤ 1) : ramp x ≤ 1 := by
  rcases le_or_gt x 0 with h' | h'
  · exact (ramp_of_nonpos h').trans_le zero_le_one
  · refine mul_le_one₀ h (expNegInvGlue.nonneg x) ?_
    simp [expNegInvGlue, h'.not_ge, h'.le]

/-- `exp (-x⁻¹)` is at least `1/3` from `1` on. -/
theorem third_le_exp {x : ℝ} (h : 1 ≤ x) : 1 / 3 ≤ Real.exp (-x⁻¹) := by
  refine le_trans ?_ (Real.exp_le_exp.2 (neg_le_neg (inv_le_one_of_one_le₀ h)))
  rw [Real.exp_neg, one_div]
  exact (inv_le_inv₀ (by norm_num) (Real.exp_pos 1)).2 Real.exp_one_lt_three.le

/-- The ramp grows at least linearly. -/
theorem third_le_ramp {x : ℝ} (h : 1 ≤ x) : x / 3 ≤ ramp x := by
  rw [ramp, expNegInvGlue, if_neg (by linarith)]
  nlinarith [third_le_exp h]

/-- The slope of the ramp is at least `1/3` from `1` on. -/
theorem third_le_deriv_ramp {x : ℝ} (h : 1 ≤ x) : 1 / 3 ≤ deriv ramp x := by
  have h0 : 0 < x := by linarith
  have hd := ((hasDerivAt_id x).mul (hasDerivAt_inv h0.ne').neg.exp).congr_of_eventuallyEq
    (f₁ := ramp) <| by
      filter_upwards [lt_mem_nhds h0] with y hy
      simp [ramp, expNegInvGlue, hy.not_ge]
  rw [hd.deriv]
  have := third_le_exp h
  have := mul_nonneg (Real.exp_nonneg (-x⁻¹)) (inv_nonneg.2 h0.le)
  simp
  field_simp at *
  nlinarith [Real.exp_nonneg (-x⁻¹)]

/-- A smooth function equal to `1` near `0` and to the identity from `1` on. -/
def spread (x : ℝ) : ℝ := 1 + (x - 1) * Real.smoothTransition (2 * x - 1)

/-- It is smooth. -/
theorem contDiff_spread : ContDiff ℝ ∞ spread :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop)))

/-- It is the identity from `1` on. -/
theorem spread_of_one_le {x : ℝ} (h : 1 ≤ x) : spread x = x := by
  rw [spread, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- It dominates the identity. -/
theorem le_spread (x : ℝ) : x ≤ spread x := by
  rcases le_total 1 x with h | h
  · exact (spread_of_one_le h).ge
  · have := mul_le_mul_of_nonpos_left (Real.smoothTransition.le_one (2 * x - 1)) (sub_nonpos.2 h)
    rw [spread]
    linarith

/-- It is positive. -/
theorem spread_pos (x : ℝ) : 0 < spread x := by
  rcases lt_or_ge 0 x with h | h
  · exact h.trans_le (le_spread x)
  · rw [spread, Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp

/-- The factor which takes the outer part of the disc to the unit circle. -/
def shrink (x : ℝ) : ℝ := (Real.sqrt (spread x))⁻¹

/-- The factor is smooth. -/
theorem contDiff_shrink : ContDiff ℝ ∞ shrink :=
  (contDiff_spread.sqrt fun x => (spread_pos x).ne').inv fun x =>
    (Real.sqrt_pos.2 (spread_pos x)).ne'

/-- The family. -/
def pos (q : ℝ × (Fin 3 → ℝ)) : (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  (![cap q.2, q.1 * ((q.2 0 + 1) * shrink (radiusSq q.2)), q.1 * (q.2 1 * shrink (radiusSq q.2))],
    ![(1 - q.1) * (q.2 0 + 1) - 1,
      (1 - q.1) * (q.2 1 - 3 * ramp (radiusSq q.2 - 4)) + q.1 * cap q.2, q.2 2])

/-- Its left inverse. -/
def coord (q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) : Fin 3 → ℝ :=
  ![((1 - q.1) * (q.2.2 0 + 1) + q.1 * (q.2.1 1 * Real.sqrt (spread ((2 - q.2.1 0) ^ 2 - 1)))) /
      (q.1 ^ 2 + (1 - q.1) ^ 2) - 1,
    ((1 - q.1) * (q.2.2 1 - q.1 * q.2.1 0 + (1 - q.1) * (3 * ramp ((2 - q.2.1 0) ^ 2 - 1 - 4))) +
        q.1 * (q.2.1 2 * Real.sqrt (spread ((2 - q.2.1 0) ^ 2 - 1)))) /
      (q.1 ^ 2 + (1 - q.1) ^ 2),
    q.2.2 2]

/-- The squared distance is smooth. -/
theorem contDiff_radiusSq : ContDiff ℝ ∞ radiusSq := by
  unfold radiusSq
  fun_prop

/-- The family is smooth. -/
theorem contDiff_pos : ContDiff ℝ ∞ pos := by
  have hr : ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → ℝ) => shrink (radiusSq q.2) :=
    contDiff_shrink.comp (contDiff_radiusSq.comp contDiff_snd)
  have hc : ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → ℝ) => cap q.2 := contDiff_cap.comp contDiff_snd
  have hf : ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → ℝ) => ramp (radiusSq q.2 - 4) :=
    contDiff_ramp.comp ((contDiff_radiusSq.comp contDiff_snd).sub contDiff_const)
  have hp : ∀ i, ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → ℝ) => q.2 i := fun i =>
    (contDiff_apply ℝ ℝ i).comp contDiff_snd
  refine ContDiff.prodMk (contDiff_pi.2 fun i => ?_) (contDiff_pi.2 fun i => ?_)
  · fin_cases i
    · exact hc
    · exact contDiff_fst.mul (((hp 0).add contDiff_const).mul hr)
    · exact contDiff_fst.mul ((hp 1).mul hr)
  · fin_cases i
    · exact ((contDiff_const.sub contDiff_fst).mul ((hp 0).add contDiff_const)).sub contDiff_const
    · exact ((contDiff_const.sub contDiff_fst).mul ((hp 1).sub (contDiff_const.mul hf))).add
        (contDiff_fst.mul hc)
    · exact hp 2

/-- The left inverse is smooth. -/
theorem contDiff_coord : ContDiff ℝ ∞ coord := by
  have hden : ∀ q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ), q.1 ^ 2 + (1 - q.1) ^ 2 ≠ 0 := fun q =>
    ne_of_gt (by nlinarith [sq_nonneg (2 * q.1 - 1)])
  have hs : ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      Real.sqrt (spread ((2 - q.2.1 0) ^ 2 - 1)) :=
    (contDiff_spread.comp (by fun_prop)).sqrt fun q => (spread_pos _).ne'
  have hf : ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      ramp ((2 - q.2.1 0) ^ 2 - 1 - 4) := contDiff_ramp.comp (by fun_prop)
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact ((((contDiff_const.sub contDiff_fst).mul (by fun_prop)).add
      (contDiff_fst.mul ((by fun_prop : ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
        q.2.1 1).mul hs))).div (by fun_prop) hden).sub contDiff_const
  · exact ((((contDiff_const.sub contDiff_fst).mul ((by fun_prop : ContDiff ℝ ∞
      fun q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) => q.2.2 1 - q.1 * q.2.1 0).add
        ((contDiff_const.sub contDiff_fst).mul (contDiff_const.mul hf))))).add
      (contDiff_fst.mul ((by fun_prop : ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
        q.2.1 2).mul hs))).div (by fun_prop) hden
  · show ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) => q.2.2 2
    fun_prop

/-- The left inverse is one. -/
theorem coord_pos (q : ℝ × (Fin 3 → ℝ)) : coord (q.1, pos q) = q.2 := by
  have hden : q.1 ^ 2 + (1 - q.1) ^ 2 ≠ 0 := ne_of_gt (by nlinarith [sq_nonneg (2 * q.1 - 1)])
  have hρ : (2 - cap q.2) ^ 2 - 1 = radiusSq q.2 := by
    rw [cap, sub_sub_cancel, Real.sq_sqrt (by linarith [radiusSq_nonneg q.2])]
    ring
  have hs : shrink (radiusSq q.2) * Real.sqrt (spread (radiusSq q.2)) = 1 :=
    inv_mul_cancel₀ (Real.sqrt_pos.2 (spread_pos _)).ne'
  funext i
  fin_cases i <;> simp [coord, pos, hρ]
  · rw [sub_eq_iff_eq_add, div_eq_iff hden]
    linear_combination q.1 ^ 2 * (q.2 0 + 1) * hs
  · rw [div_eq_iff hden]
    linear_combination q.1 ^ 2 * q.2 1 * hs

/-- The scaling of the axes `0` and `1` of the frame. -/
def scaleA (s ρ : ℝ) : ℝ := 1 - s + s * ((1 + max ρ 1) / Real.sqrt (max ρ 1))

/-- The scaling of the axis `2` and of the last vector of the frame. -/
def scaleB (s ρ : ℝ) : ℝ := 1 - s + s * ((1 + max ρ 1) / max ρ 1)

/-- The first scaling is positive at times in `[0, 1]`. -/
theorem scaleA_pos {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ρ : ℝ) : 0 < scaleA s ρ := by
  have hm : 1 ≤ max ρ 1 := le_max_right ρ 1
  have h : 0 < (1 + max ρ 1) / Real.sqrt (max ρ 1) :=
    div_pos (by linarith) (Real.sqrt_pos.2 (by linarith))
  rcases hs.2.eq_or_lt with rfl | h'
  · simp [scaleA, h]
  · have := mul_nonneg hs.1 h.le
    rw [scaleA]
    linarith

/-- The second scaling is positive at times in `[0, 1]`. -/
theorem scaleB_pos {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ρ : ℝ) : 0 < scaleB s ρ := by
  have hm : 1 ≤ max ρ 1 := le_max_right ρ 1
  have h : 0 < (1 + max ρ 1) / max ρ 1 := div_pos (by linarith) (by linarith)
  rcases hs.2.eq_or_lt with rfl | h'
  · simp [scaleB, h]
  · have := mul_nonneg hs.1 h.le
    rw [scaleB]
    linarith

/-- The basis: that of the field of the cap, rescaled. -/
def basis (q : ℝ × (Fin 3 → ℝ)) : Fin 3 → Fin 3 → ℝ :=
  fieldBasis (scaleA (Set.projIcc 0 1 zero_le_one q.1) (radiusSq q.2))
    (scaleB (Set.projIcc 0 1 zero_le_one q.1) (radiusSq q.2))
    (scaleB (Set.projIcc 0 1 zero_le_one q.1) (radiusSq q.2)) (capField q.2)

/-- The basis is continuous. -/
theorem continuous_basis : Continuous basis := by
  have hc : Continuous fun q : ℝ × (Fin 3 → ℝ) => (Set.projIcc (0 : ℝ) 1 zero_le_one q.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)
  have hm : Continuous fun q : ℝ × (Fin 3 → ℝ) => max (radiusSq q.2) 1 :=
    (contDiff_radiusSq.continuous.comp continuous_snd).max continuous_const
  have hne : ∀ q : ℝ × (Fin 3 → ℝ), max (radiusSq q.2) 1 ≠ 0 := fun q =>
    (zero_lt_one.trans_le (le_max_right _ _)).ne'
  have hA : Continuous fun q : ℝ × (Fin 3 → ℝ) =>
      scaleA (Set.projIcc 0 1 zero_le_one q.1) (radiusSq q.2) :=
    (continuous_const.sub hc).add (hc.mul ((continuous_const.add hm).div
      (Real.continuous_sqrt.comp hm) fun q =>
        (Real.sqrt_pos.2 (zero_lt_one.trans_le (le_max_right _ _))).ne'))
  have hB : Continuous fun q : ℝ × (Fin 3 → ℝ) =>
      scaleB (Set.projIcc 0 1 zero_le_one q.1) (radiusSq q.2) :=
    (continuous_const.sub hc).add (hc.mul ((continuous_const.add hm).div hm hne))
  exact continuous_fieldBasis.comp (hA.prodMk (hB.prodMk (hB.prodMk
    (continuous_capField.comp continuous_snd))))

/-- The chart of the bend. -/
def chart : BdryChart 2 2 where
  pos := pos
  coord := coord
  basis := basis
  contDiff_pos := contDiff_pos
  contDiff_coord := contDiff_coord
  coord_pos := coord_pos
  continuous_basis := continuous_basis
  linearIndependent_basis _ := linearIndependent_fieldBasis (scaleA_pos (Subtype.prop _) _)
    (scaleB_pos (Subtype.prop _) _) (scaleB_pos (Subtype.prop _) _) (capField_not_down _)

/-- The derivative of the squared distance along a vector. -/
def radiusDot (p v : Fin 3 → ℝ) : ℝ := 2 * (p 0 + 1) * v 0 + 2 * p 1 * v 1

/-- The derivative of the family. -/
theorem deriv_chart (s : ℝ) (p v : Fin 3 → ℝ) :
    chart.deriv (s, p) v =
      (![∑ i, capGrad p i * v i,
          s * (v 0 * shrink (radiusSq p) +
            (p 0 + 1) * (deriv shrink (radiusSq p) * radiusDot p v)),
          s * (v 1 * shrink (radiusSq p) + p 1 * (deriv shrink (radiusSq p) * radiusDot p v))],
        ![(1 - s) * v 0,
          (1 - s) * (v 1 - 3 * (deriv ramp (radiusSq p - 4) * radiusDot p v)) +
            s * ∑ i, capGrad p i * v i,
          v 2]) := by
  refine deriv_apply_eq _ ?_
  have e : ∀ i, HasDerivAt (fun ε : ℝ => p i + ε * v i) (v i) 0 := fun i =>
    (hasDerivAt_mul_const (v i)).const_add (p i)
  have hr : HasDerivAt (fun ε : ℝ => radiusSq (p + ε • v)) (radiusDot p v) 0 := by
    refine (((e 0).add_const 1).pow 2 |>.add ((e 1).pow 2)).congr_of_eventuallyEq
      (.of_forall fun ε => ?_) |>.congr_deriv ?_
    · simp [radiusSq]
    · simp [radiusDot]
  have hr0 : radiusSq (p + (0 : ℝ) • v) = radiusSq p := by simp
  have hs : HasDerivAt (fun ε : ℝ => shrink (radiusSq (p + ε • v)))
      (deriv shrink (radiusSq p) * radiusDot p v) 0 :=
    ((contDiff_shrink.differentiable (by simp) _).hasDerivAt.comp 0 hr).congr_deriv (by rw [hr0])
  have hf : HasDerivAt (fun ε : ℝ => ramp (radiusSq (p + ε • v) - 4))
      (deriv ramp (radiusSq p - 4) * radiusDot p v) 0 :=
    ((contDiff_ramp.differentiable (by simp) _).hasDerivAt.comp 0
      (hr.sub_const 4)).congr_deriv (by rw [hr0])
  have hc := hasDerivAt_cap p v
  refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun i => ?_) (hasDerivAt_pi.2 fun i => ?_)
  · fin_cases i
    · exact hc
    · refine ((((e 0).add_const 1).mul hs).const_mul s).congr_deriv ?_
      simp
    · refine (((e 1).mul hs).const_mul s).congr_deriv ?_
      simp
  · fin_cases i
    · exact (((e 0).add_const 1).const_mul (1 - s)).sub_const 1
    · exact (((e 1).sub (hf.const_mul 3)).const_mul (1 - s)).add (hc.const_mul s)
    · exact e 2

/-- The cap is at most `1`. -/
theorem cap_le_one (p : Fin 3 → ℝ) : cap p ≤ 1 := by
  have : 1 ≤ Real.sqrt (1 + radiusSq p) :=
    Real.one_le_sqrt.2 (by linarith [radiusSq_nonneg p])
  rw [cap]
  linarith

/-- The coordinate of the direction `1` stays below `5`. -/
theorem pos_one_le {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (p : Fin 3 → ℝ) :
    (pos (s, p)).2 1 ≤ 5 := by
  have hρ : p 1 ^ 2 ≤ radiusSq p := by unfold radiusSq; nlinarith [sq_nonneg (p 0 + 1)]
  have hA : p 1 - 3 * ramp (radiusSq p - 4) ≤ 5 := by
    rcases le_or_gt (radiusSq p) 5 with h | h
    · nlinarith [ramp_nonneg (radiusSq p - 4), sq_nonneg (p 1 - 1)]
    · nlinarith [third_le_ramp (show 1 ≤ radiusSq p - 4 by linarith), sq_nonneg (p 1 - 1 / 2)]
  have e₁ := mul_le_mul_of_nonneg_left hA (sub_nonneg.2 hs.2)
  have e₂ := mul_le_mul_of_nonneg_left (cap_le_one p) hs.1
  simp [pos]
  linarith [hs.1]

/-- Far out the bend leaves the box in the direction `1`. -/
theorem pos_one_lt_of_far {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {p : Fin 3 → ℝ}
    (h : 400 ≤ radiusSq p) : (pos (s, p)).2 1 < -8 := by
  have hρ : p 1 ^ 2 ≤ radiusSq p := by unfold radiusSq; nlinarith [sq_nonneg (p 0 + 1)]
  have hA : p 1 - 3 * ramp (radiusSq p - 4) < -8 := by
    nlinarith [third_le_ramp (show 1 ≤ radiusSq p - 4 by linarith), sq_nonneg (p 1 - 20)]
  have hc : cap p < -8 := by
    have : (20 : ℝ) ≤ Real.sqrt (1 + radiusSq p) := Real.le_sqrt_of_sq_le (by linarith)
    rw [cap]
    linarith
  simp [pos]
  rcases hs.1.eq_or_lt with rfl | h'
  · linarith
  · have := mul_lt_mul_of_pos_left hc h'
    have := mul_le_mul_of_nonneg_left hA.le (sub_nonneg.2 hs.2)
    linarith

/-- In the outer intervals of the direction `1` the bend moves along that direction. -/
theorem exists_deriv_one_ne_zero {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {p : Fin 3 → ℝ}
    (h : 7 ≤ abs ((pos (s, p)).2 1)) :
    ∃ v : Fin 3 → ℝ, v 2 = 0 ∧ (chart.deriv (s, p) v).2 1 ≠ 0 := by
  have hlow : (pos (s, p)).2 1 ≤ -7 := by
    rcases le_abs.1 h with h' | h'
    · exact absurd h' (by linarith [pos_one_le hs p])
    · linarith
  have hρ : 5 < radiusSq p := by
    by_contra hle
    push Not at hle
    have h1 : p 1 ^ 2 ≤ 5 := le_trans (by unfold radiusSq; nlinarith [sq_nonneg (p 0 + 1)]) hle
    have hA : -6 ≤ p 1 - 3 * ramp (radiusSq p - 4) := by
      nlinarith [ramp_le_one (show radiusSq p - 4 ≤ 1 by linarith), sq_nonneg (p 1 + 3 / 2)]
    have hc : -1 ≤ cap p := by
      have : Real.sqrt (1 + radiusSq p) ≤ 3 := (Real.sqrt_le_left (by norm_num)).2 (by linarith)
      rw [cap]
      linarith
    have e₁ := mul_le_mul_of_nonneg_left hA (sub_nonneg.2 hs.2)
    have e₂ := mul_le_mul_of_nonneg_left hc hs.1
    simp [pos] at hlow
    linarith [hs.1, hs.2]
  have hd := third_le_deriv_ramp (show 1 ≤ radiusSq p - 4 by linarith)
  have hr : 0 < Real.sqrt (1 + radiusSq p) := Real.sqrt_pos.2 (by linarith)
  by_contra hc
  push Not at hc
  have h₀ := hc (Pi.single 0 1) (by simp)
  have h₁ := hc (Pi.single 1 1) (by simp)
  simp [deriv_chart, Fin.sum_univ_three, capGrad, radiusDot] at h₀ h₁
  have hK : 0 < 6 * (1 - s) * deriv ramp (radiusSq p - 4) + s / Real.sqrt (1 + radiusSq p) := by
    rcases hs.1.eq_or_lt with rfl | h'
    · simp
      linarith
    · have := div_pos h' hr
      have := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 6 by norm_num) (sub_nonneg.2 hs.2))
        (show 0 ≤ deriv ramp (radiusSq p - 4) by linarith)
      linarith
  have hp0 : p 0 + 1 = 0 := by
    refine mul_left_cancel₀ hK.ne' ?_
    rw [mul_zero]
    field_simp at h₀ ⊢
    linear_combination -h₀
  have hp1 : 4 < p 1 ^ 2 := by
    have : radiusSq p = p 1 ^ 2 := by simp [radiusSq, hp0]
    linarith
  have hE : p 1 * (6 * (1 - s) * deriv ramp (radiusSq p - 4) +
      s / Real.sqrt (1 + radiusSq p)) = 1 - s := by
    field_simp at h₁ ⊢
    linear_combination -h₁
  have hp1' : 2 < p 1 := by nlinarith [sub_nonneg.2 hs.2]
  have hs0 : 0 ≤ s / Real.sqrt (1 + radiusSq p) := div_nonneg hs.1 hr.le
  rcases hs.2.eq_or_lt with rfl | h'
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left hd
      (mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 6 by norm_num) (sub_nonneg.2 hs.2)) (by linarith :
        (0 : ℝ) ≤ p 1))]

/-- The first two coordinates in `ℝ^∞` beyond the height are bounded by `1`. -/
theorem abs_mul_shrink_le {x ρ : ℝ} (h : x ^ 2 ≤ ρ) : |x * shrink ρ| ≤ 1 := by
  rw [shrink, abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_inv_le_iff₀ (Real.sqrt_pos.2 (spread_pos _)), one_mul]
  exact Real.abs_le_sqrt (h.trans (le_spread ρ))

/-- A box of the outer intervals. -/
theorem norm_pos_le {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {p : Fin 3 → ℝ}
    (h : -8 < (pos (s, p)).2 1) : radiusSq p < 400 ∧ ‖(pos (s, p)).1‖ ≤ 30 := by
  have hρ : radiusSq p < 400 := not_le.1 fun h' => by linarith [pos_one_lt_of_far hs h']
  refine ⟨hρ, (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_⟩
  have hs' : |s| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], hs.2⟩
  have hr := radiusSq_nonneg p
  rw [Real.norm_eq_abs]
  fin_cases i <;> simp [pos]
  · have h₁ : Real.sqrt (1 + radiusSq p) ≤ 25 :=
      (Real.sqrt_le_left (by norm_num)).2 (by linarith)
    have h₂ := Real.sqrt_nonneg (1 + radiusSq p)
    rw [cap, abs_le]
    constructor <;> linarith
  · have := abs_mul_shrink_le (x := p 0 + 1) (ρ := radiusSq p)
      (by unfold radiusSq; nlinarith [sq_nonneg (p 1)])
    rw [abs_mul] at this
    nlinarith [abs_nonneg (p 0 + 1), abs_nonneg (shrink (radiusSq p)), abs_nonneg s]
  · have := abs_mul_shrink_le (x := p 1) (ρ := radiusSq p)
      (by unfold radiusSq; nlinarith [sq_nonneg (p 0 + 1)])
    rw [abs_mul] at this
    nlinarith [abs_nonneg (p 1), abs_nonneg (shrink (radiusSq p)), abs_nonneg s]

/-- The frame at the free boundary is inward. -/
theorem inward {s : ℝ} {p : Fin 3 → ℝ} (h : cap p = 0) (a : Fin 3 → ℝ) :
    SignType.sign (a 2) = SignType.sign ((∑ i, a i • chart.frame (s, p) i).1 0) := by
  have hρ : 1 / 4 ≤ radiusSq p := by
    by_contra hlt
    push Not at hlt
    have : Real.sqrt (1 + radiusSq p) < 2 :=
      (Real.sqrt_lt' (by norm_num)).2 (by linarith)
    rw [cap] at h
    linarith
  have hu : capField p = capGrad p := by simp [capField, bump_eq_zero hρ]
  have hpos := scaleB_pos (s := Set.projIcc 0 1 zero_le_one s) (Subtype.prop _) (radiusSq p)
  obtain ⟨e₀, e₁, e₂⟩ := dot_fieldBasis (scaleA (Set.projIcc 0 1 zero_le_one s) (radiusSq p))
    (scaleB (Set.projIcc 0 1 zero_le_one s) (radiusSq p))
    (scaleB (Set.projIcc 0 1 zero_le_one s) (radiusSq p)) (capGrad p) (by simp [capGrad])
  have hN : 0 < fieldNorm (capGrad p) ^ 2 := by
    rw [fieldNorm_sq]
    rcases hu ▸ capField_not_down p with h' | h' | h'
    · positivity
    · positivity
    · positivity
  have hf : ∀ i, (chart.frame (s, p) i).1 0 = ∑ m, capGrad p m * basis (s, p) i m := fun i => by
    rw [BdryChart.frame, deriv_chart]
    rfl
  have hsum : (∑ i, a i • chart.frame (s, p) i).1 0 =
      a 2 * ∑ m, capGrad p m * basis (s, p) 2 m := by
    rw [Prod.fst_sum, Finset.sum_apply]
    refine (Fintype.sum_eq_single (2 : Fin 3) fun i hi => ?_).trans ?_
    · rw [Prod.smul_fst, Pi.smul_apply, hf, smul_eq_mul, basis, hu]
      fin_cases i
      · exact (congrArg _ e₀).trans (mul_zero _)
      · exact (congrArg _ e₁).trans (mul_zero _)
      · exact absurd rfl hi
    · rw [Prod.smul_fst, Pi.smul_apply, hf, smul_eq_mul]
  rw [hsum, basis, hu, e₂, sign_mul, sign_pos (mul_pos hpos hN), mul_one]

/-- The bend over the outer intervals. -/
theorem isCell_bend : chart.IsCell wideInts wideInts := by
  have hbox : ∀ {s : ℝ} {p : Fin 3 → ℝ}, (pos (s, p)).2 ∈ box wideInts wideInts s →
      -8 < (pos (s, p)).2 1 := fun {s p} hp => by
    have := (hp 1).1
    rw [intA_self] at this
    exact this
  refine ⟨⟨⟨30, fun s hs p hp => (norm_pos_le hs (hbox hp)).2⟩, fun i j s hs p hp ha hb t => ?_⟩,
    fun s hs p hp hz => ?_, fun i j s hs p hp hz ha hb => ?_, fun s _ p _ hz a => inward hz a⟩
  · rw [intA_self] at ha
    rw [intB_self] at hb
    fin_cases i
    · exfalso
      have hρ := (norm_pos_le hs (hbox hp)).1
      have hP : (p 0 + 1) ^ 2 < 900 := by
        unfold radiusSq at hρ
        nlinarith [sq_nonneg (p 1)]
      have ha' : widePair.a j (ExtSimplex.vertex 0) ≤ (1 - s) * (p 0 + 1) - 1 := ha
      have hb' : (1 - s) * (p 0 + 1) - 1 ≤ widePair.b j (ExtSimplex.vertex 0) := hb
      have hsq : ((1 - s) * (p 0 + 1)) ^ 2 ≤ (p 0 + 1) ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (sub_nonneg.2 hs.2) (by
          linarith [hs.1]))
      have h30 : (30 : ℝ) ≤ abs ((1 - s) * (p 0 + 1)) := by
        fin_cases j
        · have : (1 - s) * (p 0 + 1) - 1 ≤ -31 := hb'
          exact le_abs.2 (Or.inr (by linarith))
        · have : (30 : ℝ) ≤ (1 - s) * (p 0 + 1) - 1 := ha'
          exact le_abs.2 (Or.inl (by linarith))
      nlinarith [sq_abs ((1 - s) * (p 0 + 1))]
    · obtain ⟨v, hv₂, hv⟩ := exists_deriv_one_ne_zero hs (mem_sidePair ha hb)
      set c := (chart.deriv (s, p) v).2 1 with hc
      refine ⟨(t 1 / c) • v + t 2 • Pi.single 2 1, fun m hm => ?_⟩
      have h2 : chart.deriv (s, p) (Pi.single 2 1) = (![0, 0, 0], ![0, 0, 1]) := by
        simp [deriv_chart, Fin.sum_univ_three, capGrad, radiusDot]
      rw [map_add, map_smul, map_smul, h2]
      fin_cases m
      · simp at hm
      · simp [← hc, div_mul_cancel₀ _ hv]
      · simp [deriv_chart, hv₂]
    · refine ⟨t 2 • Pi.single 2 1, fun m hm => ?_⟩
      fin_cases m <;> simp_all [deriv_chart]
  · refine ⟨basis (s, p) 2, ?_⟩
    have h := inward (s := s) hz (Pi.single 2 1)
    rw [Fintype.sum_eq_single (2 : Fin 3) (fun i hi => by simp [hi])] at h
    intro h0
    simp [BdryChart.frame] at h
    rw [show chart.deriv (s, p) (chart.basis (s, p) 2) = chart.deriv (s, p) (basis (s, p) 2)
        from rfl,
      h0] at h
    simp at h
  · rw [intA_self] at ha
    rw [intB_self] at hb
    have hcap : cap p = 0 := hz
    have hρ : radiusSq p = 3 := by
      have : Real.sqrt (1 + radiusSq p) = 2 := by
        rw [cap] at hcap
        linarith
      have := (Real.sqrt_eq_iff_eq_sq (by linarith [radiusSq_nonneg p]) two_pos.le).1 this
      linarith
    fin_cases i
    · exfalso
      have hP : (p 0 + 1) ^ 2 ≤ 3 := by
        unfold radiusSq at hρ
        nlinarith [sq_nonneg (p 1)]
      have ha' : widePair.a j (ExtSimplex.vertex 0) ≤ (1 - s) * (p 0 + 1) - 1 := ha
      have hb' : (1 - s) * (p 0 + 1) - 1 ≤ widePair.b j (ExtSimplex.vertex 0) := hb
      have hsq : ((1 - s) * (p 0 + 1)) ^ 2 ≤ 3 := by
        rw [mul_pow]
        exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (sub_nonneg.2 hs.2) (by
          linarith [hs.1]))).trans hP
      fin_cases j
      · have : (1 - s) * (p 0 + 1) - 1 ≤ -31 := hb'
        nlinarith
      · have : (30 : ℝ) ≤ (1 - s) * (p 0 + 1) - 1 := ha'
        nlinarith
    · exfalso
      have h7 : 7 ≤ abs ((pos (s, p)).2 1) := mem_sidePair ha hb
      have hP : p 1 ^ 2 ≤ 3 := by
        unfold radiusSq at hρ
        nlinarith [sq_nonneg (p 0 + 1)]
      simp [pos, hcap, hρ, ramp_of_nonpos (show (3 : ℝ) - 4 ≤ 0 by norm_num)] at h7
      rw [abs_of_nonneg (sub_nonneg.2 hs.2)] at h7
      nlinarith [sq_abs (p 1), hs.1, abs_nonneg (p 1)]
    · refine ⟨![p 0 + 1, p 1, 0], ?_, fun m hm => ?_⟩
      · rw [deriv_chart]
        simp [Fin.sum_univ_three, capGrad]
        have hr : 0 < Real.sqrt (1 + radiusSq p) := Real.sqrt_pos.2 (by linarith)
        intro h0
        field_simp at h0
        unfold radiusSq at hρ
        nlinarith
      · fin_cases m <;> simp_all [deriv_chart]

/-- The level with two steps in the direction `1`. -/
abbrev collarLevel : Fin 3 → SimplexCategory :=
  (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋2⦌, zeroIndex 1))

/-- The intervals of the direction `1` around the collar. -/
def collarTriple : IntSimplex 2 0 :=
  IntSimplex.ofEnds ![-8, 1 / 4, 7] ![-7, 1 / 2, 8] (fun j => by fin_cases j <;> norm_num)
    (Fin.monotone_iff_le_succ.2 fun j => by fin_cases j <;> simp <;> norm_num)
    (Fin.monotone_iff_le_succ.2 fun j => by fin_cases j <;> simp <;> norm_num)

/-- The intervals that cut off the collar. -/
def collarInts : ∀ i, IntSimplex (collarLevel i).len 0 := ints widePair collarTriple midInt

/-- At the end the coordinate of the direction `1` is the height. -/
theorem pos_one_one (p : Fin 3 → ℝ) : (pos (1, p)).2 1 = cap p := by simp [pos]

/-- The bend at its end, cut along the collar. -/
theorem isCell_collar : (chart.at_ 1).IsCell collarInts collarInts := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hbox : ∀ {τ : ℝ} {p : Fin 3 → ℝ}, (pos (1, p)).2 ∈ box collarInts collarInts τ →
      -8 < (pos (1, p)).2 1 := fun {τ p} hp => by
    have := (hp 1).1
    rw [intA_self] at this
    exact this
  have hd : ∀ τ p v, (chart.at_ 1).deriv (τ, p) v = chart.deriv (1, p) v := fun τ p v => by
    rw [deriv_at]
  have hcap : ∀ p v, (chart.deriv (1, p) v).2 1 = (chart.deriv (1, p) v).1 0 := fun p v => by
    simp [deriv_chart]
  have hwall : ∀ p, cap p = 0 → (chart.deriv (1, p) (chart.basis (1, p) 2)).1 0 ≠ 0 := by
    intro p hz h0
    have h := inward (s := 1) hz (Pi.single 2 1)
    rw [Fintype.sum_eq_single (2 : Fin 3) (fun i hi => by simp [hi])] at h
    simp [BdryChart.frame] at h
    rw [h0] at h
    simp at h
  refine ⟨⟨⟨30, fun τ _ p hp => (norm_pos_le h1 (hbox hp)).2⟩, fun i j τ _ p hp ha hb t => ?_⟩,
    fun τ _ p hp hz => ⟨chart.basis (1, p) 2, by rw [hd]; exact hwall p hz⟩,
    fun i j τ _ p hp hz ha hb => ?_, fun τ _ p _ hz a => ?_⟩
  · rw [intA_self] at ha
    rw [intB_self] at hb
    fin_cases i
    · exfalso
      have ha' : widePair.a j (ExtSimplex.vertex 0) ≤ (1 - 1) * (p 0 + 1) - 1 := ha
      have hb' : (1 - 1) * (p 0 + 1) - 1 ≤ widePair.b j (ExtSimplex.vertex 0) := hb
      fin_cases j
      · have : (1 - 1) * (p 0 + 1) - 1 ≤ (-31 : ℝ) := hb'
        linarith
      · have : (30 : ℝ) ≤ (1 - 1) * (p 0 + 1) - 1 := ha'
        linarith
    · have ha' : collarTriple.a j (ExtSimplex.vertex 0) ≤ cap p := pos_one_one p ▸ ha
      have hb' : cap p ≤ collarTriple.b j (ExtSimplex.vertex 0) := pos_one_one p ▸ hb
      have hne : capGrad p 0 ≠ 0 ∨ capGrad p 1 ≠ 0 := by
        have hs : Real.sqrt (1 + radiusSq p) ≠ 0 :=
          (Real.sqrt_pos.2 (by linarith [radiusSq_nonneg p])).ne'
        by_contra hc
        simp [capGrad, hs] at hc
        have hcp : cap p = 1 := by simp [cap, radiusSq, hc]; norm_num
        rw [hcp] at ha' hb'
        fin_cases j
        · have : (1 : ℝ) ≤ -7 := hb'
          linarith
        · have : (1 : ℝ) ≤ 1 / 2 := hb'
          linarith
        · have : (7 : ℝ) ≤ 1 := ha'
          linarith
      obtain ⟨v, hv₂, hv⟩ : ∃ v : Fin 3 → ℝ, v 2 = 0 ∧ (chart.deriv (1, p) v).2 1 ≠ 0 := by
        rcases hne with h | h
        · exact ⟨Pi.single 0 1, by simp, by simpa [deriv_chart, Fin.sum_univ_three] using h⟩
        · exact ⟨Pi.single 1 1, by simp, by simpa [deriv_chart, Fin.sum_univ_three] using h⟩
      set c := (chart.deriv (1, p) v).2 1 with hc
      refine ⟨(t 1 / c) • v + t 2 • Pi.single 2 1, fun m hm => ?_⟩
      have h2 : chart.deriv (1, p) (Pi.single 2 1) = (![0, 0, 0], ![0, 0, 1]) := by
        simp [deriv_chart, Fin.sum_univ_three, capGrad, radiusDot]
      rw [hd, map_add, map_smul, map_smul, h2]
      fin_cases m
      · simp at hm
      · simp [← hc, div_mul_cancel₀ _ hv]
      · simp [deriv_chart, hv₂]
    · refine ⟨t 2 • Pi.single 2 1, fun m hm => ?_⟩
      rw [hd]
      fin_cases m <;> simp_all [deriv_chart]
  · rw [intA_self] at ha
    rw [intB_self] at hb
    have hz' : cap p = 0 := hz
    fin_cases i
    · exfalso
      have ha' : widePair.a j (ExtSimplex.vertex 0) ≤ (1 - 1) * (p 0 + 1) - 1 := ha
      have hb' : (1 - 1) * (p 0 + 1) - 1 ≤ widePair.b j (ExtSimplex.vertex 0) := hb
      fin_cases j
      · have : (1 - 1) * (p 0 + 1) - 1 ≤ (-31 : ℝ) := hb'
        linarith
      · have : (30 : ℝ) ≤ (1 - 1) * (p 0 + 1) - 1 := ha'
        linarith
    · exfalso
      have ha' : collarTriple.a j (ExtSimplex.vertex 0) ≤ cap p := pos_one_one p ▸ ha
      have hb' : cap p ≤ collarTriple.b j (ExtSimplex.vertex 0) := pos_one_one p ▸ hb
      rw [hz'] at ha' hb'
      fin_cases j
      · have : (0 : ℝ) ≤ -7 := hb'
        linarith
      · have : (1 / 4 : ℝ) ≤ 0 := ha'
        linarith
      · have : (7 : ℝ) ≤ 0 := ha'
        linarith
    · refine ⟨![p 0 + 1, p 1, 0], ?_, fun m hm => ?_⟩ <;> rw [hd]
      · rw [deriv_chart]
        simp [Fin.sum_univ_three, capGrad]
        have hρ : radiusSq p = 3 := by
          have : Real.sqrt (1 + radiusSq p) = 2 := by
            rw [cap] at hz'
            linarith
          have := (Real.sqrt_eq_iff_eq_sq (by linarith [radiusSq_nonneg p]) two_pos.le).1 this
          linarith
        have hr : 0 < Real.sqrt (1 + radiusSq p) := Real.sqrt_pos.2 (by linarith)
        intro h0
        field_simp at h0
        unfold radiusSq at hρ
        nlinarith
      · fin_cases m <;> simp_all [deriv_chart]
  · have h := inward (s := 1) hz a
    simp only [BdryChart.frame, deriv_at] at h ⊢
    exact h

/-- At the start the bend agrees with the cap at positive height. -/
theorem eq_cap_of_nonneg {p : Fin 3 → ℝ} (h : 0 ≤ cap p) :
    extendZeroProd 3 3 (pos (0, p)) = extendZeroProd 1 3 ((Cap.chart).pos (1, p)) ∧
      ∀ i, extendZeroProd 3 3 (chart.frame (0, p) i) =
        extendZeroProd 1 3 (Cap.chart.frame (1, p) i) := by
  have hρ : radiusSq p - 4 < 0 := by linarith [(cap_nonneg_iff p).1 h]
  have hr := ramp_of_nonpos hρ.le
  have hr' : deriv ramp (radiusSq p - 4) = 0 := by
    have : ramp =ᶠ[𝓝 (radiusSq p - 4)] fun _ => 0 :=
      Filter.eventually_of_mem (gt_mem_nhds hρ) fun x hx => ramp_of_nonpos hx.le
    rw [this.deriv_eq, deriv_const]
  have hb : Cap.basis (1, p) = basis (0, p) := by
    simp [Cap.basis, basis, field, scaleA, scaleB]
  refine ⟨?_, fun i => ?_⟩
  · refine Prod.ext (funext fun m => ?_) (funext fun m => ?_)
    · rcases m with _ | _ | _ | m <;>
        simp [extendZeroProd, extendZero, pos, Cap.chart, graphOf, Cap.height]
    · fin_cases m <;> simp [extendZeroProd, pos, Cap.chart, graphOf, hr]
  · simp only [BdryChart.frame]
    rw [deriv_chart, show Cap.chart.basis (1, p) = basis (0, p) from hb,
      show chart.basis (0, p) = basis (0, p) from rfl]
    generalize basis (0, p) i = v
    rw [show Cap.chart.deriv (1, p) v = _ from deriv_graphOf Cap.hasDerivAt_height 1 p v]
    refine Prod.ext (funext fun m => ?_) (funext fun m => ?_)
    · rcases m with _ | _ | _ | m <;>
        simp [extendZeroProd, extendZero, Cap.grad, Fin.sum_univ_three]
    · fin_cases m <;> simp [extendZeroProd, hr']

/-- The frame on the collar: the frame of the circle, and the common direction of the height and
of the coordinate of the direction `1`. -/
theorem frame_one {p : Fin 3 → ℝ} (h : 5 / 4 ≤ radiusSq p) :
    chart.frame (1, p) 0 =
        (![0, 1 - ((p 0 + 1) / Real.sqrt (radiusSq p)) ^ 2,
            -((p 0 + 1) / Real.sqrt (radiusSq p) * (p 1 / Real.sqrt (radiusSq p)))],
          ![0, 0, (p 0 + 1) / Real.sqrt (radiusSq p)]) ∧
      chart.frame (1, p) 1 =
        (![0, -((p 0 + 1) / Real.sqrt (radiusSq p) * (p 1 / Real.sqrt (radiusSq p))),
            1 - (p 1 / Real.sqrt (radiusSq p)) ^ 2],
          ![0, 0, p 1 / Real.sqrt (radiusSq p)]) ∧
      chart.frame (1, p) 2 = (![1, 0, 0], ![0, 1, 0]) := by
  have hρ : 0 < radiusSq p := by linarith
  have h1 : 1 < radiusSq p := by linarith
  have hd : deriv shrink (radiusSq p) = -(1 / (2 * radiusSq p * Real.sqrt (radiusSq p))) := by
    have he : shrink =ᶠ[𝓝 (radiusSq p)] fun x => (Real.sqrt x)⁻¹ :=
      Filter.eventually_of_mem (lt_mem_nhds h1) fun x hx => by
        simp [shrink, spread_of_one_le (le_of_lt hx)]
    have hd' := ((hasDerivAt_id (radiusSq p)).sqrt hρ.ne').inv (Real.sqrt_pos.2 hρ).ne'
    rw [he.deriv_eq]
    refine hd'.deriv.trans ?_
    simp only [id_eq]
    rw [Real.sq_sqrt hρ.le]
    field_simp
  have hu : capField p = capGrad p := by
    simp [capField, bump_eq_zero (show 1 / 4 ≤ radiusSq p by linarith)]
  have hsh : shrink (radiusSq p) = (Real.sqrt (radiusSq p))⁻¹ := by
    rw [shrink, spread_of_one_le h1.le]
  have hm : max (radiusSq p) 1 = radiusSq p := max_eq_left h1.le
  have hr : 0 < Real.sqrt (radiusSq p) := Real.sqrt_pos.2 hρ
  have hr' : 0 < Real.sqrt (1 + radiusSq p) := Real.sqrt_pos.2 (by linarith)
  have er := Real.sq_sqrt hρ.le
  have er' := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + radiusSq p by linarith)
  have hN : fieldNorm (capGrad p) = Real.sqrt (radiusSq p) / Real.sqrt (1 + radiusSq p) := by
    rw [fieldNorm, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    simp [capGrad]
    rw [div_pow, div_pow, div_pow, er, er']
    field_simp
    unfold radiusSq
    ring
  have hρe : (p 0 + 1) ^ 2 + p 1 ^ 2 = radiusSq p := rfl
  simp only [BdryChart.frame, show chart.basis (1, p) = basis (1, p) from rfl, deriv_chart]
  simp only [basis, Set.projIcc_right, hu, scaleA, scaleB, hm, sub_self, zero_add, one_mul,
    fieldBasis, hN, radiusDot, hd, hsh, Fin.sum_univ_three]
  simp [capGrad]
  set r := Real.sqrt (radiusSq p) with hrdef
  set t := Real.sqrt (1 + radiusSq p) with htdef
  set a := p 0 + 1
  set b := p 1
  set ρ := radiusSq p
  clear_value r t a b ρ
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩ <;> field_simp <;> grind

end HigherFusion.Bend
