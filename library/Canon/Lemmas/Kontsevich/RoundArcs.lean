import Canon.Topology.Knot.Tangle.Category
import Canon.Topology.Knot.Invariant.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The round circle and its two halves as tangles

The vertical round circle of radius `1` about the point `(2, 0, 2)` in the box `4 × 5`
(`circT`), its upper half in a box `4 × h` (`maxT`), its lower half in the box `4 × 2` (`minT`)
and the tangle without components in the box `4 × 1` (`emptyT`), with their skeletons and
velocities. That they are in general position is in `Canon.Lemmas.Kontsevich.RoundUnknot`.
-/

noncomputable section

open Set Real Function
open scoped ContDiff

namespace Kontsevich.RoundUnknot

/-- The coordinate `0` of the vector `!₂[a, b, c]` is `a`. -/
theorem vec_zero (a b c : ℝ) : (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) 0 = a := rfl
/-- The coordinate `1` of the vector `!₂[a, b, c]` is `b`. -/
theorem vec_one (a b c : ℝ) : (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) 1 = b := rfl
/-- The coordinate `2` of the vector `!₂[a, b, c]` is `c`. -/
theorem vec_two (a b c : ℝ) : (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) 2 = c := rfl

/-- Two vectors `!₂[a, b, c]` and `!₂[a', b', c']` with equal coordinates are equal. -/
theorem vec_ext {a b c a' b' c' : ℝ} (h0 : a = a') (h1 : b = b') (h2 : c = c') :
    (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) = !₂[a', b', c'] := by rw [h0, h1, h2]

/-- Multiplying the vector `!₂[a, b, c]` by the scalar `r` multiplies each coordinate by `r`. -/
theorem smul_vec (r a b c : ℝ) :
    r • (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) = !₂[r * a, r * b, r * c] := by
  ext i; fin_cases i <;> rfl

/-- A curve `t ↦ !₂[a t, b t, c t]` has the derivative `!₂[da, db, dc]` at `x` when its three
coordinates have the derivatives `da`, `db` and `dc` at `x`. -/
theorem hasDerivAt_vec {a b c : ℝ → ℝ} {da db dc x : ℝ} (ha : HasDerivAt a da x)
    (hb : HasDerivAt b db x) (hc : HasDerivAt c dc x) :
    HasDerivAt (fun t => (!₂[a t, b t, c t] : EuclideanSpace ℝ (Fin 3))) !₂[da, db, dc] x := by
  have hd : HasDerivAt (fun t => ![a t, b t, c t]) ![da, db, dc] x :=
    hasDerivAt_pi.2 fun i => by fin_cases i; exacts [ha, hb, hc]
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt x hd

/-- A curve `t ↦ !₂[a t, b t, c t]` with smooth coordinates is smooth. -/
theorem contDiff_vec {a b c : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ fun t => (!₂[a t, b t, c t] : EuclideanSpace ℝ (Fin 3)) :=
  contDiff_euclidean.2 fun i => by fin_cases i; exacts [ha, hb, hc]

/-- The unit tangent `(-sin θ, 0, cos θ)` of the circle at the angle `θ`. -/
def tan (θ : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[-sin θ, 0, cos θ]

/-- The vector `tan θ` has norm `1`. -/
theorem norm_tan (θ : ℝ) : ‖tan θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [tan, vec_zero, vec_one, vec_two, Real.norm_eq_abs, sq_abs]
  rw [show (-sin θ) ^ 2 + 0 ^ 2 + cos θ ^ 2 = 1 by nlinarith [sin_sq_add_cos_sq θ], sqrt_one]

/-- The point at angle `θ` of the circle of radius `1` about `(2, 0, 2)` in the plane `y = 0`. -/
def circPt (θ : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[2 + cos θ, 0, 2 + sin θ]

/-- The curve `circPt` has the derivative `tan θ` at `θ`. -/
theorem hasDerivAt_circPt (θ : ℝ) : HasDerivAt circPt (tan θ) θ := by
  have := hasDerivAt_vec (((hasDerivAt_cos θ).const_add 2)) (hasDerivAt_const θ (0 : ℝ))
    ((hasDerivAt_sin θ).const_add 2)
  exact this

/-- If the curve `f` has the derivative `c • tan θ` at `s` with `0 < c`, then `Tangle.unitTangent f
s` is the pair `(f s, tan θ)`. -/
theorem unitTangent_of_hasDerivAt {f : ℝ → EuclideanSpace ℝ (Fin 3)} {s c θ : ℝ} (hc : 0 < c)
    (h : HasDerivAt f (c • tan θ) s) : Tangle.unitTangent f s = (f s, tan θ) := by
  rw [Tangle.unitTangent, h.deriv, norm_smul, norm_tan, mul_one, Real.norm_eq_abs,
    abs_of_pos hc, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

/-- The upper half-circle `s ↦ (2 + cos πs, 0, sin πs)`: a maximum, from `(3, 0, 0)` to
`(1, 0, 0)`. -/
def maxArc (s : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[2 + cos (π * s), 0, sin (π * s)]

/-- The curve `maxArc` has the derivative `π • tan (π * s)` at `s`. -/
theorem hasDerivAt_maxArc (s : ℝ) : HasDerivAt maxArc (π • tan (π * s)) s := by
  refine (hasDerivAt_vec (((hasDerivAt_id s).const_mul π).cos.const_add 2)
    (hasDerivAt_const s (0 : ℝ)) ((hasDerivAt_id s).const_mul π).sin).congr_deriv ?_
  rw [tan, smul_vec]; apply vec_ext <;> (try simp only [id_eq]) <;> ring

/-- The lower half-circle `s ↦ (2 - cos πs, 0, 2 - sin πs)`: a minimum, from `(1, 0, 2)` to
`(3, 0, 2)`. -/
def minArc (s : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[2 - cos (π * s), 0, 2 - sin (π * s)]

/-- The curve `minArc` has the derivative `π • tan (π * s + π)` at `s`. -/
theorem hasDerivAt_minArc (s : ℝ) : HasDerivAt minArc (π • tan (π * s + π)) s := by
  refine (hasDerivAt_vec (((hasDerivAt_id s).const_mul π).cos.const_sub 2)
    (hasDerivAt_const s (0 : ℝ)) (((hasDerivAt_id s).const_mul π).sin.const_sub 2)).congr_deriv ?_
  rw [tan, smul_vec, sin_add_pi, cos_add_pi]; apply vec_ext <;> (try simp only [id_eq]) <;> ring

/-- The point `minArc s` is the point `circPt (π * s + π)` of the circle. -/
theorem minArc_eq (s : ℝ) : minArc s = circPt (π * s + π) := by
  simp only [minArc, circPt, sin_add_pi, cos_add_pi]; rfl

/-- The point `maxArc s`, raised by `2` in the last coordinate, is the point `circPt (π * s)` of the
circle. -/
theorem maxArc_shift (s : ℝ) : maxArc s + !₂[0, 0, 2] = circPt (π * s) := by
  ext i; fin_cases i <;> simp [maxArc, circPt, add_comm]

/-- For `s` in the interval `[0, 1]` the angle `π * s` lies in `[0, π]`. -/
theorem pi_mul_mem_Icc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : π * s ∈ Icc 0 π :=
  ⟨mul_nonneg pi_pos.le hs.1, by nlinarith [pi_pos, hs.2]⟩

/-- For `s` in the open interval `(0, 1)` the sine of `π * s` is positive. -/
theorem sin_pi_mul_pos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < sin (π * s) :=
  sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hs.1) (by nlinarith [pi_pos, hs.2])

/-- The curve `maxArc` is smooth. -/
theorem contDiff_maxArc : ContDiff ℝ ∞ maxArc :=
  contDiff_vec (by fun_prop) contDiff_const (by fun_prop)

/-- The curve `minArc` is smooth. -/
theorem contDiff_minArc : ContDiff ℝ ∞ minArc :=
  contDiff_vec (by fun_prop) contDiff_const (by fun_prop)

/-- The vector `π • tan θ` is not zero. -/
theorem smul_tan_ne_zero (θ : ℝ) : π • tan θ ≠ 0 := fun h => by
  have := congrArg norm h
  rw [norm_smul, norm_tan, norm_zero, mul_one, Real.norm_eq_abs, abs_of_pos pi_pos] at this
  exact pi_ne_zero this

/-- The coordinate `1` of the vector `tan θ` is zero. -/
theorem tan_one (θ : ℝ) : tan θ 1 = 0 := rfl

/-- The coordinate `1` of the vector `π • tan θ` is zero. -/
theorem smul_tan_one (θ : ℝ) : (π • tan θ) 1 = 0 := by
  rw [tan, smul_vec]; simp

/-- The skeleton of the maximum `M`: one arc, no top point, two bottom points; the arc starts at
the right bottom point and ends at the left one. -/
def maxSkel : TangleSkeleton where
  circles := 0
  arcs := 1
  top := 0
  bottom := 2
  ends :=
    { toFun := fun p => .inr (if p.2 then 0 else 1)
      invFun := Sum.elim (fun k => k.elim0) fun k => (0, decide (k = 0))
      left_inv := fun p => by rcases p with ⟨j, b⟩; fin_cases j; cases b <;> rfl
      right_inv := fun x => by
        rcases x with k | k
        · exact k.elim0
        · fin_cases k <;> rfl }

/-- The skeleton of the minimum `m`: one arc, two top points, no bottom point; the arc starts at
the left top point and ends at the right one. -/
def minSkel : TangleSkeleton where
  circles := 0
  arcs := 1
  top := 2
  bottom := 0
  ends :=
    { toFun := fun p => .inl (if p.2 then 1 else 0)
      invFun := Sum.elim (fun k => (0, decide (k = 1))) fun k => k.elim0
      left_inv := fun p => by rcases p with ⟨j, b⟩; fin_cases j; cases b <;> rfl
      right_inv := fun x => by
        rcases x with k | k
        · fin_cases k <;> rfl
        · exact k.elim0 }

/-- The empty tangle in the box `4 × 1`. -/
def emptyT : Tangle (TangleSkeleton.ofLink 0) where
  width := 4
  height := 1
  width_pos := by norm_num
  height_pos := one_pos
  circ i := i.elim0
  arc j := j.elim0
  circ_contDiff i := i.elim0
  arc_contDiff j := j.elim0
  circ_deriv_ne_zero i := i.elim0
  arc_deriv_ne_zero j := j.elim0
  injective := by
    rintro (⟨i, _⟩ | ⟨j, _⟩)
    exacts [i.elim0, j.elim0]
  topX k := k.elim0
  bottomX k := k.elim0
  topX_strictMono k := k.elim0
  bottomX_strictMono k := k.elim0
  topX_mem k := k.elim0
  bottomX_mem k := k.elim0
  arc_end j := j.elim0
  circ_mem i := i.elim0
  arc_mem j := j.elim0

/-- The maximum `M`: the upper half-circle `maxArc` in the box `4 × h` (`h > 1`). -/
def maxT (h : ℝ) (hh : 1 < h) : Tangle maxSkel where
  width := 4
  height := h
  width_pos := by norm_num
  height_pos := by linarith
  circ i := i.elim0
  arc _ := maxArc
  circ_contDiff i := i.elim0
  arc_contDiff _ := contDiff_maxArc
  circ_deriv_ne_zero i := i.elim0
  arc_deriv_ne_zero _ s _ := by rw [(hasDerivAt_maxArc s).deriv]; exact smul_tan_ne_zero _
  injective := by
    rintro (⟨i, _⟩ | ⟨j, s⟩) (⟨i', _⟩ | ⟨j', s'⟩) hq
    · exact i.elim0
    · exact i.elim0
    · exact i'.elim0
    · have h0 := congrArg (· 0) hq
      simp only [Sum.elim_inr, maxArc, vec_zero, add_right_inj] at h0
      have := injOn_cos (pi_mul_mem_Icc s.2) (pi_mul_mem_Icc s'.2) h0
      rw [Subsingleton.elim (α := Fin 1) j j', Subtype.ext (mul_left_cancel₀ pi_ne_zero this)]
  topX k := k.elim0
  bottomX := ![1, 3]
  topX_strictMono k := k.elim0
  bottomX_strictMono := Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; norm_num
  topX_mem k := k.elim0
  bottomX_mem k := by
    fin_cases k
    exacts [show (0 : ℝ) < 1 ∧ (1 : ℝ) < 4 by norm_num, show (0 : ℝ) < 3 ∧ (3 : ℝ) < 4 by norm_num]
  arc_end _ b := by
    cases b
    · show maxArc 0 = !₂[3, 0, 0]
      apply vec_ext <;> norm_num
    · show maxArc 1 = !₂[1, 0, 0]
      apply vec_ext <;> norm_num
  circ_mem i := i.elim0
  arc_mem _ s hs := by
    refine ⟨⟨?_, ?_⟩, ⟨by norm_num [maxArc, vec_one], by norm_num [maxArc, vec_one]⟩, ⟨?_, ?_⟩⟩
    · show 0 < 2 + cos (π * s); linarith [neg_one_le_cos (π * s)]
    · show 2 + cos (π * s) < 4; linarith [cos_le_one (π * s)]
    · exact sin_pi_mul_pos hs
    · show sin (π * s) < h; linarith [sin_le_one (π * s)]

/-- The minimum `m`: the lower half-circle `minArc` in the box `4 × 2`. -/
def minT : Tangle minSkel where
  width := 4
  height := 2
  width_pos := by norm_num
  height_pos := by norm_num
  circ i := i.elim0
  arc _ := minArc
  circ_contDiff i := i.elim0
  arc_contDiff _ := contDiff_minArc
  circ_deriv_ne_zero i := i.elim0
  arc_deriv_ne_zero _ s _ := by rw [(hasDerivAt_minArc s).deriv]; exact smul_tan_ne_zero _
  injective := by
    rintro (⟨i, _⟩ | ⟨j, s⟩) (⟨i', _⟩ | ⟨j', s'⟩) hq
    · exact i.elim0
    · exact i.elim0
    · exact i'.elim0
    · have h0 := congrArg (· 0) hq
      simp only [Sum.elim_inr, minArc, vec_zero, sub_right_inj] at h0
      have := injOn_cos (pi_mul_mem_Icc s.2) (pi_mul_mem_Icc s'.2) h0
      rw [Subsingleton.elim (α := Fin 1) j j', Subtype.ext (mul_left_cancel₀ pi_ne_zero this)]
  topX := ![1, 3]
  bottomX k := k.elim0
  topX_strictMono := Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; norm_num
  bottomX_strictMono k := k.elim0
  topX_mem k := by
    fin_cases k
    exacts [show (0 : ℝ) < 1 ∧ (1 : ℝ) < 4 by norm_num, show (0 : ℝ) < 3 ∧ (3 : ℝ) < 4 by norm_num]
  bottomX_mem k := k.elim0
  arc_end _ b := by
    cases b
    · show minArc 0 = !₂[1, 0, 2]
      apply vec_ext <;> norm_num
    · show minArc 1 = !₂[3, 0, 2]
      apply vec_ext <;> norm_num
  circ_mem i := i.elim0
  arc_mem _ s hs := by
    refine ⟨⟨?_, ?_⟩, ⟨by norm_num [minArc, vec_one], by norm_num [minArc, vec_one]⟩, ⟨?_, ?_⟩⟩
    · show 0 < 2 - cos (π * s); linarith [cos_le_one (π * s)]
    · show 2 - cos (π * s) < 4; linarith [neg_one_le_cos (π * s)]
    · show 0 < 2 - sin (π * s); linarith [sin_le_one (π * s)]
    · show 2 - sin (π * s) < 2; linarith [sin_pi_mul_pos hs]

/-- The circle of radius `1` about `(2, 0, 2)` in the plane `y = 0`, as a map of `S¹`. -/
def vcirc (z : Circle) : EuclideanSpace ℝ (Fin 3) := !₂[2 + (z : ℂ).re, 0, 2 + (z : ℂ).im]

/-- The map `vcirc` sends the point `Circle.exp t` of the circle to `circPt t`. -/
theorem vcirc_exp (t : ℝ) : vcirc (Circle.exp t) = circPt t := by
  simp only [vcirc, circPt, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The composite of `Circle.exp` with `vcirc` is the curve `circPt`. -/
theorem vcirc_comp_exp : (fun t => vcirc (Circle.exp t)) = circPt := funext vcirc_exp

/-- The map `vcirc` is injective. -/
theorem vcirc_injective : Injective vcirc := fun z w h => by
  have h0 := congrArg (· 0) h; have h2 := congrArg (· 2) h
  simp only [vcirc, vec_zero, vec_two, add_right_inj] at h0 h2
  exact Circle.ext (Complex.ext h0 h2)

/-- The curve `circPt` is smooth. -/
theorem contDiff_circPt : ContDiff ℝ ∞ circPt :=
  contDiff_vec (by fun_prop) contDiff_const (by fun_prop)

/-- The vector `tan θ` is not zero. -/
theorem tan_ne_zero (θ : ℝ) : tan θ ≠ 0 := fun h => by
  have := norm_tan θ; rw [h, norm_zero] at this; exact zero_ne_one this

/-- The closed tangle `vcirc` (the unknot) in the box `4 × 5`. -/
def circT : Tangle (TangleSkeleton.ofLink 1) where
  width := 4
  height := 5
  width_pos := by norm_num
  height_pos := by norm_num
  circ _ := vcirc
  arc j := j.elim0
  circ_contDiff _ := by rw [vcirc_comp_exp]; exact contDiff_circPt
  arc_contDiff j := j.elim0
  circ_deriv_ne_zero _ t := by
    rw [vcirc_comp_exp, (hasDerivAt_circPt t).deriv]; exact tan_ne_zero t
  arc_deriv_ne_zero j := j.elim0
  injective := by
    rintro (⟨i, z⟩ | ⟨j, _⟩) (⟨i', z'⟩ | ⟨j', _⟩) hq
    · rw [Subsingleton.elim (α := Fin 1) i i', (vcirc_injective (a₁ := z) (a₂ := z') hq : z = z')]
    · exact j'.elim0
    · exact j.elim0
    · exact j.elim0
  topX k := k.elim0
  bottomX k := k.elim0
  topX_strictMono k := k.elim0
  bottomX_strictMono k := k.elim0
  topX_mem k := k.elim0
  bottomX_mem k := k.elim0
  arc_end j := j.elim0
  circ_mem _ z := by
    rw [← Circle.exp_arg z, vcirc_exp]
    refine ⟨⟨?_, ?_⟩, ⟨by norm_num [circPt, vec_one], by norm_num [circPt, vec_one]⟩, ⟨?_, ?_⟩⟩
    · show 0 < 2 + cos _; linarith [neg_one_le_cos (Complex.arg z)]
    · show 2 + cos _ < 4; linarith [cos_le_one (Complex.arg z)]
    · show 0 < 2 + sin _; linarith [neg_one_le_sin (Complex.arg z)]
    · show 2 + sin _ < 5; linarith [sin_le_one (Complex.arg z)]
  arc_mem j := j.elim0

end Kontsevich.RoundUnknot
