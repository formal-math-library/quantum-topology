/-
Two explicit singular knots with two double points, one for each order of the four preimages.
-/
import Canon.Lemmas.Knot.SingularLink
import Canon.Lemmas.Knot.SingularCurves

/-!
# The two singular knots with two double points

A singular knot with two double points has four preimages of double points on the circle.  Going
once around the circle one meets them either in the order `1 1 2 2`, where the two preimages of
each double point are neighbours, or in the order `1 2 1 2`, where they alternate.  This file
gives a closed curve in `ℝ³` for each case, with all its coincidences.

* `Knot.BasicSingular.parallelCurve`: the plane curve `t ↦ (sin t, cos 3t, 0)`.  Its double
  points are the images of the pairs of parameters `π/6, 5π/6` and `7π/6, 11π/6`: order
  `1 1 2 2`.
* `Knot.BasicSingular.crossedCurve`: the space curve
  `t ↦ (sin 2t (cos t + 1), sin 2t (sin t + 1), cos 2t)`.  Its double points are the images of
  the pairs of parameters `0, π` and `π/2, 3π/2`: order `1 2 1 2`.  No plane curve has this
  order, by the parity condition of Gauss.
* `Knot.BasicSingular.parallelKnot`, `Knot.BasicSingular.crossedKnot`: the two curves as
  singular links with one component and two double points.
-/

open scoped Manifold ContDiff Real

noncomputable section

namespace Knot

namespace BasicSingular

/-! ### Angles -/

/-- The square root of three is positive. -/
theorem sqrt_three_pos : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)

/-- The square of the square root of three is three. -/
theorem sqrt_three_sq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- The cosine of `5π/6` is `-√3/2`. -/
theorem cos_five_pi_div_six : Real.cos (5 * π / 6) = -(√3 / 2) := by
  rw [show 5 * π / 6 = π - π / 6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six]

/-- The sine of `5π/6` is `1/2`. -/
theorem sin_five_pi_div_six : Real.sin (5 * π / 6) = 1 / 2 := by
  rw [show 5 * π / 6 = π - π / 6 by ring, Real.sin_pi_sub, Real.sin_pi_div_six]

/-- The cosine of `7π/6` is `-√3/2`. -/
theorem cos_seven_pi_div_six : Real.cos (7 * π / 6) = -(√3 / 2) := by
  rw [show 7 * π / 6 = π / 6 + π by ring, Real.cos_add_pi, Real.cos_pi_div_six]

/-- The sine of `7π/6` is `-1/2`. -/
theorem sin_seven_pi_div_six : Real.sin (7 * π / 6) = -(1 / 2) := by
  rw [show 7 * π / 6 = π / 6 + π by ring, Real.sin_add_pi, Real.sin_pi_div_six]

/-- The cosine of `11π/6` is `√3/2`. -/
theorem cos_eleven_pi_div_six : Real.cos (11 * π / 6) = √3 / 2 := by
  rw [show 11 * π / 6 = 2 * π - π / 6 by ring, Real.cos_two_pi_sub, Real.cos_pi_div_six]

/-- The sine of `11π/6` is `-1/2`. -/
theorem sin_eleven_pi_div_six : Real.sin (11 * π / 6) = -(1 / 2) := by
  rw [show 11 * π / 6 = 2 * π - π / 6 by ring, Real.sin_two_pi_sub, Real.sin_pi_div_six]

/-- The cosine of `3π/2` is `0`. -/
theorem cos_three_pi_div_two : Real.cos (3 * π / 2) = 0 := by
  rw [show 3 * π / 2 = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]

/-- The sine of `3π/2` is `-1`. -/
theorem sin_three_pi_div_two : Real.sin (3 * π / 2) = -1 := by
  rw [show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]

/-- A parameter with the cosine and the sine of `a` is the same point of the circle as `a`. -/
theorem sameParam_of_cos_eq_of_sin_eq {p : Fin 1 × ℝ} {a : ℝ} (hc : Real.cos p.2 = Real.cos a)
    (hs : Real.sin p.2 = Real.sin a) : SameParam p (0, a) :=
  ⟨Subsingleton.elim _ _, exists_int_sub_eq_of_cos_eq_of_sin_eq hc hs⟩

/-- Two parameters in `[0, 2π)` that are the same point of the circle are equal. -/
theorem eq_of_sameParam_of_mem_Ico {a b : ℝ} (ha : a ∈ Set.Ico 0 (2 * π))
    (hb : b ∈ Set.Ico 0 (2 * π)) (h : SameParam ((0 : Fin 1), a) ((0 : Fin 1), b)) : a = b := by
  have h1 := h.eq_of_abs_sub_lt (by
    rw [abs_lt]
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2])
  exact (Prod.ext_iff.1 h1).2

/-! ### The curve with neighbouring preimages -/

/-- The plane Lissajous curve `t ↦ (sin t, cos 3t, 0)`. -/
def parallelCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.sin t, Real.cos (3 * t), 0]

/-- The preimages of the two double points of `parallelCurve`: the parameters `π/6` and `5π/6`
for the first one, `7π/6` and `11π/6` for the second one. -/
def parallelBranch (j : Fin 2) (b : Bool) : Fin 1 × ℝ :=
  (0, if j = 0 then (bif b then π / 6 else 5 * π / 6) else (bif b then 7 * π / 6 else 11 * π / 6))

/-- The curve `parallelCurve` is smooth. -/
theorem contDiff_parallelCurve : ContDiff ℝ ∞ parallelCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_sin
  · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  · exact contDiff_const

/-- The curve `parallelCurve` has period `2π`. -/
theorem periodic_parallelCurve : Function.Periodic parallelCurve (2 * π) := by
  intro t
  have h3 : 3 * (t + 2 * π) = 3 * t + (3 : ℕ) * (2 * π) := by push_cast; ring
  simp only [parallelCurve, h3, Real.sin_add_two_pi, Real.cos_add_nat_mul_two_pi]

/-- The velocity of `parallelCurve` at `t` is `(cos t, -3 sin 3t, 0)`. -/
theorem hasDerivAt_parallelCurve (t : ℝ) : HasDerivAt parallelCurve
    (!₂[Real.cos t, -(3 * Real.sin (3 * t)), 0] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact Real.hasDerivAt_sin t
  · exact hasDerivAt_cos_mul 3 t
  · exact hasDerivAt_const t (0 : ℝ)

/-- The velocity of `parallelCurve` vanishes nowhere. -/
theorem deriv_parallelCurve_ne_zero (t : ℝ) : deriv parallelCurve t ≠ 0 := by
  rw [(hasDerivAt_parallelCurve t).deriv]
  intro h
  have h0 : Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : -(3 * Real.sin (3 * t)) = 0 := congrFun (congrArg WithLp.ofLp h) 1
  rw [Real.sin_three_mul] at h1
  have hs : Real.sin t ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq t]
  have h2 : Real.sin t * (3 - 4 * Real.sin t ^ 2) = 0 := by ring_nf; ring_nf at h1; linarith
  rw [hs] at h2
  have h3 : Real.sin t = 0 := by linarith
  rw [h3] at hs
  norm_num at hs

/-- At a parameter with `cos² = 3/4` the curve `parallelCurve` is at `(sin t, 0, 0)`. -/
theorem parallelCurve_of_cos_sq {t : ℝ} (h : Real.cos t ^ 2 = 3 / 4) :
    parallelCurve t = !₂[Real.sin t, 0, 0] := by
  have h3 : Real.cos (3 * t) = 0 := by
    rw [Real.cos_three_mul]
    have : Real.cos t ^ 3 = Real.cos t * Real.cos t ^ 2 := by ring
    rw [this, h]
    ring
  simp [parallelCurve, h3]

/-- At a parameter with `cos² = 3/4` the velocity of `parallelCurve` is `(cos t, -6 sin t, 0)`. -/
theorem deriv_parallelCurve_of_cos_sq {t : ℝ} (h : Real.cos t ^ 2 = 3 / 4) :
    deriv parallelCurve t = !₂[Real.cos t, -(6 * Real.sin t), 0] := by
  rw [(hasDerivAt_parallelCurve t).deriv]
  have hs : Real.sin t ^ 2 = 1 / 4 := by nlinarith [Real.sin_sq_add_cos_sq t]
  have h3 : Real.sin (3 * t) = 2 * Real.sin t := by
    rw [Real.sin_three_mul]
    have : Real.sin t ^ 3 = Real.sin t * Real.sin t ^ 2 := by ring
    rw [this, hs]
    ring
  rw [h3, show 3 * (2 * Real.sin t) = 6 * Real.sin t by ring]

/-- The coincidences of `parallelCurve`: two parameters have the same image exactly when they
are the same point of the circle or the two preimages of one of the two double points. -/
theorem parallelCurve_eq_iff (p q : Fin 1 × ℝ) :
    parallelCurve p.2 = parallelCurve q.2 ↔
      SameParam p q ∨ ∃ j b, SameParam p (parallelBranch j b) ∧
        SameParam q (parallelBranch j !b) := by
  have h3 := sqrt_three_sq
  constructor
  · intro h
    have h0 : Real.sin p.2 = Real.sin q.2 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 : Real.cos (3 * p.2) = Real.cos (3 * q.2) := congrFun (congrArg WithLp.ofLp h) 1
    by_cases hc : Real.cos p.2 = Real.cos q.2
    · exact Or.inl ⟨Subsingleton.elim _ _, exists_int_sub_eq_of_cos_eq_of_sin_eq hc h0⟩
    right
    have e1 := Real.sin_sq_add_cos_sq p.2
    have e2 := Real.sin_sq_add_cos_sq q.2
    have hneg : Real.cos q.2 = -Real.cos p.2 := by
      have : (Real.cos p.2 - Real.cos q.2) * (Real.cos p.2 + Real.cos q.2) = 0 := by
        rw [h0] at e1
        ring_nf
        linarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd (by linarith) hc
      · linarith
    have hc0 : Real.cos p.2 ≠ 0 := by
      intro h'
      apply hc
      rw [hneg, h']
      simp
    rw [Real.cos_three_mul, Real.cos_three_mul, hneg] at h1
    have h4 : Real.cos p.2 * (4 * Real.cos p.2 ^ 2 - 3) = 0 := by ring_nf; ring_nf at h1; linarith
    have hsq : Real.cos p.2 ^ 2 = 3 / 4 := by
      have := (mul_eq_zero.1 h4).resolve_left hc0
      linarith
    have hsin : Real.sin p.2 = 1 / 2 ∨ Real.sin p.2 = -(1 / 2) := by
      have : (Real.sin p.2 - 1 / 2) * (Real.sin p.2 + 1 / 2) = 0 := by ring_nf; linarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have hcos : Real.cos p.2 = √3 / 2 ∨ Real.cos p.2 = -(√3 / 2) := by
      have : (Real.cos p.2 - √3 / 2) * (Real.cos p.2 + √3 / 2) = 0 := by ring_nf; linarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hsin with hs | hs <;> rcases hcos with hcs | hcs
    · refine ⟨0, true, sameParam_of_cos_eq_of_sin_eq ?_ ?_, sameParam_of_cos_eq_of_sin_eq ?_ ?_⟩
      · simp [hcs]
      · simp [hs]
      · simp [hneg, hcs, cos_five_pi_div_six]
      · simp [← h0, hs, sin_five_pi_div_six]
    · refine ⟨0, false, sameParam_of_cos_eq_of_sin_eq ?_ ?_, sameParam_of_cos_eq_of_sin_eq ?_ ?_⟩
      · simp [hcs, cos_five_pi_div_six]
      · simp [hs, sin_five_pi_div_six]
      · simp [hneg, hcs]
      · simp [← h0, hs]
    · refine ⟨1, false, sameParam_of_cos_eq_of_sin_eq ?_ ?_, sameParam_of_cos_eq_of_sin_eq ?_ ?_⟩
      · simp [hcs, cos_eleven_pi_div_six]
      · simp [hs, sin_eleven_pi_div_six]
      · simp [hneg, hcs, cos_seven_pi_div_six]
      · simp [← h0, hs, sin_seven_pi_div_six]
    · refine ⟨1, true, sameParam_of_cos_eq_of_sin_eq ?_ ?_, sameParam_of_cos_eq_of_sin_eq ?_ ?_⟩
      · simp [hcs, cos_seven_pi_div_six]
      · simp [hs, sin_seven_pi_div_six]
      · simp [hneg, hcs, cos_eleven_pi_div_six]
      · simp [← h0, hs, sin_eleven_pi_div_six]
  · have hper : ∀ {a b : Fin 1 × ℝ}, SameParam a b → parallelCurve a.2 = parallelCurve b.2 :=
      fun hab => eq_of_periodic_of_sub_eq_int_mul periodic_parallelCurve hab.2
    have hA : parallelCurve (π / 6) = parallelCurve (5 * π / 6) := by
      rw [parallelCurve_of_cos_sq (by rw [Real.cos_pi_div_six]; nlinarith),
        parallelCurve_of_cos_sq (by rw [cos_five_pi_div_six]; nlinarith),
        Real.sin_pi_div_six, sin_five_pi_div_six]
    have hB : parallelCurve (7 * π / 6) = parallelCurve (11 * π / 6) := by
      rw [parallelCurve_of_cos_sq (by rw [cos_seven_pi_div_six]; nlinarith),
        parallelCurve_of_cos_sq (by rw [cos_eleven_pi_div_six]; nlinarith),
        sin_seven_pi_div_six, sin_eleven_pi_div_six]
    rintro (h | ⟨j, b, h1, h2⟩)
    · exact hper h
    · rw [hper h1, hper h2]
      fin_cases j <;> cases b
      · exact hA.symm
      · exact hA
      · exact hB.symm
      · exact hB

/-- The four preimages of the double points of `parallelCurve` are different points of the
circle. -/
theorem parallelBranch_injective (j : Fin 2) (b : Bool) (j' : Fin 2) (b' : Bool)
    (h : SameParam (parallelBranch j b) (parallelBranch j' b')) : j = j' ∧ b = b' := by
  have hpi := Real.pi_pos
  have hmem : ∀ (j : Fin 2) (b : Bool), (parallelBranch j b).2 ∈ Set.Ico 0 (2 * π) := by
    intro j b
    fin_cases j <;> cases b <;> simp [parallelBranch] <;> constructor <;> linarith
  have h1 := eq_of_sameParam_of_mem_Ico (hmem j b) (hmem j' b') h
  fin_cases j <;> fin_cases j' <;> cases b <;> cases b' <;> simp [parallelBranch] at h1 ⊢

/-- The two branches of `parallelCurve` through each double point are transversal. -/
theorem parallelBranch_transversal (j : Fin 2) :
    LinearIndependent ℝ ![deriv parallelCurve (parallelBranch j true).2,
      deriv parallelCurve (parallelBranch j false).2] := by
  have h3 := sqrt_three_sq
  have h3' := sqrt_three_pos
  fin_cases j
  · have e1 : (parallelBranch 0 true).2 = π / 6 := by simp [parallelBranch]
    have e2 : (parallelBranch 0 false).2 = 5 * π / 6 := by simp [parallelBranch]
    show LinearIndependent ℝ ![deriv parallelCurve (parallelBranch 0 true).2,
      deriv parallelCurve (parallelBranch 0 false).2]
    rw [e1, e2, deriv_parallelCurve_of_cos_sq (by rw [Real.cos_pi_div_six]; nlinarith),
      deriv_parallelCurve_of_cos_sq (by rw [cos_five_pi_div_six]; nlinarith),
      Real.cos_pi_div_six, Real.sin_pi_div_six, cos_five_pi_div_six, sin_five_pi_div_six]
    refine linearIndependent_two fun x y hxy => ?_
    have h0 := hxy 0
    have h1 := hxy 1
    simp at h0 h1
    constructor <;> nlinarith
  · have e1 : (parallelBranch 1 true).2 = 7 * π / 6 := by simp [parallelBranch]
    have e2 : (parallelBranch 1 false).2 = 11 * π / 6 := by simp [parallelBranch]
    show LinearIndependent ℝ ![deriv parallelCurve (parallelBranch 1 true).2,
      deriv parallelCurve (parallelBranch 1 false).2]
    rw [e1, e2, deriv_parallelCurve_of_cos_sq (by rw [cos_seven_pi_div_six]; nlinarith),
      deriv_parallelCurve_of_cos_sq (by rw [cos_eleven_pi_div_six]; nlinarith),
      cos_seven_pi_div_six, sin_seven_pi_div_six, cos_eleven_pi_div_six, sin_eleven_pi_div_six]
    refine linearIndependent_two fun x y hxy => ?_
    have h0 := hxy 0
    have h1 := hxy 1
    simp at h0 h1
    constructor <;> nlinarith

/-- The singular knot `t ↦ (sin t, cos 3t, 0)` with two double points, whose preimages
`π/6, 5π/6` and `7π/6, 11π/6` are met in the order `1 1 2 2` along the circle. -/
def parallelKnot :
    MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 2 :=
  MarkedSingularLink.ofContDiff (fun _ => parallelCurve) parallelBranch
    (fun _ => contDiff_parallelCurve) (fun _ => deriv_parallelCurve_ne_zero)
    parallelCurve_eq_iff parallelBranch_injective parallelBranch_transversal

/-! ### The curve with alternating preimages -/

/-- The space curve `t ↦ (sin 2t (cos t + 1), sin 2t (sin t + 1), cos 2t)`. -/
def crossedCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.sin (2 * t) * (Real.cos t + 1), Real.sin (2 * t) * (Real.sin t + 1), Real.cos (2 * t)]

/-- The preimages of the two double points of `crossedCurve`: the parameters `0` and `π` for
the first one, `π/2` and `3π/2` for the second one. -/
def crossedBranch (j : Fin 2) (b : Bool) : Fin 1 × ℝ :=
  (0, if j = 0 then (bif b then 0 else π) else (bif b then π / 2 else 3 * π / 2))

/-- The curve `crossedCurve` is smooth. -/
theorem contDiff_crossedCurve : ContDiff ℝ ∞ crossedCurve := by
  have h2 : ContDiff ℝ ∞ fun t : ℝ => Real.sin (2 * t) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact h2.mul (Real.contDiff_cos.add contDiff_const)
  · exact h2.mul (Real.contDiff_sin.add contDiff_const)
  · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

/-- The curve `crossedCurve` has period `2π`. -/
theorem periodic_crossedCurve : Function.Periodic crossedCurve (2 * π) := by
  intro t
  have h2 : 2 * (t + 2 * π) = 2 * t + (2 : ℕ) * (2 * π) := by push_cast; ring
  simp only [crossedCurve, h2, Real.sin_add_two_pi, Real.cos_add_two_pi,
    Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]

/-- The velocity of `crossedCurve`. -/
theorem hasDerivAt_crossedCurve (t : ℝ) : HasDerivAt crossedCurve
    (!₂[2 * Real.cos (2 * t) * (Real.cos t + 1) + Real.sin (2 * t) * (-Real.sin t),
        2 * Real.cos (2 * t) * (Real.sin t + 1) + Real.sin (2 * t) * Real.cos t,
        -(2 * Real.sin (2 * t))] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact (hasDerivAt_sin_mul 2 t).mul ((Real.hasDerivAt_cos t).add_const 1)
  · exact (hasDerivAt_sin_mul 2 t).mul ((Real.hasDerivAt_sin t).add_const 1)
  · exact hasDerivAt_cos_mul 2 t

/-- The velocity of `crossedCurve` vanishes nowhere. -/
theorem deriv_crossedCurve_ne_zero (t : ℝ) : deriv crossedCurve t ≠ 0 := by
  rw [(hasDerivAt_crossedCurve t).deriv]
  intro h
  have h0 : 2 * Real.cos (2 * t) * (Real.cos t + 1) + Real.sin (2 * t) * (-Real.sin t) = 0 :=
    congrFun (congrArg WithLp.ofLp h) 0
  have h1 : 2 * Real.cos (2 * t) * (Real.sin t + 1) + Real.sin (2 * t) * Real.cos t = 0 :=
    congrFun (congrArg WithLp.ofLp h) 1
  have h2 : -(2 * Real.sin (2 * t)) = 0 := congrFun (congrArg WithLp.ofLp h) 2
  have hs : Real.sin (2 * t) = 0 := by linarith
  have hc : Real.cos (2 * t) ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq (2 * t)]
  have hc0 : Real.cos (2 * t) ≠ 0 := by
    intro h'
    rw [h'] at hc
    norm_num at hc
  rw [hs] at h0 h1
  have e0 : Real.cos t + 1 = 0 := by
    have : Real.cos (2 * t) * (Real.cos t + 1) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hc0
  have e1 : Real.sin t + 1 = 0 := by
    have : Real.cos (2 * t) * (Real.sin t + 1) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hc0
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- Where `sin t cos t = 0` the curve `crossedCurve` is at `(0, 0, 2 cos² t - 1)`. -/
theorem crossedCurve_of_sin_mul_cos {t : ℝ} (h : Real.sin t * Real.cos t = 0) :
    crossedCurve t = !₂[0, 0, 2 * Real.cos t ^ 2 - 1] := by
  have h2 : Real.sin (2 * t) = 0 := by rw [Real.sin_two_mul]; linarith
  simp [crossedCurve, h2, Real.cos_two_mul]

/-- The coincidences of `crossedCurve`: two parameters have the same image exactly when they
are the same point of the circle or the two preimages of one of the two double points. -/
theorem crossedCurve_eq_iff (p q : Fin 1 × ℝ) :
    crossedCurve p.2 = crossedCurve q.2 ↔
      SameParam p q ∨ ∃ j b, SameParam p (crossedBranch j b) ∧
        SameParam q (crossedBranch j !b) := by
  constructor
  · intro h
    have h0 : Real.sin (2 * p.2) * (Real.cos p.2 + 1) = Real.sin (2 * q.2) * (Real.cos q.2 + 1) :=
      congrFun (congrArg WithLp.ofLp h) 0
    have h1 : Real.sin (2 * p.2) * (Real.sin p.2 + 1) = Real.sin (2 * q.2) * (Real.sin q.2 + 1) :=
      congrFun (congrArg WithLp.ofLp h) 1
    have h2 : Real.cos (2 * p.2) = Real.cos (2 * q.2) := congrFun (congrArg WithLp.ofLp h) 2
    rw [Real.sin_two_mul, Real.sin_two_mul] at h0 h1
    rw [Real.cos_two_mul, Real.cos_two_mul] at h2
    have e1 := Real.sin_sq_add_cos_sq p.2
    have e2 := Real.sin_sq_add_cos_sq q.2
    set c := Real.cos p.2 with hc
    set d := Real.sin p.2 with hd
    set c' := Real.cos q.2 with hc'
    set d' := Real.sin q.2 with hd'
    have hcc : c = c' ∨ c = -c' := by
      have : c ^ 2 = c' ^ 2 := by linarith
      exact sq_eq_sq_iff_eq_or_eq_neg.mp this
    have hdd : d = d' ∨ d = -d' := by
      have : d ^ 2 = d' ^ 2 := by nlinarith
      exact sq_eq_sq_iff_eq_or_eq_neg.mp this
    by_cases hsame : c = c' ∧ d = d'
    · exact Or.inl ⟨Subsingleton.elim _ _, exists_int_sub_eq_of_cos_eq_of_sin_eq hsame.1 hsame.2⟩
    right
    have hprod : d' * c' = 0 := by
      rcases hcc with h3 | h3 <;> rcases hdd with h4 | h4
      · exact absurd ⟨h3, h4⟩ hsame
      · rw [h3, h4] at h1
        linear_combination (-1 / 4 : ℝ) * h1
      · rw [h3, h4] at h0
        linear_combination (-1 / 4 : ℝ) * h0
      · rw [h3, h4] at h0
        have : (d' * c') ^ 2 = 0 := by linear_combination (-1 / 4 : ℝ) * d' * h0
        exact (pow_eq_zero_iff two_ne_zero).1 this
    rcases mul_eq_zero.1 hprod with h5 | h5
    · -- `sin q = 0`: the double point of the parameters `0` and `π`
      have hd0 : d = 0 := by rcases hdd with h4 | h4 <;> simp [h4, h5]
      have hcneg : c = -c' := by
        rcases hcc with h3 | h3
        · exact absurd ⟨h3, hd0.trans h5.symm⟩ hsame
        · exact h3
      have hc1 : c' = 1 ∨ c' = -1 := by
        have : c' ^ 2 = 1 ^ 2 := by rw [h5] at e2; linarith
        exact sq_eq_sq_iff_eq_or_eq_neg.mp this
      rcases hc1 with h6 | h6
      · refine ⟨0, false, sameParam_of_cos_eq_of_sin_eq (a := π) ?_ ?_,
          sameParam_of_cos_eq_of_sin_eq (a := 0) ?_ ?_⟩
        · rw [Real.cos_pi]; exact hcneg.trans (by rw [h6])
        · rw [Real.sin_pi]; exact hd0
        · rw [Real.cos_zero]; exact h6
        · rw [Real.sin_zero]; exact h5
      · refine ⟨0, true, sameParam_of_cos_eq_of_sin_eq (a := 0) ?_ ?_,
          sameParam_of_cos_eq_of_sin_eq (a := π) ?_ ?_⟩
        · rw [Real.cos_zero]; exact hcneg.trans (by rw [h6, neg_neg])
        · rw [Real.sin_zero]; exact hd0
        · rw [Real.cos_pi]; exact h6
        · rw [Real.sin_pi]; exact h5
    · -- `cos q = 0`: the double point of the parameters `π/2` and `3π/2`
      have hc0 : c = 0 := by rcases hcc with h3 | h3 <;> simp [h3, h5]
      have hdneg : d = -d' := by
        rcases hdd with h4 | h4
        · exact absurd ⟨hc0.trans h5.symm, h4⟩ hsame
        · exact h4
      have hd1 : d' = 1 ∨ d' = -1 := by
        have : d' ^ 2 = 1 ^ 2 := by rw [h5] at e2; linarith
        exact sq_eq_sq_iff_eq_or_eq_neg.mp this
      rcases hd1 with h6 | h6
      · refine ⟨1, false, sameParam_of_cos_eq_of_sin_eq (a := 3 * π / 2) ?_ ?_,
          sameParam_of_cos_eq_of_sin_eq (a := π / 2) ?_ ?_⟩
        · rw [cos_three_pi_div_two]; exact hc0
        · rw [sin_three_pi_div_two]; exact hdneg.trans (by rw [h6])
        · rw [Real.cos_pi_div_two]; exact h5
        · rw [Real.sin_pi_div_two]; exact h6
      · refine ⟨1, true, sameParam_of_cos_eq_of_sin_eq (a := π / 2) ?_ ?_,
          sameParam_of_cos_eq_of_sin_eq (a := 3 * π / 2) ?_ ?_⟩
        · rw [Real.cos_pi_div_two]; exact hc0
        · rw [Real.sin_pi_div_two]; exact hdneg.trans (by rw [h6, neg_neg])
        · rw [cos_three_pi_div_two]; exact h5
        · rw [sin_three_pi_div_two]; exact h6
  · have hper : ∀ {a b : Fin 1 × ℝ}, SameParam a b → crossedCurve a.2 = crossedCurve b.2 :=
      fun hab => eq_of_periodic_of_sub_eq_int_mul periodic_crossedCurve hab.2
    have hA : crossedCurve 0 = crossedCurve π := by
      rw [crossedCurve_of_sin_mul_cos (by simp), crossedCurve_of_sin_mul_cos (by simp)]
      simp
    have hB : crossedCurve (π / 2) = crossedCurve (3 * π / 2) := by
      rw [crossedCurve_of_sin_mul_cos (by simp),
        crossedCurve_of_sin_mul_cos (by simp [cos_three_pi_div_two])]
      simp [cos_three_pi_div_two]
    rintro (h | ⟨j, b, h1, h2⟩)
    · exact hper h
    · rw [hper h1, hper h2]
      fin_cases j <;> cases b
      · exact hA.symm
      · exact hA
      · exact hB.symm
      · exact hB

/-- The four preimages of the double points of `crossedCurve` are different points of the
circle. -/
theorem crossedBranch_injective (j : Fin 2) (b : Bool) (j' : Fin 2) (b' : Bool)
    (h : SameParam (crossedBranch j b) (crossedBranch j' b')) : j = j' ∧ b = b' := by
  have hpi := Real.pi_pos
  have hmem : ∀ (j : Fin 2) (b : Bool), (crossedBranch j b).2 ∈ Set.Ico 0 (2 * π) := by
    intro j b
    fin_cases j <;> cases b <;> refine ⟨?_, ?_⟩ <;> simp [crossedBranch] <;> linarith
  have h1 := eq_of_sameParam_of_mem_Ico (hmem j b) (hmem j' b') h
  fin_cases j <;> fin_cases j' <;> cases b <;> cases b' <;> simp [crossedBranch] at h1 ⊢ <;>
    linarith

/-- The two branches of `crossedCurve` through each double point are transversal: the
velocities are `(4, 2, 0)` and `(0, 2, 0)` at the first double point, `(-2, -4, 0)` and
`(-2, 0, 0)` at the second one. -/
theorem crossedBranch_transversal (j : Fin 2) :
    LinearIndependent ℝ ![deriv crossedCurve (crossedBranch j true).2,
      deriv crossedCurve (crossedBranch j false).2] := by
  fin_cases j
  · have e1 : (crossedBranch 0 true).2 = 0 := by simp [crossedBranch]
    have e2 : (crossedBranch 0 false).2 = π := by simp [crossedBranch]
    show LinearIndependent ℝ ![deriv crossedCurve (crossedBranch 0 true).2,
      deriv crossedCurve (crossedBranch 0 false).2]
    rw [e1, e2, (hasDerivAt_crossedCurve 0).deriv, (hasDerivAt_crossedCurve π).deriv]
    refine linearIndependent_two fun x y hxy => ?_
    have h0 := hxy 0
    have h1 := hxy 1
    simp at h0 h1
    constructor <;> linarith
  · have e1 : (crossedBranch 1 true).2 = π / 2 := by simp [crossedBranch]
    have e2 : (crossedBranch 1 false).2 = 3 * π / 2 := by simp [crossedBranch]
    have e3 : 2 * (π / 2) = π := by ring
    have e4 : 2 * (3 * π / 2) = π + (1 : ℕ) * (2 * π) := by push_cast; ring
    show LinearIndependent ℝ ![deriv crossedCurve (crossedBranch 1 true).2,
      deriv crossedCurve (crossedBranch 1 false).2]
    rw [e1, e2, (hasDerivAt_crossedCurve (π / 2)).deriv,
      (hasDerivAt_crossedCurve (3 * π / 2)).deriv, e3, e4, Real.cos_add_nat_mul_two_pi,
      Real.sin_add_nat_mul_two_pi]
    refine linearIndependent_two fun x y hxy => ?_
    have h0 := hxy 0
    have h1 := hxy 1
    simp [cos_three_pi_div_two, sin_three_pi_div_two] at h0 h1
    constructor <;> linarith

/-- The singular knot `t ↦ (sin 2t (cos t + 1), sin 2t (sin t + 1), cos 2t)` with two double
points, whose preimages `0, π` and `π/2, 3π/2` are met in the order `1 2 1 2` along the
circle. -/
def crossedKnot :
    MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 2 :=
  MarkedSingularLink.ofContDiff (fun _ => crossedCurve) crossedBranch
    (fun _ => contDiff_crossedCurve) (fun _ => deriv_crossedCurve_ne_zero)
    crossedCurve_eq_iff crossedBranch_injective crossedBranch_transversal

/-! ### The two knots and the order of their double points -/

/-- There is a singular knot in `ℝ³` with two double points whose four preimages are met in the
order `1 1 2 2` along the circle: the curve `t ↦ (sin t, cos 3t, 0)`, with the first double
point at the parameters `π/6 < 5π/6` and the second one at `7π/6 < 11π/6`. -/
theorem exists_singularKnot_parallel :
    ∃ K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 2,
      (∀ t, K 0 t = !₂[Real.sin t, Real.cos (3 * t), 0]) ∧
        K.branch 0 true = (0, π / 6) ∧ K.branch 0 false = (0, 5 * π / 6) ∧
        K.branch 1 true = (0, 7 * π / 6) ∧ K.branch 1 false = (0, 11 * π / 6) ∧
        0 < π / 6 ∧ π / 6 < 5 * π / 6 ∧ 5 * π / 6 < 7 * π / 6 ∧ 7 * π / 6 < 11 * π / 6 ∧
        11 * π / 6 < 2 * π := by
  have hpi := Real.pi_pos
  refine ⟨parallelKnot, fun t => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | linarith
    | simp [parallelKnot, parallelBranch]

/-- There is a singular knot in `ℝ³` with two double points whose four preimages are met in the
order `1 2 1 2` along the circle: the curve
`t ↦ (sin 2t (cos t + 1), sin 2t (sin t + 1), cos 2t)`, with the first double point at the
parameters `0 < π` and the second one at `π/2 < 3π/2`. -/
theorem exists_singularKnot_crossed :
    ∃ K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 2,
      (∀ t, K 0 t = !₂[Real.sin (2 * t) * (Real.cos t + 1),
          Real.sin (2 * t) * (Real.sin t + 1), Real.cos (2 * t)]) ∧
        K.branch 0 true = (0, 0) ∧ K.branch 1 true = (0, π / 2) ∧
        K.branch 0 false = (0, π) ∧ K.branch 1 false = (0, 3 * π / 2) ∧
        0 < π / 2 ∧ π / 2 < π ∧ π < 3 * π / 2 ∧ 3 * π / 2 < 2 * π := by
  have hpi := Real.pi_pos
  refine ⟨crossedKnot, fun t => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | linarith
    | simp [crossedKnot, crossedBranch]

end BasicSingular

end Knot
