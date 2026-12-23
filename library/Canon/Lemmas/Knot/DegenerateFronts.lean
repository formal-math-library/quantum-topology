import Canon.Lemmas.Knot.FlyingSaucer

/-!
# Two Legendrian links with degenerate fronts

`fan` consists of three tilted copies of the flying saucer.  Its front has a triple point at
`(0, 1)`, and no double point of its front lies at a turning point of `x`.  `flatCusp` is a knot
whose front is embedded and has, at `x' = 0`, cusps with `x'' = 0`.  Both are tangent to the planes
`dz = y dx`.
-/

namespace Knot.Link.FlyingSaucer

open scoped Manifold ContDiff
open Real Set

noncomputable section

/-- Saucers with different tilts, none of them moved, meet nowhere. -/
theorem eq_of_curve_tilt {a b s t : ℝ} (h : curve a 0 0 s = curve b 0 0 t) : a = b := by
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  have h2 := congrArg (· 2) h
  simp [curve] at h0 h1 h2
  have hs := sin_sq_add_cos_sq s
  have ht := sin_sq_add_cos_sq t
  have e : sin s ^ 2 = sin t ^ 2 := by rw [h0] at hs; linarith
  rw [h0] at h1 h2
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ e with e' | e'
  · rw [e'] at h1; linarith
  · rw [e'] at h1 h2
    have hd : a - b = -6 * (sin t * cos t) := by linarith
    have h3 : -2 * sin t ^ 3 + (a - b) * cos t = 0 := by
      linarith [show (-sin t) ^ 3 = -(sin t ^ 3) by ring]
    rw [hd] at h3
    have h4 : sin t * (2 * sin t ^ 2 + 6 * cos t ^ 2) = 0 := by linear_combination -h3
    rcases mul_eq_zero.1 h4 with h' | h'
    · rw [h'] at hd; linarith
    · nlinarith

/-- The tilts of the three saucers of `fan`. -/
def fanTilt : Fin 3 → ℝ := fun i => i

/-- Three saucers through one point of the front. -/
def fan : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 3 :=
  Link.ofContDiff (fun i => curve (fanTilt i) 0 0) (fun _ => contDiff_curve _ _ _)
    (fun _ => periodic_curve _ _ _) (fun _ t => deriv_curve_ne_zero _ _ _ t)
    fun i j s t h => by
      have hij : i = j := by
        have := eq_of_curve_tilt h
        exact Fin.ext (by simpa [fanTilt] using this)
      subst hij
      exact ⟨rfl, angle_eq_of_front (congrArg (· 0) h) (congrArg (· 2) h)⟩

/-- The saucers of `fan` are tangent to the planes `dz = y dx`. -/
theorem deriv_fan_two (i : Fin 3) (t : ℝ) :
    deriv (fan i) t 2 = fan i t 1 * deriv (fan i) t 0 := by
  obtain ⟨h0, -, h2⟩ := deriv_curve (fanTilt i) 0 0 t
  change deriv (curve (fanTilt i) 0 0) t 2 =
    curve (fanTilt i) 0 0 t 1 * deriv (curve (fanTilt i) 0 0) t 0
  rw [h0, h2]
  simp [curve]
  ring

/-- All three saucers of `fan` pass, at the parameter `π / 2`, over the point `(0, 1)` of the
front. -/
theorem fan_pi_div_two (i : Fin 3) : fan i (π / 2) 0 = 0 ∧ fan i (π / 2) 2 = 1 := by
  simp [fan, curve]

/-- The velocity in `x` of the saucers of `fan`. -/
theorem deriv_fan_zero (i : Fin 3) (t : ℝ) : deriv (fan i) t 0 = -sin t :=
  (deriv_curve (fanTilt i) 0 0 t).1

/-- Where `x' = 0` on a saucer of `fan` the second derivative of `x` is not zero. -/
theorem deriv_deriv_fan_zero (i : Fin 3) (t : ℝ) (h : deriv (fan i) t 0 = 0) :
    deriv (fun u => deriv (fan i) u 0) t ≠ 0 := by
  rw [funext (deriv_fan_zero i)]
  simp only [deriv.fun_neg', Real.deriv_sin, ne_eq, neg_eq_zero]
  rw [deriv_fan_zero, neg_eq_zero] at h
  intro hc
  nlinarith [sin_sq_add_cos_sq t]

/-- A double point of the front of `fan` is not at a turning point of `x`. -/
theorem deriv_fan_ne_zero_of_front {i j : Fin 3} {s t : ℝ} (h0 : fan i s 0 = fan j t 0)
    (h2 : fan i s 2 = fan j t 2) (hne : ¬ Diagram.SameParam i j s t) :
    deriv (fan i) s 0 ≠ 0 := by
  rw [deriv_fan_zero, neg_ne_zero]
  intro hs
  by_cases hij : i = j
  · subst hij
    exact hne ⟨rfl, angle_eq_of_front h0 h2⟩
  simp [fan, curve] at h0 h2
  have hs' := sin_sq_add_cos_sq s
  have ht' := sin_sq_add_cos_sq t
  have ht : sin t = 0 := by
    have : sin t ^ 2 = 0 := by rw [h0, hs] at hs'; nlinarith
    exact pow_eq_zero_iff (by norm_num) |>.1 this
  rw [hs, ht, h0] at h2
  have hc : cos t ≠ 0 := fun hc => by rw [ht, hc] at ht'; norm_num at ht'
  have h3 : (fanTilt i - fanTilt j) * cos t = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h' | h'
  · exact hij (Fin.ext (by simpa [fanTilt, sub_eq_zero] using h'))
  · exact hc h'

/-- The curve `(cos t - cos³ t / 3, 5 sin t cos t, -sin⁵ t)`. -/
def flatCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[cos t - cos t ^ 3 / 3, 5 * (sin t * cos t), -sin t ^ 5]

/-- The curve of `flatCusp` is smooth. -/
theorem contDiff_flatCurve : ContDiff ℝ ∞ flatCurve := by
  rw [contDiff_euclidean]
  intro k
  fin_cases k <;> simp only [flatCurve] <;> simp <;> fun_prop

/-- The coordinates of the velocity of `flatCurve`. -/
theorem deriv_flatCurve (t : ℝ) :
    deriv flatCurve t 0 = -sin t ^ 3 ∧
      deriv flatCurve t 1 = 5 * (cos t * cos t - sin t * sin t) ∧
      deriv flatCurve t 2 = -5 * sin t ^ 4 * cos t := by
  have hd : DifferentiableAt ℝ flatCurve t :=
    contDiff_flatCurve.differentiable (by simp) t
  refine ⟨?_, ?_, ?_⟩ <;> rw [deriv_euclidean_apply hd]
  · change deriv (fun u => cos u - cos u ^ 3 / 3) t = _
    have h := (hasDerivAt_cos t).sub (((hasDerivAt_cos t).pow 3).div_const 3)
    exact h.deriv.trans (by
      push_cast
      linear_combination sin t * sin_sq_add_cos_sq t)
  · change deriv (fun u => 5 * (sin u * cos u)) t = _
    have h := ((hasDerivAt_sin t).mul (hasDerivAt_cos t)).const_mul 5
    exact h.deriv.trans (by ring)
  · change deriv (fun u => -sin u ^ 5) t = _
    have h := ((hasDerivAt_sin t).pow 5).neg
    exact h.deriv.trans (by push_cast; ring)

/-- Equal points of the front of `flatCurve` come from one point of the circle. -/
theorem angle_eq_of_flatFront {s t : ℝ} (h0 : flatCurve s 0 = flatCurve t 0)
    (h2 : flatCurve s 2 = flatCurve t 2) : ∃ k : ℤ, s - t = k * (2 * π) := by
  simp [flatCurve] at h0 h2
  refine angle_eq ?_ ((Odd.strictMono_pow (R := ℝ) ⟨2, by norm_num⟩).injective h2)
  have hs := cos_sq_le_one s
  have ht := cos_sq_le_one t
  by_contra hne
  have hd : cos s - cos t ≠ 0 := sub_ne_zero.2 hne
  have h3 : cos s ^ 2 + cos s * cos t + cos t ^ 2 = 3 :=
    mul_left_cancel₀ hd (by linear_combination -3 * h0)
  have h4 : (cos s - cos t) ^ 2 = 0 := by nlinarith [sq_nonneg (cos s - cos t)]
  exact hd (pow_eq_zero_iff (by norm_num) |>.1 h4)

/-- A knot whose front is embedded and has flat cusps. -/
def flatCusp : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => flatCurve) (fun _ => contDiff_flatCurve)
    (fun _ t => by simp [flatCurve, sin_add_two_pi, cos_add_two_pi])
    (fun _ t h => by
      obtain ⟨h0, h1, -⟩ := deriv_flatCurve t
      rw [h] at h0 h1
      simp only [PiLp.zero_apply] at h0 h1
      have hs : sin t = 0 := by
        have : sin t ^ 3 = 0 := by linarith
        exact pow_eq_zero_iff (by norm_num) |>.1 this
      nlinarith [sin_sq_add_cos_sq t])
    fun i j _ _ h => ⟨Subsingleton.elim i j,
      angle_eq_of_flatFront (congrArg (· 0) h) (congrArg (· 2) h)⟩

/-- The knot `flatCusp` is tangent to the planes `dz = y dx`. -/
theorem deriv_flatCusp_two (i : Fin 1) (t : ℝ) :
    deriv (flatCusp i) t 2 = flatCusp i t 1 * deriv (flatCusp i) t 0 := by
  obtain ⟨h0, -, h2⟩ := deriv_flatCurve t
  change deriv flatCurve t 2 = flatCurve t 1 * deriv flatCurve t 0
  rw [h0, h2]
  simp [flatCurve]
  ring

/-- At the parameter `0` of `flatCusp` both `x'` and `x''` are zero. -/
theorem deriv_flatCusp_zero :
    deriv (flatCusp 0) 0 0 = 0 ∧ deriv (fun u => deriv (flatCusp 0) u 0) 0 = 0 := by
  have e : (fun u => deriv (flatCusp 0) u 0) = fun u => -sin u ^ 3 :=
    funext fun u => (deriv_flatCurve u).1
  refine ⟨?_, ?_⟩
  · exact (congrFun e 0).trans (by simp)
  · rw [e]
    simp

/-- The front of `flatCusp` has no double point. -/
theorem sameParam_of_flatCusp_front {i j : Fin 1} {s t : ℝ}
    (h0 : flatCusp i s 0 = flatCusp j t 0) (h2 : flatCusp i s 2 = flatCusp j t 2) :
    Diagram.SameParam i j s t :=
  ⟨Subsingleton.elim i j, angle_eq_of_flatFront h0 h2⟩

end

end Knot.Link.FlyingSaucer
