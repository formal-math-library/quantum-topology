/-
Raising the maximum of the round unknot: an explicit movement of a critical point.
-/
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Morse
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Knot.Translate
import Canon.Lemmas.Kontsevich.MorseLinks
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Raising the maximum of the round unknot

The round unknot `s ↦ (cos s, 0, sin s)` has two critical points of the height, its highest point
`(0, 0, 1)` and its lowest point `(0, 0, -1)`.  The family of knots
`s ↦ (cos s, 0, sin s + a * ρ (sin s))`, where `ρ` is a smooth non-decreasing function that
vanishes up to the height `1 / 2` and equals `1` at the height `1`, pushes the part of the circle
above the height `1 / 2` upwards; with `a` running from `0` to `1` it moves the maximum from the
height `1` to the height `2`, keeps the rest of the circle in place and creates no critical point.

## Main definitions and results

* `Knot.raiseMaximum u`: the knot of the family at the time `u`.
* `Knot.isSmoothFamily_raiseMaximum`, `Knot.raiseMaximum_zero`: the family is an isotopy of the
  round unknot.
* `Knot.raiseMaximum_apply_of_notMem`: the points of the round unknot outside the closed unit ball
  about its highest point do not move.
* `Knot.raiseMaximum_apply_eq_of_deriv_height_eq_zero`: at every time, the part of the knot that
  started in that ball has one critical point, the highest point of the knot.
* `Knot.raiseMaximum_one_apply_pi_div_two`: at the time `1` the maximum is at the height `2`.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

/-- The profile of the push: zero up to `1 / 2`, then smoothly increasing, and `1` from `1` on. -/
def raiseProfile (z : ℝ) : ℝ := Real.smoothTransition (2 * z - 1)

/-- The profile of the push vanishes up to the height `1 / 2`. -/
theorem raiseProfile_of_le {z : ℝ} (hz : z ≤ 1 / 2) : raiseProfile z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The profile of the push takes the value `1` at the height `1`. -/
theorem raiseProfile_one : raiseProfile 1 = 1 :=
  Real.smoothTransition.one_of_one_le (by norm_num)

/-- The profile of the push is nonnegative. -/
theorem raiseProfile_nonneg (z : ℝ) : 0 ≤ raiseProfile z := Real.smoothTransition.nonneg _

/-- The profile of the push is at most `1`. -/
theorem raiseProfile_le_one (z : ℝ) : raiseProfile z ≤ 1 := Real.smoothTransition.le_one _

/-- The profile of the push is non-decreasing. -/
theorem monotone_raiseProfile : Monotone raiseProfile := fun _ _ h =>
  Real.smoothTransition.monotone (by linarith)

/-- The profile of the push is smooth. -/
theorem contDiff_raiseProfile : ContDiff ℝ ∞ raiseProfile :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The derivative of the profile of the push is nonnegative. -/
theorem deriv_raiseProfile_nonneg (z : ℝ) : 0 ≤ deriv raiseProfile z :=
  monotone_raiseProfile.deriv_nonneg

/-- The round circle with the part above the height `1 / 2` pushed upwards by the amount `a`. -/
def raisedRoundCurve (a : ℝ) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos s, 0, Real.sin s + a * raiseProfile (Real.sin s)]

/-- Pushed by the amount `0`, the round circle is the round circle. -/
theorem raisedRoundCurve_zero (s : ℝ) : raisedRoundCurve 0 s = Kontsevich.roundCurve s := by
  simp [raisedRoundCurve, Kontsevich.roundCurve]

/-- The pushed round circle is periodic of period `2π` in its parameter. -/
theorem periodic_raisedRoundCurve (a : ℝ) :
    Function.Periodic (raisedRoundCurve a) (2 * Real.pi) := by
  intro s
  simp only [raisedRoundCurve, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The velocity of the round circle pushed by the amount `a` at the parameter `s` is `(-sin s, 0,
cos s * (1 + a * ρ' (sin s)))`, where `ρ` is the profile of the push. -/
theorem hasDerivAt_raisedRoundCurve (a s : ℝ) :
    HasDerivAt (raisedRoundCurve a)
      (!₂[-Real.sin s, 0, Real.cos s * (1 + a * deriv raiseProfile (Real.sin s))] :
        EuclideanSpace ℝ (Fin 3)) s := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact Real.hasDerivAt_cos s
  · exact hasDerivAt_const s (0 : ℝ)
  · have hp : HasDerivAt raiseProfile (deriv raiseProfile (Real.sin s)) (Real.sin s) :=
      ((contDiff_raiseProfile.differentiable (by simp)) _).hasDerivAt
    have h : HasDerivAt (fun s => Real.sin s + a * raiseProfile (Real.sin s))
        (Real.cos s + a * (deriv raiseProfile (Real.sin s) * Real.cos s)) s :=
      (Real.hasDerivAt_sin s).add ((hp.comp s (Real.hasDerivAt_sin s)).const_mul a)
    have e : Real.cos s * (1 + a * deriv raiseProfile (Real.sin s)) =
        Real.cos s + a * (deriv raiseProfile (Real.sin s) * Real.cos s) := by ring
    show HasDerivAt (fun s => Real.sin s + a * raiseProfile (Real.sin s))
      (Real.cos s * (1 + a * deriv raiseProfile (Real.sin s))) s
    rw [e]
    exact h

/-- For `a ≥ 0` the velocity of the round circle pushed by the amount `a` vanishes nowhere. -/
theorem deriv_raisedRoundCurve_ne_zero {a : ℝ} (ha : 0 ≤ a) (s : ℝ) :
    deriv (raisedRoundCurve a) s ≠ 0 := by
  rw [(hasDerivAt_raisedRoundCurve a s).deriv]
  intro h
  have h0 : -Real.sin s = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h2 : Real.cos s * (1 + a * deriv raiseProfile (Real.sin s)) = 0 :=
    congrFun (congrArg WithLp.ofLp h) 2
  have hpos : 0 < 1 + a * deriv raiseProfile (Real.sin s) := by
    have := mul_nonneg ha (deriv_raiseProfile_nonneg (Real.sin s))
    linarith
  have hc : Real.cos s = 0 := (mul_eq_zero.1 h2).resolve_right hpos.ne'
  have := Real.sin_sq_add_cos_sq s
  nlinarith

/-- The push `z ↦ z + a * ρ z` of the heights is injective for `a ≥ 0`. -/
theorem add_mul_raiseProfile_injective {a : ℝ} (ha : 0 ≤ a) :
    Function.Injective fun z => z + a * raiseProfile z := by
  have hmono : StrictMono fun z => z + a * raiseProfile z := fun x y hxy =>
    add_lt_add_of_lt_of_le hxy (mul_le_mul_of_nonneg_left (monotone_raiseProfile hxy.le) ha)
  exact hmono.injective

/-- For `a ≥ 0` two parameters with the same point on the round circle pushed by the amount `a`
differ by a multiple of `2π`. -/
theorem raisedRoundCurve_injective {a : ℝ} (ha : 0 ≤ a) {s t : ℝ}
    (h : raisedRoundCurve a s = raisedRoundCurve a t) : ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : Real.cos s = Real.cos t := congrFun (congrArg WithLp.ofLp h) 0
  have h2 : Real.sin s + a * raiseProfile (Real.sin s) =
      Real.sin t + a * raiseProfile (Real.sin t) := congrFun (congrArg WithLp.ofLp h) 2
  exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h0 (add_mul_raiseProfile_injective ha h2)

/-- The family of curves is jointly smooth in the time and the parameter of the circle. -/
theorem contDiff_raisedRoundCurve :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => raisedRoundCurve (Real.smoothTransition p.1) p.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos.comp contDiff_snd
  · exact contDiff_const
  · exact (Real.contDiff_sin.comp contDiff_snd).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        (contDiff_raiseProfile.comp (Real.contDiff_sin.comp contDiff_snd)))

/-- The round unknot with its maximum raised: at the time `u` the part of the circle above the
height `1 / 2` is pushed upwards by the amount `Real.smoothTransition u`, which is `0` at the time
`0` and `1` at the time `1`. -/
def raiseMaximum (u : ℝ) : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => raisedRoundCurve (Real.smoothTransition u))
    (fun _ => by
      have h : ContDiff ℝ ∞ fun s : ℝ => (u, s) := contDiff_const.prodMk contDiff_id
      exact contDiff_raisedRoundCurve.comp h)
    (fun _ => periodic_raisedRoundCurve _)
    (fun _ => deriv_raisedRoundCurve_ne_zero (Real.smoothTransition.nonneg u))
    (fun i j _ _ h => ⟨Subsingleton.elim i j,
      raisedRoundCurve_injective (Real.smoothTransition.nonneg u) h⟩)

/-- At the time `u` the knot of the family is the curve `s ↦ (cos s, 0, sin s + τ u * ρ (sin s))`,
where `τ` is the smooth transition function and `ρ` the profile of the push. -/
theorem raiseMaximum_apply (u : ℝ) (i : Fin 1) (s : ℝ) :
    raiseMaximum u i s = !₂[Real.cos s, 0,
      Real.sin s + Real.smoothTransition u * raiseProfile (Real.sin s)] := rfl

/-- At the time `0` the family is the round unknot. -/
theorem raiseMaximum_zero : raiseMaximum 0 = Kontsevich.roundUnknot := by
  refine Link.ext fun i s => ?_
  show raisedRoundCurve (Real.smoothTransition 0) s = Kontsevich.roundCurve s
  rw [Real.smoothTransition.zero, raisedRoundCurve_zero]

/-- The family is a smooth family of knots. -/
theorem isSmoothFamily_raiseMaximum : Link.IsSmoothFamily raiseMaximum := fun _ =>
  Link.contMDiff_prod_iff_contDiff.2 contDiff_raisedRoundCurve

/-- The derivative of the height along the knot of the time `u`. -/
theorem deriv_height_raiseMaximum (u s : ℝ) :
    deriv ((raiseMaximum u).height 0) s =
      Real.cos s * (1 + Real.smoothTransition u * deriv raiseProfile (Real.sin s)) := by
  rw [Link.deriv_height]
  show deriv (raisedRoundCurve (Real.smoothTransition u)) s 2 = _
  rw [(hasDerivAt_raisedRoundCurve _ s).deriv]
  rfl

/-- At every time the critical points of the height on the raised circle are the points where
the cosine of the parameter vanishes: the highest and the lowest point. -/
theorem deriv_height_raiseMaximum_eq_zero_iff (u s : ℝ) :
    deriv ((raiseMaximum u).height 0) s = 0 ↔ Real.cos s = 0 := by
  rw [deriv_height_raiseMaximum]
  have hpos : 0 < 1 + Real.smoothTransition u * deriv raiseProfile (Real.sin s) := by
    have := mul_nonneg (Real.smoothTransition.nonneg u) (deriv_raiseProfile_nonneg (Real.sin s))
    linarith
  constructor
  · intro h
    exact (mul_eq_zero.1 h).resolve_right hpos.ne'
  · intro h
    rw [h, zero_mul]

/-- The squared distance from a point of the round circle to its highest point. -/
theorem dist_roundCurve_top_sq (s : ℝ) :
    dist (Kontsevich.roundCurve s) (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ^ 2 =
      2 - 2 * Real.sin s := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]
  show (Real.cos s - 0) ^ 2 + (0 - 0) ^ 2 + (Real.sin s - 1) ^ 2 = 2 - 2 * Real.sin s
  have h := Real.sin_sq_add_cos_sq s
  nlinarith

/-- A point of the round circle lies in the closed unit ball about the highest point exactly when
its height is at least `1 / 2`. -/
theorem roundCurve_mem_closedBall_top_iff (s : ℝ) :
    Kontsevich.roundCurve s ∈ Metric.closedBall (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) 1 ↔
      1 / 2 ≤ Real.sin s := by
  rw [Metric.mem_closedBall]
  have h := dist_roundCurve_top_sq s
  constructor
  · intro hd
    have h1 : dist (Kontsevich.roundCurve s) (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ^ 2 ≤ 1 := by
      nlinarith [dist_nonneg (x := Kontsevich.roundCurve s)
        (y := (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)))]
    linarith
  · intro hs
    have h1 : dist (Kontsevich.roundCurve s) (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ^ 2 ≤
        1 ^ 2 := by
      rw [h]
      linarith
    exact le_of_sq_le_sq h1 zero_le_one

/-- The highest point of the round unknot. -/
theorem roundUnknot_apply_pi_div_two (i : Fin 1) :
    Kontsevich.roundUnknot i (Real.pi / 2) = (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) := by
  show Kontsevich.roundCurve (Real.pi / 2) = _
  simp [Kontsevich.roundCurve]

/-- The lowest point of the round unknot. -/
theorem roundUnknot_apply_neg_pi_div_two (i : Fin 1) :
    Kontsevich.roundUnknot i (-(Real.pi / 2)) = (!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3)) := by
  show Kontsevich.roundCurve (-(Real.pi / 2)) = _
  simp [Kontsevich.roundCurve]

/-- The point `(1, 0, 0)` of the round unknot. -/
theorem roundUnknot_apply_zero (i : Fin 1) :
    Kontsevich.roundUnknot i 0 = (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) := by
  show Kontsevich.roundCurve 0 = _
  simp [Kontsevich.roundCurve]

/-- Outside the closed unit ball about the highest point of the round unknot, that is below the
height `1 / 2`, the family `raiseMaximum` moves nothing. -/
theorem raiseMaximum_apply_of_notMem (u : ℝ) {s : ℝ}
    (hs : Kontsevich.roundUnknot 0 s ∉
      Metric.closedBall (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) 1) :
    raiseMaximum u 0 s = Kontsevich.roundUnknot 0 s := by
  have hs' : ¬ 1 / 2 ≤ Real.sin s := fun h => hs ((roundCurve_mem_closedBall_top_iff s).2 h)
  show raisedRoundCurve (Real.smoothTransition u) s = Kontsevich.roundCurve s
  rw [raisedRoundCurve, raiseProfile_of_le (not_le.1 hs').le, mul_zero, add_zero]
  rfl

/-- At every time, two critical points of the height on the knot `raiseMaximum u` that started in
the closed unit ball about the highest point of the round unknot are one point: the highest point
of the knot. -/
theorem raiseMaximum_apply_eq_of_deriv_height_eq_zero (u : ℝ) {s s' : ℝ}
    (hs : Kontsevich.roundUnknot 0 s ∈
      Metric.closedBall (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) 1)
    (hs' : Kontsevich.roundUnknot 0 s' ∈
      Metric.closedBall (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) 1)
    (hc : deriv ((raiseMaximum u).height 0) s = 0)
    (hc' : deriv ((raiseMaximum u).height 0) s' = 0) :
    raiseMaximum u 0 s = raiseMaximum u 0 s' := by
  have h1 : 1 / 2 ≤ Real.sin s := (roundCurve_mem_closedBall_top_iff s).1 hs
  have h1' : 1 / 2 ≤ Real.sin s' := (roundCurve_mem_closedBall_top_iff s').1 hs'
  have hcos : Real.cos s = 0 := (deriv_height_raiseMaximum_eq_zero_iff u s).1 hc
  have hcos' : Real.cos s' = 0 := (deriv_height_raiseMaximum_eq_zero_iff u s').1 hc'
  have hsin : Real.sin s = 1 := by
    have := Real.sin_sq_add_cos_sq s
    nlinarith
  have hsin' : Real.sin s' = 1 := by
    have := Real.sin_sq_add_cos_sq s'
    nlinarith
  rw [raiseMaximum_apply, raiseMaximum_apply, hcos, hcos', hsin, hsin']

/-- At the time `1` the maximum has moved from the height `1` to the height `2`. -/
theorem raiseMaximum_one_apply_pi_div_two (i : Fin 1) :
    raiseMaximum 1 i (Real.pi / 2) = (!₂[0, 0, 2] : EuclideanSpace ℝ (Fin 3)) := by
  rw [raiseMaximum_apply, Real.smoothTransition.one, Real.cos_pi_div_two, Real.sin_pi_div_two,
    raiseProfile_one]
  norm_num

/-- The lowest point of the round unknot stays in place at every time. -/
theorem raiseMaximum_apply_neg_pi_div_two (u : ℝ) (i : Fin 1) :
    raiseMaximum u i (-(Real.pi / 2)) = (!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3)) := by
  rw [raiseMaximum_apply, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two,
    raiseProfile_of_le (by norm_num), mul_zero, add_zero]

/-! ### Lifting a whole knot -/

/-- Translating a link by `φ u • v` at the time `u`, for a smooth function `φ`, gives a smooth
family of links. -/
theorem Link.isSmoothFamily_translate_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (L : Link 𝓘(ℝ, E) E n) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (v : E) :
    Link.IsSmoothFamily fun u => L.translate (φ u • v) := fun i =>
  Link.contMDiff_prod_iff_contDiff.2
    (((L.contDiff i).comp contDiff_snd).add ((hφ.comp contDiff_fst).smul contDiff_const))

/-- A translation of a link of `ℝ³` does not change the derivative of the height along it. -/
theorem Link.deriv_height_translate {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (v : EuclideanSpace ℝ (Fin 3)) (i : Fin n) :
    deriv ((L.translate v).height i) = deriv (L.height i) := by
  have h : (L.translate v).height i = fun t => L.height i t + v 2 := rfl
  rw [h]
  ext t
  exact deriv_add_const _

/-- A translate of the round unknot has the critical points of the round unknot: two of them that
lie, before the translation, in the closed unit ball about the highest point are one point. -/
theorem roundUnknot_translate_apply_eq_of_deriv_height_eq_zero (v : EuclideanSpace ℝ (Fin 3))
    {s s' : ℝ}
    (hs : Kontsevich.roundUnknot 0 s ∈
      Metric.closedBall (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) 1)
    (hs' : Kontsevich.roundUnknot 0 s' ∈
      Metric.closedBall (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) 1)
    (hc : deriv ((Kontsevich.roundUnknot.translate v).height 0) s = 0)
    (hc' : deriv ((Kontsevich.roundUnknot.translate v).height 0) s' = 0) :
    Kontsevich.roundUnknot.translate v 0 s = Kontsevich.roundUnknot.translate v 0 s' := by
  rw [Link.deriv_height_translate] at hc hc'
  have h := raiseMaximum_apply_eq_of_deriv_height_eq_zero 0 hs hs'
  rw [raiseMaximum_zero] at h
  rw [Link.translate_apply, Link.translate_apply, h hc hc']

end Knot
