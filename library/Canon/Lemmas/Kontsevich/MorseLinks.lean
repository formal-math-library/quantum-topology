/-
Round Morse links: a vertical circle, and a Hopf link made of two vertical circles.
-/
import Canon.Knot.Morse
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Kontsevich.HopfIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Data.Set.Card

/-!
# Round Morse links

The simplest links in Morse position are made of round circles in vertical planes. This file
builds two of them and records the facts about their heights that computations with horizontal
chords need.

* `Kontsevich.roundCurve`: the unit circle `s ↦ (cos s, 0, sin s)` of the vertical plane `y = 0`.
* `Kontsevich.raisedCurve`: the unit circle `s ↦ (0, cos s, 1 + sin s)` of the vertical plane
  `x = 0`, with centre at height one.
* `Kontsevich.roundUnknot`: the knot parametrised by `roundCurve`.
* `Kontsevich.morseHopf`: the link of the two circles; the second one passes once through the
  disc of the first, against the normal that the orientation of the first gives to its disc, so the
  linking number is `-1`.
* `Kontsevich.upFoot`, `Kontsevich.downFoot`: the two parameters in `[0, 2π)` at which the sine
  takes a given value, on the rising and on the falling half of the circle.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Kontsevich

/-! ### The points of the circle at a given height -/

/-- The parameter in `[0, 2π)` of the point of height `t` on the half of the unit circle where
the sine increases. -/
def upFoot (t : ℝ) : ℝ := if 0 ≤ t then Real.arcsin t else 2 * Real.pi + Real.arcsin t

/-- The parameter in `[0, 2π)` of the point of height `t` on the half of the unit circle where
the sine decreases. -/
def downFoot (t : ℝ) : ℝ := Real.pi - Real.arcsin t

theorem sin_upFoot {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 1) : Real.sin (upFoot t) = t := by
  unfold upFoot
  split_ifs
  · exact Real.sin_arcsin h1 h2
  · rw [add_comm, Real.sin_add_two_pi]
    exact Real.sin_arcsin h1 h2

theorem cos_upFoot (t : ℝ) : Real.cos (upFoot t) = halfChord t := by
  unfold upFoot halfChord
  split_ifs
  · exact Real.cos_arcsin t
  · rw [add_comm, Real.cos_add_two_pi]
    exact Real.cos_arcsin t

theorem sin_downFoot {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 1) : Real.sin (downFoot t) = t := by
  unfold downFoot
  rw [Real.sin_pi_sub]
  exact Real.sin_arcsin h1 h2

theorem cos_downFoot (t : ℝ) : Real.cos (downFoot t) = -halfChord t := by
  unfold downFoot halfChord
  rw [Real.cos_pi_sub, Real.cos_arcsin]

theorem upFoot_nonneg {t : ℝ} (h1 : -1 < t) : 0 ≤ upFoot t := by
  unfold upFoot
  split_ifs with h
  · exact Real.arcsin_nonneg.2 h
  · have := Real.neg_pi_div_two_lt_arcsin.2 h1
    linarith [Real.pi_pos]

theorem upFoot_lt_two_pi {t : ℝ} (h2 : t < 1) : upFoot t < 2 * Real.pi := by
  unfold upFoot
  split_ifs with h
  · have := Real.arcsin_lt_pi_div_two.2 h2
    linarith [Real.pi_pos]
  · have := Real.arcsin_lt_zero.2 (not_le.1 h)
    linarith

theorem downFoot_pos {t : ℝ} (h2 : t < 1) : 0 < downFoot t := by
  unfold downFoot
  have := Real.arcsin_lt_pi_div_two.2 h2
  linarith [Real.pi_pos]

theorem downFoot_lt_two_pi {t : ℝ} (h1 : -1 < t) : downFoot t < 2 * Real.pi := by
  unfold downFoot
  have := Real.neg_pi_div_two_lt_arcsin.2 h1
  linarith [Real.pi_pos]

/-- On the upper half of the circle the rising point comes first, on the lower half the falling
one. -/
theorem upFoot_lt_downFoot {t : ℝ} (h0 : 0 ≤ t) (h2 : t < 1) : upFoot t < downFoot t := by
  unfold upFoot downFoot
  rw [if_pos h0]
  have := Real.arcsin_lt_pi_div_two.2 h2
  linarith

theorem downFoot_lt_upFoot {t : ℝ} (h1 : -1 < t) (h0 : t < 0) : downFoot t < upFoot t := by
  unfold upFoot downFoot
  rw [if_neg (not_le.2 h0)]
  have := Real.neg_pi_div_two_lt_arcsin.2 h1
  linarith [Real.pi_pos]

theorem upFoot_ne_downFoot {t : ℝ} (h1 : -1 < t) (h2 : t < 1) : upFoot t ≠ downFoot t := by
  rcases le_or_gt 0 t with h | h
  · exact (upFoot_lt_downFoot h h2).ne
  · exact (downFoot_lt_upFoot h1 h).ne'

/-- A parameter in `[0, 2π)` at which the sine is `t` is one of the two feet of the level `t`. -/
theorem eq_upFoot_or_eq_downFoot {s t : ℝ} (hs0 : 0 ≤ s) (hs : s < 2 * Real.pi)
    (h : Real.sin s = t) : s = upFoot t ∨ s = downFoot t := by
  subst h
  rcases le_or_gt s (Real.pi / 2) with h1 | h1
  · left
    have h0 : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs0 (by linarith [Real.pi_pos])
    unfold upFoot
    rw [if_pos h0, Real.arcsin_sin (by linarith [Real.pi_pos]) h1]
  · rcases le_or_gt s (3 * Real.pi / 2) with h2 | h2
    · right
      unfold downFoot
      have e : Real.sin s = Real.sin (Real.pi - s) := (Real.sin_pi_sub s).symm
      rw [e, Real.arcsin_sin (by linarith) (by linarith)]
      ring
    · left
      have e : Real.sin s = Real.sin (s - 2 * Real.pi) := (Real.sin_sub_two_pi s).symm
      have hneg : Real.sin s < 0 := by
        rw [e]
        exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [Real.pi_pos])
      unfold upFoot
      rw [if_neg (not_le.2 hneg), e, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)]
      ring

/-- The cosine vanishes at exactly two parameters in `[0, 2π)`. -/
theorem critical_cos_Ico :
    {s : ℝ | (0 ≤ s ∧ s < 2 * Real.pi) ∧ Real.cos s = 0} =
      {Real.pi / 2, 3 * Real.pi / 2} := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h0, h1⟩, hc⟩
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hc
    have hpi := Real.pi_pos
    have hk0 : (0 : ℝ) ≤ (2 * k + 1 : ℝ) := by
      rw [hk] at h0
      by_contra hneg
      push Not at hneg
      nlinarith
    have hk1 : (2 * k + 1 : ℝ) < 4 := by
      rw [hk] at h1
      by_contra hge
      push Not at hge
      nlinarith
    have hk0' : (0 : ℤ) ≤ 2 * k + 1 := by exact_mod_cast hk0
    have hk1' : 2 * k + 1 < (4 : ℤ) := by exact_mod_cast hk1
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl
    · left
      rw [hk]
      push_cast
      ring
    · right
      rw [hk]
      push_cast
      ring
  · have hpi := Real.pi_pos
    rintro (rfl | rfl)
    · exact ⟨⟨by positivity, by linarith⟩, Real.cos_pi_div_two⟩
    · refine ⟨⟨by positivity, by linarith⟩, ?_⟩
      have e : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [e, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]

theorem ncard_critical_cos_Ico :
    Set.ncard {s : ℝ | (0 ≤ s ∧ s < 2 * Real.pi) ∧ Real.cos s = 0} = 2 := by
  rw [critical_cos_Ico]
  apply Set.ncard_pair
  have hpi := Real.pi_pos
  intro h
  linarith

/-! ### A complex-valued curve from its real and imaginary parts -/

/-- The derivative of a curve in the complex plane given by its two real coordinates. -/
theorem hasDerivAt_complex_mk {f g : ℝ → ℝ} {f' g' s : ℝ} (hf : HasDerivAt f f' s)
    (hg : HasDerivAt g g' s) :
    HasDerivAt (fun u => (⟨f u, g u⟩ : ℂ)) (⟨f', g'⟩ : ℂ) s := by
  have h := (hf.ofReal_comp).add ((hg.ofReal_comp).mul_const Complex.I)
  have e1 : (fun u => (⟨f u, g u⟩ : ℂ)) =
      fun u => ((f u : ℝ) : ℂ) + ((g u : ℝ) : ℂ) * Complex.I := by
    funext u
    exact Complex.mk_eq_add_mul_I (f u) (g u)
  rw [e1, Complex.mk_eq_add_mul_I]
  exact h

/-! ### The two circles -/

/-- The unit circle of the vertical plane `y = 0`, centred at the origin. -/
def roundCurve (s : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[Real.cos s, 0, Real.sin s]

/-- The unit circle of the vertical plane `x = 0`, centred at the point of height one on the
vertical axis. -/
def raisedCurve (s : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[0, Real.cos s, 1 + Real.sin s]

theorem roundCurve_apply_zero (s : ℝ) : roundCurve s 0 = Real.cos s := rfl

theorem roundCurve_apply_one (s : ℝ) : roundCurve s 1 = 0 := rfl

theorem roundCurve_apply_two (s : ℝ) : roundCurve s 2 = Real.sin s := rfl

theorem contDiff_roundCurve : ContDiff ℝ ∞ roundCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos
  · exact contDiff_const
  · exact Real.contDiff_sin

theorem contDiff_raisedCurve : ContDiff ℝ ∞ raisedCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const
  · exact Real.contDiff_cos
  · exact contDiff_const.add Real.contDiff_sin

theorem periodic_roundCurve : Function.Periodic roundCurve (2 * Real.pi) := by
  intro s
  simp only [roundCurve, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem periodic_raisedCurve : Function.Periodic raisedCurve (2 * Real.pi) := by
  intro s
  simp only [raisedCurve, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem hasDerivAt_roundCurve (s : ℝ) :
    HasDerivAt roundCurve (!₂[-Real.sin s, 0, Real.cos s] : EuclideanSpace ℝ (Fin 3)) s := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact Real.hasDerivAt_cos s
  · exact hasDerivAt_const s (0 : ℝ)
  · exact Real.hasDerivAt_sin s

theorem hasDerivAt_raisedCurve (s : ℝ) :
    HasDerivAt raisedCurve (!₂[0, -Real.sin s, Real.cos s] : EuclideanSpace ℝ (Fin 3)) s := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact hasDerivAt_const s (0 : ℝ)
  · exact Real.hasDerivAt_cos s
  · exact (Real.hasDerivAt_sin s).const_add 1

theorem deriv_roundCurve_ne_zero (s : ℝ) : deriv roundCurve s ≠ 0 := by
  rw [(hasDerivAt_roundCurve s).deriv]
  intro h
  have h0 : -Real.sin s = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h2 : Real.cos s = 0 := congrFun (congrArg WithLp.ofLp h) 2
  have := Real.sin_sq_add_cos_sq s
  nlinarith

theorem deriv_raisedCurve_ne_zero (s : ℝ) : deriv raisedCurve s ≠ 0 := by
  rw [(hasDerivAt_raisedCurve s).deriv]
  intro h
  have h1 : -Real.sin s = 0 := congrFun (congrArg WithLp.ofLp h) 1
  have h2 : Real.cos s = 0 := congrFun (congrArg WithLp.ofLp h) 2
  have := Real.sin_sq_add_cos_sq s
  nlinarith

theorem roundCurve_injective {s t : ℝ} (h : roundCurve s = roundCurve t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : Real.cos s = Real.cos t := congrFun (congrArg WithLp.ofLp h) 0
  have h2 : Real.sin s = Real.sin t := congrFun (congrArg WithLp.ofLp h) 2
  exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h0 h2

theorem raisedCurve_injective {s t : ℝ} (h : raisedCurve s = raisedCurve t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h1 : Real.cos s = Real.cos t := congrFun (congrArg WithLp.ofLp h) 1
  have h2 : 1 + Real.sin s = 1 + Real.sin t := congrFun (congrArg WithLp.ofLp h) 2
  exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h1 (by linarith)

/-- The two circles are disjoint. -/
theorem roundCurve_ne_raisedCurve (s t : ℝ) : roundCurve s ≠ raisedCurve t := by
  intro h
  have h0 : Real.cos s = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : 0 = Real.cos t := congrFun (congrArg WithLp.ofLp h) 1
  have h2 : Real.sin s = 1 + Real.sin t := congrFun (congrArg WithLp.ofLp h) 2
  have hs := Real.sin_sq_add_cos_sq s
  have ht := Real.sin_sq_add_cos_sq t
  rw [h0] at hs
  rw [← h1] at ht
  rw [h2] at hs
  have e : Real.sin t * (2 + Real.sin t) = 0 := by nlinarith
  rcases mul_eq_zero.1 e with e | e
  · rw [e] at ht
    norm_num at ht
  · have : Real.sin t = -2 := by linarith
    rw [this] at ht
    norm_num at ht

/-! ### The round unknot -/

/-- The round unknot in Morse position: the unit circle of a vertical plane, with one maximum
and one minimum of the height. -/
def roundUnknot : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ => roundCurve) (fun _ => contDiff_roundCurve)
    (fun _ => periodic_roundCurve) (fun _ => deriv_roundCurve_ne_zero)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, roundCurve_injective h⟩)

theorem height_roundUnknot (i : Fin 1) : roundUnknot.height i = Real.sin := rfl

theorem deriv_height_roundUnknot (i : Fin 1) : deriv (roundUnknot.height i) = Real.cos := by
  rw [height_roundUnknot, Real.deriv_sin]

theorem isMorse_roundUnknot : roundUnknot.IsMorse := by
  intro i s h
  rw [deriv_height_roundUnknot, Real.deriv_cos]
  rw [deriv_height_roundUnknot] at h
  intro h'
  have := Real.sin_sq_add_cos_sq s
  rw [h] at this
  have h'' : Real.sin s = 0 := by linarith
  rw [h''] at this
  norm_num at this

/-! ### The Hopf link of two vertical circles -/

/-- The two components of the Hopf link in Morse position. -/
def morseHopfCurve (i : Fin 2) : ℝ → EuclideanSpace ℝ (Fin 3) := ![roundCurve, raisedCurve] i

/-- The Hopf link in Morse position: two unit circles in perpendicular vertical planes, the
second one raised by one. Each has one maximum and one minimum of the height. -/
def morseHopf : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Knot.Link.ofContDiff morseHopfCurve
    (fun i => by
      fin_cases i
      · exact contDiff_roundCurve
      · exact contDiff_raisedCurve)
    (fun i => by
      fin_cases i
      · exact periodic_roundCurve
      · exact periodic_raisedCurve)
    (fun i => by
      fin_cases i
      · exact deriv_roundCurve_ne_zero
      · exact deriv_raisedCurve_ne_zero)
    (fun i j s t h => by
      fin_cases i <;> fin_cases j
      · exact ⟨rfl, roundCurve_injective h⟩
      · exact absurd h (roundCurve_ne_raisedCurve s t)
      · exact absurd h.symm (roundCurve_ne_raisedCurve t s)
      · exact ⟨rfl, raisedCurve_injective h⟩)

theorem height_morseHopf_zero : morseHopf.height 0 = Real.sin := rfl

theorem height_morseHopf_one : morseHopf.height 1 = fun s => 1 + Real.sin s := rfl

theorem deriv_height_morseHopf (i : Fin 2) : deriv (morseHopf.height i) = Real.cos := by
  fin_cases i
  · change deriv (morseHopf.height 0) = Real.cos
    rw [height_morseHopf_zero, Real.deriv_sin]
  · change deriv (morseHopf.height 1) = Real.cos
    rw [height_morseHopf_one]
    funext s
    rw [deriv_const_add, Real.deriv_sin]

end Kontsevich

end
