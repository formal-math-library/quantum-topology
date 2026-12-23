/-
Knots over the unit circle with a given height.
-/
import Canon.Knot.BridgeNumber
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Knots over the unit circle

Every smooth function `h` of period `2π` is the height along a knot, the curve
`t ↦ (cos t, sin t, h t)` over the unit circle.

## Main definitions and results

* `Knot.knotOfHeight h`: the knot, with its height `Knot.height_knotOfHeight`.
* `Knot.isLocalMax_iff_of_nondegenerate`, `Knot.isLocalMin_iff_of_nondegenerate`: the second
  derivative test for a function without degenerate critical points.
* `Knot.saddleKnot`, `Knot.threeHumpKnot`, `Knot.flatTopKnot`: the knots with the heights `cos 2t`,
  `5 cos t - 4 cos³ t` and `2 sin t - sin² t`, and the extrema of these.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

variable {h : ℝ → ℝ}

/-- The curve `t ↦ (cos t, sin t, h t)` over the unit circle. -/
def knotOfHeightCurve (h : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos t, Real.sin t, h t]

theorem contDiff_knotOfHeightCurve (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (knotOfHeightCurve h) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin
  · exact hh

theorem periodic_knotOfHeightCurve (hp : Function.Periodic h (2 * Real.pi)) :
    Function.Periodic (knotOfHeightCurve h) (2 * Real.pi) := by
  intro t
  simp only [knotOfHeightCurve, Real.cos_add_two_pi, Real.sin_add_two_pi, hp t]

theorem deriv_knotOfHeightCurve_ne_zero (hh : ContDiff ℝ ∞ h) (t : ℝ) :
    deriv (knotOfHeightCurve h) t ≠ 0 := by
  have hd : HasDerivAt (knotOfHeightCurve h)
      (!₂[-Real.sin t, Real.cos t, deriv h t] : EuclideanSpace ℝ (Fin 3)) t := by
    rw [hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    · exact Real.hasDerivAt_cos t
    · exact Real.hasDerivAt_sin t
    · exact (hh.differentiable (by simp) t).hasDerivAt
  rw [hd.deriv]
  intro h0
  have h1 : -Real.sin t = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h0
  have h2 : Real.cos t = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h0
  nlinarith [Real.sin_sq_add_cos_sq t]

theorem knotOfHeightCurve_injective {s t : ℝ}
    (hst : knotOfHeightCurve h s = knotOfHeightCurve h t) : ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
  exists_int_sub_eq_of_cos_eq_of_sin_eq
    (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hst)
    (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hst)

/-- The knot `t ↦ (cos t, sin t, h t)` over the unit circle, for a smooth function `h` of period
`2π`. -/
def knotOfHeight (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (hp : Function.Periodic h (2 * Real.pi)) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => knotOfHeightCurve h) (fun _ => contDiff_knotOfHeightCurve hh)
    (fun _ => periodic_knotOfHeightCurve hp) (fun _ => deriv_knotOfHeightCurve_ne_zero hh)
    (fun i j _ _ hst => ⟨Subsingleton.elim i j, knotOfHeightCurve_injective hst⟩)

/-- The points of the knot over the unit circle. -/
theorem knotOfHeight_apply (hh : ContDiff ℝ ∞ h) (hp : Function.Periodic h (2 * Real.pi))
    (i : Fin 1) (t : ℝ) : knotOfHeight h hh hp i t = !₂[Real.cos t, Real.sin t, h t] := rfl

/-- The height along the knot over the unit circle is the given function. -/
theorem height_knotOfHeight (hh : ContDiff ℝ ∞ h) (hp : Function.Periodic h (2 * Real.pi))
    (i : Fin 1) : (knotOfHeight h hh hp).height i = h := rfl

/-! ### Functions without degenerate critical points -/

section SecondDerivative

variable {h' h'' : ℝ → ℝ} (h1 : ∀ t, HasDerivAt h (h' t) t) (h2 : ∀ t, HasDerivAt h' (h'' t) t)
  (h0 : ∀ t, h' t = 0 → h'' t ≠ 0)

include h1 h2

theorem deriv_deriv_eq (t : ℝ) : deriv (deriv h) t = h'' t := by
  rw [funext fun s => (h1 s).deriv]
  exact (h2 t).deriv

include h0

/-- The local minima of a function without degenerate critical points are the critical points with
positive second derivative. -/
theorem isLocalMin_iff_of_nondegenerate (t : ℝ) : IsLocalMin h t ↔ h' t = 0 ∧ 0 < h'' t := by
  constructor
  · intro h3
    have h4 : h' t = 0 := (h1 t).deriv ▸ h3.deriv_eq_zero
    refine ⟨h4, lt_of_le_of_ne (not_lt.1 fun h5 => ?_) (h0 t h4).symm⟩
    have h6 : IsLocalMax h t := isLocalMax_of_deriv_deriv_neg
      (by rwa [deriv_deriv_eq h1 h2]) ((h1 t).deriv.trans h4) (h1 t).continuousAt
    have h7 : h =ᶠ[nhds t] fun _ => h t := (h3.and h6).mono fun s hs => le_antisymm hs.2 hs.1
    have h8 := h7.deriv.deriv_eq
    rw [deriv_deriv_eq h1 h2] at h8
    simp only [deriv_const', deriv_const] at h8
    exact h0 t h4 h8
  · rintro ⟨h3, h4⟩
    exact isLocalMin_of_deriv_deriv_pos (by rwa [deriv_deriv_eq h1 h2]) ((h1 t).deriv.trans h3)
      (h1 t).continuousAt

/-- The local maxima of a function without degenerate critical points are the critical points with
negative second derivative. -/
theorem isLocalMax_iff_of_nondegenerate (t : ℝ) : IsLocalMax h t ↔ h' t = 0 ∧ h'' t < 0 := by
  have h3 := isLocalMin_iff_of_nondegenerate (fun s => (h1 s).neg) (fun s => (h2 s).neg)
    (fun s hs => neg_ne_zero.2 (h0 s (neg_eq_zero.1 hs))) t
  have h4 : IsLocalMax h t ↔ IsLocalMin (-h) t := by
    constructor
    · exact fun h5 => h5.neg
    · intro h5
      simpa only [Pi.neg_apply, neg_neg] using h5.neg
  rw [h4, h3, neg_eq_zero, neg_pos]

end SecondDerivative

/-! ### The height `cos 2t` -/

theorem hasDerivAt_cos_two (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.cos (2 * s)) (-(2 * Real.sin (2 * t))) t := by
  have h := (Real.hasDerivAt_cos (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)
  rw [show -(2 * Real.sin (2 * t)) = -Real.sin (2 * t) * (2 * 1) by ring]
  exact h

theorem hasDerivAt_sin_two (t : ℝ) :
    HasDerivAt (fun s : ℝ => -(2 * Real.sin (2 * s))) (-(4 * Real.cos (2 * t))) t := by
  have h := (((Real.hasDerivAt_sin (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).const_mul 2).neg
  rw [show -(4 * Real.cos (2 * t)) = -(2 * (Real.cos (2 * t) * (2 * 1))) by ring]
  exact h

theorem cos_two_nondegenerate (t : ℝ) (h : -(2 * Real.sin (2 * t)) = 0) :
    -(4 * Real.cos (2 * t)) ≠ 0 := by
  intro h1
  nlinarith [Real.sin_sq_add_cos_sq (2 * t)]

/-- The knot `t ↦ (cos t, sin t, cos 2t)`, the boundary of a saddle. -/
def saddleKnot : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  knotOfHeight (fun t => Real.cos (2 * t)) (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    fun t => by
      show Real.cos (2 * (t + 2 * Real.pi)) = Real.cos (2 * t)
      rw [show 2 * (t + 2 * Real.pi) = 2 * t + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_nat_mul_two_pi]

theorem saddleKnot_apply (i : Fin 1) (t : ℝ) :
    saddleKnot i t = !₂[Real.cos t, Real.sin t, Real.cos (2 * t)] := rfl

theorem height_saddleKnot (i : Fin 1) : saddleKnot.height i = fun t => Real.cos (2 * t) := rfl

theorem height_saddleKnot_apply (i : Fin 1) (t : ℝ) :
    saddleKnot.height i t = Real.cos (2 * t) := rfl

theorem isMorse_saddleKnot : saddleKnot.IsMorse := by
  intro i t h
  rw [height_saddleKnot] at h ⊢
  rw [deriv_deriv_eq hasDerivAt_cos_two hasDerivAt_sin_two]
  exact cos_two_nondegenerate t ((hasDerivAt_cos_two t).deriv ▸ h)

/-- The maxima of the height on the boundary of a saddle have the height `1`. -/
theorem isLocalMax_height_saddleKnot_iff (t : ℝ) :
    IsLocalMax (saddleKnot.height 0) t ↔ Real.cos (2 * t) = 1 := by
  rw [height_saddleKnot, isLocalMax_iff_of_nondegenerate hasDerivAt_cos_two hasDerivAt_sin_two
    cos_two_nondegenerate]
  have h1 := Real.sin_sq_add_cos_sq (2 * t)
  constructor
  · rintro ⟨h2, h3⟩
    have h4 : Real.sin (2 * t) = 0 := by linarith
    rw [h4] at h1
    nlinarith
  · intro h2
    rw [h2] at h1 ⊢
    have h3 : Real.sin (2 * t) = 0 := by nlinarith
    rw [h3]
    norm_num

/-- The minima of the height on the boundary of a saddle have the height `-1`. -/
theorem isLocalMin_height_saddleKnot_iff (t : ℝ) :
    IsLocalMin (saddleKnot.height 0) t ↔ Real.cos (2 * t) = -1 := by
  rw [height_saddleKnot, isLocalMin_iff_of_nondegenerate hasDerivAt_cos_two hasDerivAt_sin_two
    cos_two_nondegenerate]
  have h1 := Real.sin_sq_add_cos_sq (2 * t)
  constructor
  · rintro ⟨h2, h3⟩
    have h4 : Real.sin (2 * t) = 0 := by linarith
    rw [h4] at h1
    nlinarith
  · intro h2
    rw [h2] at h1 ⊢
    have h3 : Real.sin (2 * t) = 0 := by nlinarith
    rw [h3]
    norm_num

/-- The boundary of a saddle has two maxima, the points `(1, 0, 1)` and `(-1, 0, 1)`. -/
theorem heightMaxima_saddleKnot : heightMaxima saddleKnot = {!₂[1, 0, 1], !₂[-1, 0, 1]} := by
  have key : ∀ t, Real.cos (2 * t) = 1 ↔ Real.sin t = 0 := by
    intro t
    rw [Real.cos_two_mul]
    have h1 := Real.sin_sq_add_cos_sq t
    constructor
    · intro h
      have h2 : Real.sin t ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff two_ne_zero |>.1 h2
    · intro h
      rw [h] at h1
      linarith
  ext p
  constructor
  · rintro ⟨t, rfl, ht⟩
    have h1 := (isLocalMax_height_saddleKnot_iff t).1 ht
    have h2 := (key t).1 h1
    rw [saddleKnot_apply, h1, h2]
    rcases Real.sin_eq_zero_iff_cos_eq.1 h2 with h3 | h3
    · exact Or.inl (by rw [h3])
    · exact Or.inr (by rw [h3]; rfl)
  · rintro (rfl | rfl)
    · refine ⟨0, ?_, (isLocalMax_height_saddleKnot_iff 0).2 (by simp)⟩
      rw [saddleKnot_apply]
      simp
    · refine ⟨Real.pi, ?_, (isLocalMax_height_saddleKnot_iff Real.pi).2 (by simp)⟩
      rw [saddleKnot_apply]
      simp

theorem encard_heightMaxima_saddleKnot : (heightMaxima saddleKnot).encard = 2 := by
  rw [heightMaxima_saddleKnot, Set.encard_pair]
  intro h
  have h1 : (1 : ℝ) = -1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  norm_num at h1

/-! ### The height `5 cos t - 4 cos³ t` -/

theorem hasDerivAt_threeHump (t : ℝ) :
    HasDerivAt (fun s : ℝ => 5 * Real.cos s - 4 * Real.cos s ^ 3)
      (Real.sin t * (12 * Real.cos t ^ 2 - 5)) t := by
  have h := ((Real.hasDerivAt_cos t).const_mul 5).sub
    (((Real.hasDerivAt_cos t).fun_pow 3).const_mul 4)
  exact h.congr_deriv (by push_cast; ring)

theorem hasDerivAt_deriv_threeHump (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sin s * (12 * Real.cos s ^ 2 - 5))
      (Real.cos t * (36 * Real.cos t ^ 2 - 29)) t := by
  have h := (Real.hasDerivAt_sin t).mul
    ((((Real.hasDerivAt_cos t).fun_pow 2).const_mul 12).sub_const 5)
  exact h.congr_deriv (by
    push_cast
    linear_combination (-24 * Real.cos t) * Real.sin_sq_add_cos_sq t)

theorem threeHump_nondegenerate (t : ℝ) (h : Real.sin t * (12 * Real.cos t ^ 2 - 5) = 0) :
    Real.cos t * (36 * Real.cos t ^ 2 - 29) ≠ 0 := by
  intro h1
  have h2 := Real.sin_sq_add_cos_sq t
  rcases mul_eq_zero.1 h with h3 | h3 <;> rcases mul_eq_zero.1 h1 with h4 | h4
  · rw [h3, h4] at h2
    norm_num at h2
  · rw [h3] at h2
    linarith
  · rw [h4] at h3
    norm_num at h3
  · linarith

/-- The knot `t ↦ (cos t, sin t, 5 cos t - 4 cos³ t)`. -/
def threeHumpKnot : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  knotOfHeight (fun t => 5 * Real.cos t - 4 * Real.cos t ^ 3)
    ((contDiff_const.mul Real.contDiff_cos).sub (contDiff_const.mul (Real.contDiff_cos.pow 3)))
    fun t => by simp only [Real.cos_add_two_pi]

theorem height_threeHumpKnot (i : Fin 1) :
    threeHumpKnot.height i = fun t => 5 * Real.cos t - 4 * Real.cos t ^ 3 := rfl

theorem isMorse_threeHumpKnot : threeHumpKnot.IsMorse := by
  intro i t h
  rw [height_threeHumpKnot] at h ⊢
  rw [deriv_deriv_eq hasDerivAt_threeHump hasDerivAt_deriv_threeHump]
  exact threeHump_nondegenerate t ((hasDerivAt_threeHump t).deriv ▸ h)

/-- The height has a local minimum of height `1` at the parameter `0`. -/
theorem isLocalMin_height_threeHumpKnot :
    IsLocalMin (threeHumpKnot.height 0) 0 ∧ threeHumpKnot.height 0 0 = 1 := by
  rw [height_threeHumpKnot, isLocalMin_iff_of_nondegenerate hasDerivAt_threeHump
    hasDerivAt_deriv_threeHump threeHump_nondegenerate, Real.sin_zero, Real.cos_zero]
  norm_num

/-- The height has a local maximum of height `-1` at the parameter `π`. -/
theorem isLocalMax_height_threeHumpKnot :
    IsLocalMax (threeHumpKnot.height 0) Real.pi ∧ threeHumpKnot.height 0 Real.pi = -1 := by
  rw [height_threeHumpKnot, isLocalMax_iff_of_nondegenerate hasDerivAt_threeHump
    hasDerivAt_deriv_threeHump threeHump_nondegenerate, Real.sin_pi, Real.cos_pi]
  norm_num

/-! ### The height `2 sin t - sin² t` -/

theorem hasDerivAt_flatTop (t : ℝ) : HasDerivAt (fun s : ℝ => 2 * Real.sin s - Real.sin s ^ 2)
    (2 * Real.cos t * (1 - Real.sin t)) t := by
  have h := ((Real.hasDerivAt_sin t).const_mul 2).sub ((Real.hasDerivAt_sin t).fun_pow 2)
  exact h.congr_deriv (by push_cast; ring)

theorem hasDerivAt_deriv_flatTop (t : ℝ) :
    HasDerivAt (fun s : ℝ => 2 * Real.cos s * (1 - Real.sin s))
      (2 * (Real.sin t - 1) * (2 * Real.sin t + 1)) t := by
  have h := ((Real.hasDerivAt_cos t).const_mul 2).mul ((Real.hasDerivAt_sin t).const_sub 1)
  exact h.congr_deriv (by linear_combination -2 * Real.sin_sq_add_cos_sq t)

/-- The knot `t ↦ (cos t, sin t, 2 sin t - sin² t)`. -/
def flatTopKnot : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  knotOfHeight (fun t => 2 * Real.sin t - Real.sin t ^ 2)
    ((contDiff_const.mul Real.contDiff_sin).sub (Real.contDiff_sin.pow 2))
    fun t => by simp only [Real.sin_add_two_pi]

theorem flatTopKnot_apply (i : Fin 1) (t : ℝ) :
    flatTopKnot i t = !₂[Real.cos t, Real.sin t, 2 * Real.sin t - Real.sin t ^ 2] := rfl

theorem height_flatTopKnot (i : Fin 1) :
    flatTopKnot.height i = fun t => 2 * Real.sin t - Real.sin t ^ 2 := rfl

theorem height_flatTopKnot_apply (i : Fin 1) (t : ℝ) :
    flatTopKnot.height i t = 2 * Real.sin t - Real.sin t ^ 2 := rfl

/-- The critical point at the parameter `π / 2` is degenerate. -/
theorem not_isMorse_flatTopKnot : ¬ flatTopKnot.IsMorse := by
  intro h
  have h1 := h 0 (Real.pi / 2)
  rw [height_flatTopKnot, (hasDerivAt_flatTop _).deriv,
    deriv_deriv_eq hasDerivAt_flatTop hasDerivAt_deriv_flatTop, Real.sin_pi_div_two] at h1
  norm_num at h1

/-- A point at which the sine has a local maximum equal to `1` is not one near which it is
constant. -/
theorem not_eventually_sin_eq (t : ℝ) : ¬ ∀ᶠ s in nhds t, Real.sin s = Real.sin t := by
  intro h
  have h1 : (fun s => Real.sin s) =ᶠ[nhds t] fun _ => Real.sin t := h
  have h2 := h1.deriv_eq
  have h3 := h1.deriv.deriv_eq
  simp only [Real.deriv_sin, deriv_const', deriv_const, Real.deriv_cos'] at h2 h3
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- The extrema of the height are the highest point, of height `1`, and the lowest point, of height
`-3`. -/
theorem isLocalMax_height_flatTopKnot_iff (t : ℝ) :
    IsLocalMax (flatTopKnot.height 0) t ↔ Real.sin t = 1 := by
  rw [height_flatTopKnot]
  constructor
  · intro h
    have h1 := h.deriv_eq_zero
    rw [(hasDerivAt_flatTop t).deriv] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · have h3 := Real.sin_sq_add_cos_sq t
      have h4 : Real.cos t = 0 := by linarith
      rw [h4] at h3
      have h5 : (Real.sin t - 1) * (Real.sin t + 1) = 0 := by linarith
      rcases mul_eq_zero.1 h5 with h6 | h6
      · linarith
      · exfalso
        have h7 : Real.sin t = -1 := by linarith
        refine not_eventually_sin_eq t (h.mono fun s hs => ?_)
        have hs' : 2 * Real.sin s - Real.sin s ^ 2 ≤ 2 * Real.sin t - Real.sin t ^ 2 := hs
        rw [h7] at hs' ⊢
        nlinarith [Real.neg_one_le_sin s, Real.sin_le_one s]
    · linarith
  · intro h
    refine Filter.Eventually.of_forall fun s => ?_
    show 2 * Real.sin s - Real.sin s ^ 2 ≤ 2 * Real.sin t - Real.sin t ^ 2
    rw [h]
    nlinarith [sq_nonneg (Real.sin s - 1)]

theorem isLocalMin_height_flatTopKnot_iff (t : ℝ) :
    IsLocalMin (flatTopKnot.height 0) t ↔ Real.sin t = -1 := by
  rw [height_flatTopKnot]
  constructor
  · intro h
    have h1 := h.deriv_eq_zero
    rw [(hasDerivAt_flatTop t).deriv] at h1
    have h8 : Real.sin t ≠ 1 := by
      intro h7
      refine not_eventually_sin_eq t (h.mono fun s hs => ?_)
      have hs' : 2 * Real.sin t - Real.sin t ^ 2 ≤ 2 * Real.sin s - Real.sin s ^ 2 := hs
      rw [h7] at hs' ⊢
      nlinarith [sq_nonneg (Real.sin s - 1)]
    rcases mul_eq_zero.1 h1 with h2 | h2
    · have h3 := Real.sin_sq_add_cos_sq t
      have h4 : Real.cos t = 0 := by linarith
      rw [h4] at h3
      have h5 : (Real.sin t - 1) * (Real.sin t + 1) = 0 := by linarith
      rcases mul_eq_zero.1 h5 with h6 | h6
      · exact absurd (by linarith) h8
      · linarith
    · exact absurd (by linarith) h8
  · intro h
    refine Filter.Eventually.of_forall fun s => ?_
    show 2 * Real.sin t - Real.sin t ^ 2 ≤ 2 * Real.sin s - Real.sin s ^ 2
    rw [h]
    nlinarith [Real.neg_one_le_sin s, Real.sin_le_one s]

/-- The only maximum is the point `(0, 1, 1)`. -/
theorem heightMaxima_flatTopKnot : heightMaxima flatTopKnot = {!₂[0, 1, 1]} := by
  ext p
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, rfl, ht⟩
    have h1 := (isLocalMax_height_flatTopKnot_iff t).1 ht
    have h2 := Real.sin_sq_add_cos_sq t
    have h3 : Real.cos t = 0 := by
      rw [h1] at h2
      nlinarith
    rw [flatTopKnot_apply, h1, h3]
    norm_num
  · rintro rfl
    refine ⟨Real.pi / 2, ?_, (isLocalMax_height_flatTopKnot_iff _).2 Real.sin_pi_div_two⟩
    rw [flatTopKnot_apply, Real.sin_pi_div_two, Real.cos_pi_div_two]
    norm_num

end Knot
