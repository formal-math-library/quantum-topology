/-
A Legendrian right-handed trefoil given by its front.
-/
import Canon.Lemmas.Knot.FlyingSaucer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# A front of the right-handed trefoil

With `c = cos t`, `s = sin t` and `w = c s` the curve
`(c² - s², (c - s) (3 - 240 w - 560 w²) / 4, (c + s) (1 - w + 80 w³))` is tangent to the planes
`dz = y dx`.  Its front has the four cusps `t = k π / 2` and three double points, at each of which
the parameters differ by `π` and the branches move the same way in `x`: two stacked cusps on each
side and three crossings of the middle strands between them.
-/

namespace Knot.Link.TrefoilFront

open scoped Manifold ContDiff
open Real Set Knot.Link.FlyingSaucer

noncomputable section

/-- The product of cosine and sine. -/
abbrev w (t : ℝ) : ℝ := cos t * sin t

/-- The Legendrian curve over the front of the trefoil. -/
def curve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[cos t ^ 2 - sin t ^ 2, (cos t - sin t) * (3 - 240 * w t - 560 * w t ^ 2) / 4,
    (cos t + sin t) * (1 - w t + 80 * w t ^ 3)]

/-- The curve is smooth. -/
theorem contDiff_curve : ContDiff ℝ ∞ curve := by
  rw [contDiff_euclidean]
  intro k
  fin_cases k <;> simp only [curve, w] <;> simp <;> fun_prop

/-- The derivative of the product of cosine and sine. -/
theorem hasDerivAt_w (t : ℝ) : HasDerivAt w (cos t ^ 2 - sin t ^ 2) t :=
  ((hasDerivAt_cos t).mul (hasDerivAt_sin t)).congr_deriv (by ring)

/-- The coordinates of the velocity. -/
theorem deriv_curve (t : ℝ) :
    deriv curve t 0 = -4 * w t ∧
      deriv curve t 1 = ((-sin t - cos t) * (3 - 240 * w t - 560 * w t ^ 2) +
        (cos t - sin t) * ((-240 - 1120 * w t) * (cos t ^ 2 - sin t ^ 2))) / 4 ∧
      deriv curve t 2 = -(w t * ((cos t - sin t) * (3 - 240 * w t - 560 * w t ^ 2))) := by
  have hd : DifferentiableAt ℝ curve t := contDiff_curve.differentiable (by simp) t
  refine ⟨?_, ?_, ?_⟩ <;> rw [deriv_euclidean_apply hd]
  · change deriv (fun u => cos u ^ 2 - sin u ^ 2) t = _
    have h := ((hasDerivAt_cos t).pow 2).sub ((hasDerivAt_sin t).pow 2)
    exact h.deriv.trans (by simp only [w]; push_cast; ring)
  · change deriv (fun u => (cos u - sin u) * (3 - 240 * w u - 560 * w u ^ 2) / 4) t = _
    have h := (((hasDerivAt_cos t).sub (hasDerivAt_sin t)).mul
      ((((hasDerivAt_w t).const_mul 240).const_sub 3).sub
        (((hasDerivAt_w t).pow 2).const_mul 560))).div_const 4
    exact h.deriv.trans (by
      simp only [Pi.sub_apply, Pi.pow_apply, w]; push_cast; ring)
  · change deriv (fun u => (cos u + sin u) * (1 - w u + 80 * w u ^ 3)) t = _
    have h := ((hasDerivAt_cos t).add (hasDerivAt_sin t)).mul
      (((hasDerivAt_w t).const_sub 1).add (((hasDerivAt_w t).pow 3).const_mul 80))
    refine h.deriv.trans ?_
    simp only [Pi.add_apply, Pi.pow_apply, w]
    push_cast
    linear_combination (cos t - sin t) * (-1 + 240 * (cos t * sin t) ^ 2) * sin_sq_add_cos_sq t

/-- Cosine and sine do not vanish together, so the curve is immersed. -/
theorem deriv_curve_ne_zero (t : ℝ) : deriv curve t ≠ 0 := fun h => by
  obtain ⟨h0, h1, -⟩ := deriv_curve t
  rw [h] at h0 h1
  simp only [PiLp.zero_apply] at h0 h1
  have hw : w t = 0 := by linarith
  rw [hw] at h1
  have hsq := sin_sq_add_cos_sq t
  rcases mul_eq_zero.1 (show cos t * sin t = 0 from hw) with hc | hs
  · rw [hc] at h1 hsq
    rcases sq_eq_one_iff.1 (show sin t ^ 2 = 1 by linarith) with e | e <;> rw [e] at h1 <;>
      norm_num at h1
  · rw [hs] at h1 hsq
    rcases sq_eq_one_iff.1 (show cos t ^ 2 = 1 by linarith) with e | e <;> rw [e] at h1 <;>
      norm_num at h1

/-- The height of the curve in the `(x, z)`-plane vanishes only where the branches of the front
cross: there `w = -1/2` or `w = -1/4`. -/
theorem w_of_apply_two_eq_zero {t : ℝ} (h : curve t 2 = 0) : w t = -(1 / 2) ∨ w t = -(1 / 4) := by
  have h' : (cos t + sin t) * (1 - w t + 80 * w t ^ 3) = 0 := by simpa [curve] using h
  rcases mul_eq_zero.1 h' with h | h
  · left
    have : sin t = -cos t := by linarith
    have hsq := sin_sq_add_cos_sq t
    simp only [w]
    rw [this] at hsq ⊢
    linarith [show (-cos t) ^ 2 = cos t * cos t by ring, sq (cos t)]
  · right
    have e : (4 * w t + 1) * (20 * w t ^ 2 - 5 * w t + 1) = 0 := by linear_combination h
    have : 20 * w t ^ 2 - 5 * w t + 1 ≠ 0 := by nlinarith [sq_nonneg (w t - 1 / 8)]
    linarith [(mul_eq_zero.1 e).resolve_right this]

/-- Two parameters with the same point of the front are equal, or differ by half a turn and have
height `0`. -/
theorem front_eq {s t : ℝ} (h0 : curve s 0 = curve t 0) (h2 : curve s 2 = curve t 2) :
    (∃ k : ℤ, s - t = k * (2 * π)) ∨
      (cos s = -cos t ∧ sin s = -sin t ∧ curve t 2 = 0) := by
  have h0' : cos s ^ 2 - sin s ^ 2 = cos t ^ 2 - sin t ^ 2 := by simpa [curve] using h0
  have h2' : (cos s + sin s) * (1 - w s + 80 * w s ^ 3) =
      (cos t + sin t) * (1 - w t + 80 * w t ^ 3) := by simpa [curve] using h2
  have hs := sin_sq_add_cos_sq s
  have ht := sin_sq_add_cos_sq t
  have ec : cos s ^ 2 = cos t ^ 2 := by linarith
  have es : sin s ^ 2 = sin t ^ 2 := by linarith
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ ec with c | c <;>
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ es with d | d
  · exact Or.inl (angle_eq c d)
  · simp only [w, c, d] at h2'
    have e : sin t * (1 - cos t ^ 2 + 80 * cos t ^ 4 * sin t ^ 2) = 0 := by
      linear_combination (-1 / 2 : ℝ) * h2'
    have hp : sin t = 0 := by
      by_contra hne
      have hz := (mul_eq_zero.1 e).resolve_left hne
      nlinarith [sq_nonneg (cos t ^ 2 * sin t), pow_two_pos_of_ne_zero hne]
    exact Or.inl (angle_eq c (by rw [d, hp, neg_zero]))
  · simp only [w, c, d] at h2'
    have e : cos t * (1 - sin t ^ 2 + 80 * sin t ^ 4 * cos t ^ 2) = 0 := by
      linear_combination (-1 / 2 : ℝ) * h2'
    have hp : cos t = 0 := by
      by_contra hne
      have hz := (mul_eq_zero.1 e).resolve_left hne
      nlinarith [sq_nonneg (sin t ^ 2 * cos t), pow_two_pos_of_ne_zero hne]
    exact Or.inl (angle_eq (by rw [c, hp, neg_zero]) d)
  · refine Or.inr ⟨c, d, ?_⟩
    simp only [w, c, d] at h2'
    have : (cos t + sin t) * (1 - w t + 80 * w t ^ 3) = 0 := by
      simp only [w]; linear_combination (-1 / 2 : ℝ) * h2'
    simpa [curve] using this

/-- At a double point of the front the branches differ in the coordinate `y`. -/
theorem apply_one_ne_zero {t : ℝ} (h : curve t 2 = 0) : curve t 1 ≠ 0 := by
  have e : curve t 1 = (cos t - sin t) * (3 - 240 * w t - 560 * w t ^ 2) / 4 := by simp [curve]
  rw [e]
  have hsq := sin_sq_add_cos_sq t
  rcases w_of_apply_two_eq_zero h with hw | hw <;> rw [hw] <;>
    refine div_ne_zero (mul_ne_zero (fun h' => ?_) (by norm_num)) (by norm_num) <;>
    simp only [w] at hw <;> nlinarith

/-- The trefoil as a link of one component. -/
def trefoil : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => curve) (fun _ => contDiff_curve)
    (fun _ t => by simp [curve, w, sin_add_two_pi, cos_add_two_pi])
    (fun _ t => deriv_curve_ne_zero t)
    fun i j s t h => ⟨Subsingleton.elim i j, by
      rcases front_eq (congrArg (· 0) h) (congrArg (· 2) h) with hk | ⟨hc, hs, hz⟩
      · exact hk
      · have h1 := congrArg (· 1) h
        have : curve s 1 = -curve t 1 := by simp [curve, w, hc, hs]; ring
        exact absurd (by simp only at h1; linarith) (apply_one_ne_zero hz)⟩

/-- A parameter of one period at which `sin 2t` has a given value `sin a`. -/
theorem eq_of_sin_two_mul {t a : ℝ} (ht : t ∈ Ico 0 (2 * π)) (ha : -π ≤ a) (ha' : a ≤ 0)
    (h : sin (2 * t) = sin a) :
    t = a / 2 ∨ t = π / 2 - a / 2 ∨ t = π + a / 2 ∨ t = 3 * π / 2 - a / 2 ∨
      t = 2 * π + a / 2 ∨ t = 5 * π / 2 - a / 2 ∨ t = -π / 2 - a / 2 := by
  have hpi := pi_pos
  obtain ⟨k, hk | hk⟩ := Real.sin_eq_sin_iff.1 h
  · have h1 : (-3 : ℝ) < k := by nlinarith [ht.1, ht.2]
    have h2 : (k : ℝ) < 1 := by nlinarith [ht.1, ht.2]
    have h1' : -3 < k := by exact_mod_cast h1
    have h2' : k < 1 := by exact_mod_cast h2
    interval_cases k <;> push_cast at hk
    · right; right; right; right; left; linarith
    · right; right; left; linarith
    · left; linarith
  · have h1 : (-2 : ℝ) < k := by nlinarith [ht.1, ht.2]
    have h2 : (k : ℝ) < 2 := by nlinarith [ht.1, ht.2]
    have h1' : -2 < k := by exact_mod_cast h1
    have h2' : k < 2 := by exact_mod_cast h2
    interval_cases k <;> push_cast at hk
    · right; right; right; right; right; right; linarith
    · right; left; linarith
    · right; right; right; left; linarith

end

end Knot.Link.TrefoilFront
