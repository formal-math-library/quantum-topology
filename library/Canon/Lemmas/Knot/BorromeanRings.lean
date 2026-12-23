/-
The Borromean rings as a link in the 3-sphere.
-/
import Canon.Lemmas.Knot.BorromeanCurve
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.TorusPoint

/-!
# The Borromean rings in the 3-sphere

The three curves `Knot.borromeanCurve` on the unit sphere of `ℝ⁴` are smooth, closed, regular
and injective modulo their period, and they are pairwise disjoint: two of them could only meet
on a coordinate axis, which one crosses at the height `1 / 3` and the other at the height
`-1 / 3`.  So they are the components of a link, `Knot.borromeanRings`.  The link is invariant
under the changes of sign of the first three coordinates.

## Main definitions and results

* `Knot.borromeanRings`: the link with the three components `Knot.borromeanCurve`.
* `Knot.mem_carrier_borromeanRings_iff`: the points of the link.
* `Knot.exists_signFlipVec_borromeanCurve`: each component is invariant under the changes of
  sign of the first three coordinates.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Knot

/-! ### Height and radius -/

/-- The square of the height is at most `1 / 9`. -/
theorem borromeanHeight_sq_le (θ : ℝ) : borromeanHeight θ ^ 2 ≤ 1 / 9 := by
  have h1 := Real.cos_sq_le_one (2 * θ)
  rw [borromeanHeight, div_pow, neg_sq]
  linarith

/-- The radius is positive. -/
theorem borromeanRadius_pos (θ : ℝ) : 0 < borromeanRadius θ := by
  have h1 := borromeanHeight_sq_le θ
  exact Real.sqrt_pos.2 (by linarith)

/-- The squares of the radius and of the height add up to `1`. -/
theorem borromeanRadius_sq_add (θ : ℝ) : borromeanRadius θ ^ 2 + borromeanHeight θ ^ 2 = 1 := by
  have h1 := borromeanHeight_sq_le θ
  rw [borromeanRadius, Real.sq_sqrt (by linarith)]
  ring

/-- Two parameters with the same height have the same radius. -/
theorem borromeanRadius_eq_of_height_eq {s t : ℝ} (h : borromeanHeight s = borromeanHeight t) :
    borromeanRadius s = borromeanRadius t := by
  rw [borromeanRadius, borromeanRadius, h]

/-- Where the cosine of the parameter vanishes the height is `1 / 3`. -/
theorem borromeanHeight_of_cos_eq_zero {θ : ℝ} (h : Real.cos θ = 0) :
    borromeanHeight θ = 1 / 3 := by
  rw [borromeanHeight, Real.cos_two_mul, h]
  norm_num

/-- Where the sine of the parameter vanishes the height is `-1 / 3`. -/
theorem borromeanHeight_of_sin_eq_zero {θ : ℝ} (h : Real.sin θ = 0) :
    borromeanHeight θ = -1 / 3 := by
  have h1 := Real.sin_sq_add_cos_sq θ
  rw [h] at h1
  rw [borromeanHeight, Real.cos_two_mul]
  have h2 : Real.cos θ ^ 2 = 1 := by linarith
  rw [h2]
  norm_num

/-- The height is a smooth function of the parameter. -/
theorem contDiff_borromeanHeight : ContDiff ℝ ∞ borromeanHeight :=
  ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).neg).div_const 3

/-- The radius is a smooth function of the parameter. -/
theorem contDiff_borromeanRadius : ContDiff ℝ ∞ borromeanRadius := by
  refine ContDiff.sqrt (contDiff_const.sub (contDiff_borromeanHeight.pow 2)) fun θ => ?_
  have h1 := borromeanHeight_sq_le θ
  have h2 : (0 : ℝ) < 1 - borromeanHeight θ ^ 2 := by linarith
  exact h2.ne'

/-- The height has period `2π`. -/
theorem borromeanHeight_add_two_pi (θ : ℝ) :
    borromeanHeight (θ + 2 * Real.pi) = borromeanHeight θ := by
  have h1 : 2 * (θ + 2 * Real.pi) = 2 * θ + 2 * Real.pi + 2 * Real.pi := by ring
  rw [borromeanHeight, borromeanHeight, h1, Real.cos_add_two_pi, Real.cos_add_two_pi]

/-! ### The three curves -/

/-- The coordinates of the points of the first curve. -/
theorem borromeanCurve_zero_apply (θ : ℝ) :
    borromeanCurve 0 θ 0 = 0 ∧ borromeanCurve 0 θ 1 = borromeanRadius θ * Real.cos θ ∧
      borromeanCurve 0 θ 2 = borromeanRadius θ * Real.sin θ ∧
      borromeanCurve 0 θ 3 = borromeanHeight θ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The coordinates of the points of the second curve. -/
theorem borromeanCurve_one_apply (θ : ℝ) :
    borromeanCurve 1 θ 0 = borromeanRadius θ * Real.sin θ ∧ borromeanCurve 1 θ 1 = 0 ∧
      borromeanCurve 1 θ 2 = borromeanRadius θ * Real.cos θ ∧
      borromeanCurve 1 θ 3 = borromeanHeight θ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The coordinates of the points of the third curve. -/
theorem borromeanCurve_two_apply (θ : ℝ) :
    borromeanCurve 2 θ 0 = borromeanRadius θ * Real.cos θ ∧
      borromeanCurve 2 θ 1 = borromeanRadius θ * Real.sin θ ∧ borromeanCurve 2 θ 2 = 0 ∧
      borromeanCurve 2 θ 3 = borromeanHeight θ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The three curves are smooth. -/
theorem contDiff_borromeanCurve (i : Fin 3) : ContDiff ℝ ∞ (borromeanCurve i) := by
  have hc : ContDiff ℝ ∞ fun θ : ℝ => borromeanRadius θ * Real.cos θ :=
    contDiff_borromeanRadius.mul Real.contDiff_cos
  have hs : ContDiff ℝ ∞ fun θ : ℝ => borromeanRadius θ * Real.sin θ :=
    contDiff_borromeanRadius.mul Real.contDiff_sin
  have h0 : ContDiff ℝ ∞ fun _ : ℝ => (0 : ℝ) := contDiff_const
  rw [contDiff_euclidean]
  intro j
  fin_cases i <;> fin_cases j
  · exact h0
  · exact hc
  · exact hs
  · exact contDiff_borromeanHeight
  · exact hs
  · exact h0
  · exact hc
  · exact contDiff_borromeanHeight
  · exact hc
  · exact hs
  · exact h0
  · exact contDiff_borromeanHeight

/-- The three curves lie on the unit sphere. -/
theorem borromeanCurve_mem_sphere (i : Fin 3) (θ : ℝ) :
    borromeanCurve i θ ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  have h1 := borromeanRadius_sq_add θ
  have h2 := Real.sin_sq_add_cos_sq θ
  have h3 : ‖borromeanCurve i θ‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum_four]
    fin_cases i
    · obtain ⟨e0, e1, e2, e3⟩ := borromeanCurve_zero_apply θ
      show borromeanCurve 0 θ 0 ^ 2 + borromeanCurve 0 θ 1 ^ 2 + borromeanCurve 0 θ 2 ^ 2 +
        borromeanCurve 0 θ 3 ^ 2 = 1
      rw [e0, e1, e2, e3]
      nlinarith
    · obtain ⟨e0, e1, e2, e3⟩ := borromeanCurve_one_apply θ
      show borromeanCurve 1 θ 0 ^ 2 + borromeanCurve 1 θ 1 ^ 2 + borromeanCurve 1 θ 2 ^ 2 +
        borromeanCurve 1 θ 3 ^ 2 = 1
      rw [e0, e1, e2, e3]
      nlinarith
    · obtain ⟨e0, e1, e2, e3⟩ := borromeanCurve_two_apply θ
      show borromeanCurve 2 θ 0 ^ 2 + borromeanCurve 2 θ 1 ^ 2 + borromeanCurve 2 θ 2 ^ 2 +
        borromeanCurve 2 θ 3 ^ 2 = 1
      rw [e0, e1, e2, e3]
      nlinarith
  rw [mem_sphere_zero_iff_norm]
  nlinarith [norm_nonneg (borromeanCurve i θ)]

/-- The three curves have period `2π`. -/
theorem periodic_borromeanCurve (i : Fin 3) :
    Function.Periodic (borromeanCurve i) (2 * Real.pi) := by
  intro θ
  have hh := borromeanHeight_add_two_pi θ
  have hr := borromeanRadius_eq_of_height_eq hh
  have hc := Real.cos_add_two_pi θ
  have hs := Real.sin_add_two_pi θ
  rw [euclidean_four_ext_iff]
  fin_cases i
  · obtain ⟨a0, a1, a2, a3⟩ := borromeanCurve_zero_apply (θ + 2 * Real.pi)
    obtain ⟨e0, e1, e2, e3⟩ := borromeanCurve_zero_apply θ
    show borromeanCurve 0 (θ + 2 * Real.pi) 0 = borromeanCurve 0 θ 0 ∧
      borromeanCurve 0 (θ + 2 * Real.pi) 1 = borromeanCurve 0 θ 1 ∧
      borromeanCurve 0 (θ + 2 * Real.pi) 2 = borromeanCurve 0 θ 2 ∧
      borromeanCurve 0 (θ + 2 * Real.pi) 3 = borromeanCurve 0 θ 3
    rw [a0, a1, a2, a3, e0, e1, e2, e3, hh, hr, hc, hs]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨a0, a1, a2, a3⟩ := borromeanCurve_one_apply (θ + 2 * Real.pi)
    obtain ⟨e0, e1, e2, e3⟩ := borromeanCurve_one_apply θ
    show borromeanCurve 1 (θ + 2 * Real.pi) 0 = borromeanCurve 1 θ 0 ∧
      borromeanCurve 1 (θ + 2 * Real.pi) 1 = borromeanCurve 1 θ 1 ∧
      borromeanCurve 1 (θ + 2 * Real.pi) 2 = borromeanCurve 1 θ 2 ∧
      borromeanCurve 1 (θ + 2 * Real.pi) 3 = borromeanCurve 1 θ 3
    rw [a0, a1, a2, a3, e0, e1, e2, e3, hh, hr, hc, hs]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨a0, a1, a2, a3⟩ := borromeanCurve_two_apply (θ + 2 * Real.pi)
    obtain ⟨e0, e1, e2, e3⟩ := borromeanCurve_two_apply θ
    show borromeanCurve 2 (θ + 2 * Real.pi) 0 = borromeanCurve 2 θ 0 ∧
      borromeanCurve 2 (θ + 2 * Real.pi) 1 = borromeanCurve 2 θ 1 ∧
      borromeanCurve 2 (θ + 2 * Real.pi) 2 = borromeanCurve 2 θ 2 ∧
      borromeanCurve 2 (θ + 2 * Real.pi) 3 = borromeanCurve 2 θ 3
    rw [a0, a1, a2, a3, e0, e1, e2, e3, hh, hr, hc, hs]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- The velocity of the three curves vanishes nowhere: the two coordinates `r cos θ`, `r sin θ`
cannot both be stationary, as `r` is positive. -/
theorem deriv_borromeanCurve_ne_zero (i : Fin 3) (θ : ℝ) : deriv (borromeanCurve i) θ ≠ 0 := by
  intro h0
  have hd : HasDerivAt (borromeanCurve i) 0 θ := by
    have h1 := ((contDiff_borromeanCurve i).differentiable (by simp)).differentiableAt.hasDerivAt
      (x := θ)
    rwa [h0] at h1
  rw [hasDerivAt_euclidean_iff] at hd
  have hr : HasDerivAt borromeanRadius (deriv borromeanRadius θ) θ :=
    (contDiff_borromeanRadius.differentiable (by simp)).differentiableAt.hasDerivAt
  have hc : HasDerivAt (fun s => borromeanRadius s * Real.cos s)
      (deriv borromeanRadius θ * Real.cos θ + borromeanRadius θ * -Real.sin θ) θ :=
    hr.mul (Real.hasDerivAt_cos θ)
  have hs : HasDerivAt (fun s => borromeanRadius s * Real.sin s)
      (deriv borromeanRadius θ * Real.sin θ + borromeanRadius θ * Real.cos θ) θ :=
    hr.mul (Real.hasDerivAt_sin θ)
  have key : deriv borromeanRadius θ * Real.cos θ + borromeanRadius θ * -Real.sin θ = 0 ∧
      deriv borromeanRadius θ * Real.sin θ + borromeanRadius θ * Real.cos θ = 0 := by
    fin_cases i
    · exact ⟨hc.unique (hd 1), hs.unique (hd 2)⟩
    · exact ⟨hc.unique (hd 2), hs.unique (hd 0)⟩
    · exact ⟨hc.unique (hd 0), hs.unique (hd 1)⟩
  obtain ⟨e1, e2⟩ := key
  have h2 : borromeanRadius θ = 0 := by
    linear_combination Real.cos θ * e2 - Real.sin θ * e1 -
      borromeanRadius θ * Real.sin_sq_add_cos_sq θ
  exact (borromeanRadius_pos θ).ne' h2

/-- The three curves are pairwise disjoint and each is injective modulo its period: two different
curves could only meet on a coordinate axis, where one has the height `1 / 3` and the other the
height `-1 / 3`. -/
theorem borromeanCurve_injective (i j : Fin 3) (s t : ℝ)
    (h : borromeanCurve i s = borromeanCurve j t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have same : ∀ {a b : ℝ}, borromeanHeight a = borromeanHeight b →
      borromeanRadius a * Real.cos a = borromeanRadius b * Real.cos b →
      borromeanRadius a * Real.sin a = borromeanRadius b * Real.sin b →
      ∃ k : ℤ, a - b = k * (2 * Real.pi) := by
    intro a b hh hc hs
    rw [borromeanRadius_eq_of_height_eq hh] at hc hs
    exact exists_int_sub_eq_of_cos_eq_of_sin_eq
      (mul_left_cancel₀ (borromeanRadius_pos b).ne' hc)
      (mul_left_cancel₀ (borromeanRadius_pos b).ne' hs)
  have diff : ∀ {a b : ℝ}, borromeanHeight a = borromeanHeight b →
      borromeanRadius a * Real.cos a = 0 → borromeanRadius b * Real.sin b = 0 → False := by
    intro a b hh hc hs
    have hc' : Real.cos a = 0 := (mul_eq_zero.1 hc).resolve_left (borromeanRadius_pos a).ne'
    have hs' : Real.sin b = 0 := (mul_eq_zero.1 hs).resolve_left (borromeanRadius_pos b).ne'
    rw [borromeanHeight_of_cos_eq_zero hc', borromeanHeight_of_sin_eq_zero hs'] at hh
    norm_num at hh
  obtain ⟨e0, e1, e2, e3⟩ := euclidean_four_ext_iff.1 h
  fin_cases i <;> fin_cases j
  · exact ⟨rfl, same (a := s) (b := t) e3 e1 e2⟩
  · exact (diff (a := s) (b := t) e3 e1 e0.symm).elim
  · exact (diff (a := t) (b := s) e3.symm e0.symm e2).elim
  · exact (diff (a := t) (b := s) e3.symm e1.symm e0).elim
  · exact ⟨rfl, same (a := s) (b := t) e3 e2 e0⟩
  · exact (diff (a := s) (b := t) e3 e2 e1.symm).elim
  · exact (diff (a := s) (b := t) e3 e0 e2.symm).elim
  · exact (diff (a := t) (b := s) e3.symm e2.symm e1).elim
  · exact ⟨rfl, same (a := s) (b := t) e3 e0 e1⟩

/-! ### The link -/

/-- The Borromean rings in the 3-sphere: the link with the three components `borromeanCurve`. -/
def borromeanRings : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 :=
  Link.ofSphereCurve borromeanCurve contDiff_borromeanCurve borromeanCurve_mem_sphere
    periodic_borromeanCurve deriv_borromeanCurve_ne_zero borromeanCurve_injective

/-- A point of the 3-sphere lies on the Borromean rings exactly when it is a point of one of the
three curves. -/
theorem mem_carrier_borromeanRings_iff (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    y ∈ borromeanRings.carrier ↔ ∃ i θ, (y : EuclideanSpace ℝ (Fin 4)) = borromeanCurve i θ := by
  rw [Link.mem_carrier]
  constructor
  · rintro ⟨i, θ, rfl⟩
    exact ⟨i, θ, rfl⟩
  · rintro ⟨i, θ, h⟩
    exact ⟨i, θ, Subtype.ext h.symm⟩

/-! ### The changes of sign -/

/-- A change of the signs of the first three coordinates keeps the norm. -/
theorem norm_signFlipVec (ε : Fin 3 → ℤˣ) (y : EuclideanSpace ℝ (Fin 4)) :
    ‖signFlipVec ε y‖ = ‖y‖ := by
  have hsq : ∀ u : ℤˣ, ((u : ℤ) : ℝ) ^ 2 = 1 := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
  have h : ‖signFlipVec ε y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [norm_sq_eq_sum_four, norm_sq_eq_sum_four]
    show (((ε 0 : ℤ) : ℝ) * y 0) ^ 2 + (((ε 1 : ℤ) : ℝ) * y 1) ^ 2 +
      (((ε 2 : ℤ) : ℝ) * y 2) ^ 2 + y 3 ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2
    rw [mul_pow, mul_pow, mul_pow, hsq, hsq, hsq]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- For two signs there is a parameter with the same height whose cosine and sine are those of
`θ` multiplied by the signs: `θ`, `-θ`, `π - θ` or `θ + π`. -/
theorem exists_angle_of_signs (a b : ℤˣ) (θ : ℝ) :
    ∃ θ' : ℝ, borromeanHeight θ' = borromeanHeight θ ∧
      Real.cos θ' = ((a : ℤ) : ℝ) * Real.cos θ ∧ Real.sin θ' = ((b : ℤ) : ℝ) * Real.sin θ := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl
  · exact ⟨θ, rfl, by simp, by simp⟩
  · refine ⟨-θ, ?_, by simp, by simp⟩
    rw [borromeanHeight, borromeanHeight, mul_neg, Real.cos_neg]
  · refine ⟨Real.pi - θ, ?_, by simp, by simp⟩
    have h1 : 2 * (Real.pi - θ) = 2 * Real.pi - 2 * θ := by ring
    rw [borromeanHeight, borromeanHeight, h1, Real.cos_two_pi_sub]
  · refine ⟨θ + Real.pi, ?_, by simp, by simp⟩
    have h1 : 2 * (θ + Real.pi) = 2 * θ + 2 * Real.pi := by ring
    rw [borromeanHeight, borromeanHeight, h1, Real.cos_add_two_pi]

/-- Each of the three curves is invariant under the changes of sign of the first three
coordinates: the image of a point of the curve is a point of the same curve. -/
theorem exists_signFlipVec_borromeanCurve (ε : Fin 3 → ℤˣ) (i : Fin 3) (θ : ℝ) :
    ∃ θ', signFlipVec ε (borromeanCurve i θ) = borromeanCurve i θ' := by
  fin_cases i
  · obtain ⟨θ', hh, hc, hs⟩ := exists_angle_of_signs (ε 1) (ε 2) θ
    have hr := borromeanRadius_eq_of_height_eq hh
    refine ⟨θ', euclidean_four_ext_iff.2 ⟨?_, ?_, ?_, hh.symm⟩⟩
    · show ((ε 0 : ℤ) : ℝ) * 0 = 0
      rw [mul_zero]
    · show ((ε 1 : ℤ) : ℝ) * (borromeanRadius θ * Real.cos θ) = borromeanRadius θ' * Real.cos θ'
      rw [hr, hc]
      ring
    · show ((ε 2 : ℤ) : ℝ) * (borromeanRadius θ * Real.sin θ) = borromeanRadius θ' * Real.sin θ'
      rw [hr, hs]
      ring
  · obtain ⟨θ', hh, hc, hs⟩ := exists_angle_of_signs (ε 2) (ε 0) θ
    have hr := borromeanRadius_eq_of_height_eq hh
    refine ⟨θ', euclidean_four_ext_iff.2 ⟨?_, ?_, ?_, hh.symm⟩⟩
    · show ((ε 0 : ℤ) : ℝ) * (borromeanRadius θ * Real.sin θ) = borromeanRadius θ' * Real.sin θ'
      rw [hr, hs]
      ring
    · show ((ε 1 : ℤ) : ℝ) * 0 = 0
      rw [mul_zero]
    · show ((ε 2 : ℤ) : ℝ) * (borromeanRadius θ * Real.cos θ) = borromeanRadius θ' * Real.cos θ'
      rw [hr, hc]
      ring
  · obtain ⟨θ', hh, hc, hs⟩ := exists_angle_of_signs (ε 0) (ε 1) θ
    have hr := borromeanRadius_eq_of_height_eq hh
    refine ⟨θ', euclidean_four_ext_iff.2 ⟨?_, ?_, ?_, hh.symm⟩⟩
    · show ((ε 0 : ℤ) : ℝ) * (borromeanRadius θ * Real.cos θ) = borromeanRadius θ' * Real.cos θ'
      rw [hr, hc]
      ring
    · show ((ε 1 : ℤ) : ℝ) * (borromeanRadius θ * Real.sin θ) = borromeanRadius θ' * Real.sin θ'
      rw [hr, hs]
      ring
    · show ((ε 2 : ℤ) : ℝ) * 0 = 0
      rw [mul_zero]

end Knot
