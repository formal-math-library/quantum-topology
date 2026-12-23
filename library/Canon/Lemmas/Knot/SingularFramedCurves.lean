/-
Closed curves in three-space with vertical fields along them: the curves and fields used as
examples of singular framed knots.
-/
import Canon.Lemmas.Knot.SingularKnotExamples
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Plane curves with vertical fields

A plane curve in `ℝ³` carries the vertical fields `t ↦ f t • (0, 0, 1)`, which are perpendicular
to it.  This file collects what is needed to decide whether such a pair is a singular framed
knot: the zeros of the fields for `f = sin`, `cos`, `sin ^ 2`, their derivatives, and the
coincidences of the curves.

## Main statements

* `Knot.inner_vertical_deriv`: a vertical vector is perpendicular to the velocity of a plane
  curve.
* `Knot.transversal_lemniscateCurve`: the coincidences of the plane figure-eight.
* `Knot.kissCurve`: the curve `t ↦ (sin t, sin² t cos t, 0)`, which touches itself at the origin.
-/

open scoped ContDiff InnerProductSpace

noncomputable section

namespace Knot

/-! ### Vertical fields -/

/-- The vertical field `t ↦ f t • (0, 0, 1)` along a curve, for a function `f`. -/
def verticalField (f : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  f t • EuclideanSpace.single 2 1

/-- The vertical unit vector is not zero. -/
theorem single_two_ne_zero : (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
  intro h
  have h2 : (1 : ℝ) = 0 := by
    simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) h
  exact one_ne_zero h2

/-- A vertical field vanishes exactly where its coefficient does. -/
theorem verticalField_eq_zero_iff (f : ℝ → ℝ) (t : ℝ) : verticalField f t = 0 ↔ f t = 0 := by
  unfold verticalField
  rw [smul_eq_zero]
  exact or_iff_left single_two_ne_zero

/-- A vertical field with a smooth coefficient is smooth. -/
theorem contDiff_verticalField {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (verticalField f) :=
  hf.smul contDiff_const

/-- A vertical field with a periodic coefficient is periodic. -/
theorem periodic_verticalField {f : ℝ → ℝ} {T : ℝ} (hf : Function.Periodic f T) :
    Function.Periodic (verticalField f) T := fun t => by
  unfold verticalField
  rw [hf t]

/-- The derivative of a vertical field is the vertical field of the derivative. -/
theorem deriv_verticalField {f : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    deriv (verticalField f) t = deriv f t • EuclideanSpace.single 2 1 :=
  (hf.hasDerivAt.smul_const _).deriv

/-- The third coordinate of the velocity of a plane curve vanishes. -/
theorem deriv_apply_two_of_planar {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : Differentiable ℝ γ)
    (h : ∀ t, γ t 2 = 0) (t : ℝ) : deriv γ t 2 = 0 := by
  have h1 : HasDerivAt (fun s => γ s 2) (deriv γ t 2) t :=
    (hasDerivAt_euclidean_iff.1 (hγ t).hasDerivAt) 2
  have h2 : HasDerivAt (fun s => γ s 2) 0 t := by
    have : (fun s => γ s 2) = fun _ => (0 : ℝ) := funext h
    rw [this]
    exact hasDerivAt_const t 0
  exact h1.unique h2

/-- A vertical vector is perpendicular to the velocity of a plane curve. -/
theorem inner_vertical_deriv {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : Differentiable ℝ γ)
    (h : ∀ t, γ t 2 = 0) (f : ℝ → ℝ) (t : ℝ) : ⟪verticalField f t, deriv γ t⟫_ℝ = 0 := by
  unfold verticalField
  rw [inner_smul_left, EuclideanSpace.inner_single_left, deriv_apply_two_of_planar hγ h t]
  simp

/-! ### The coefficients `sin`, `cos` and `sin ^ 2` -/

/-- The zeros of the sine in the period `[0, 2π)` are `0` and `π`. -/
theorem sin_eq_zero_Ico_iff (t : ℝ) :
    t ∈ Set.Ico 0 (2 * Real.pi) ∧ Real.sin t = 0 ↔ t = 0 ∨ t = Real.pi := by
  have hpi := Real.pi_pos
  constructor
  · rintro ⟨⟨h0, h1⟩, hs⟩
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hs
    have hn0 : (0 : ℝ) ≤ n := by
      by_contra hneg
      have : (n : ℝ) * Real.pi < 0 := mul_neg_of_neg_of_pos (not_le.1 hneg) hpi
      linarith
    have hn2 : (n : ℝ) < 2 := by
      by_contra hge
      have : 2 * Real.pi ≤ (n : ℝ) * Real.pi :=
        mul_le_mul_of_nonneg_right (not_lt.1 hge) hpi.le
      linarith
    have hn0' : (0 : ℤ) ≤ n := by exact_mod_cast hn0
    have hn2' : n < 2 := by exact_mod_cast hn2
    have hcases : n = 0 ∨ n = 1 := by omega
    rcases hcases with rfl | rfl
    · left
      rw [← hn]
      simp
    · right
      rw [← hn]
      simp
  · rintro (rfl | rfl)
    · exact ⟨⟨le_rfl, by positivity⟩, Real.sin_zero⟩
    · exact ⟨⟨hpi.le, by linarith⟩, Real.sin_pi⟩

/-- The zeros of the cosine in the period `[0, 2π)` are `π / 2` and `3π / 2`. -/
theorem cos_eq_zero_Ico_iff (t : ℝ) :
    t ∈ Set.Ico 0 (2 * Real.pi) ∧ Real.cos t = 0 ↔ t = Real.pi / 2 ∨ t = 3 * Real.pi / 2 := by
  have hpi := Real.pi_pos
  constructor
  · rintro ⟨⟨h0, h1⟩, hc⟩
    obtain ⟨n, hn⟩ := Real.cos_eq_zero_iff.1 hc
    have hn0 : (-1 : ℝ) < n := by
      by_contra hneg
      have : (2 * (n : ℝ) + 1) * Real.pi ≤ (-1) * Real.pi :=
        mul_le_mul_of_nonneg_right (by linarith [not_lt.1 hneg]) hpi.le
      linarith
    have hn2 : (n : ℝ) < 2 := by
      by_contra hge
      have : 5 * Real.pi ≤ (2 * (n : ℝ) + 1) * Real.pi :=
        mul_le_mul_of_nonneg_right (by linarith [not_lt.1 hge]) hpi.le
      linarith
    have hn0' : (-1 : ℤ) < n := by exact_mod_cast hn0
    have hn2' : n < 2 := by exact_mod_cast hn2
    have hcases : n = 0 ∨ n = 1 := by omega
    rcases hcases with rfl | rfl
    · left
      rw [hn]
      push_cast
      ring
    · right
      rw [hn]
      push_cast
      ring
  · rintro (rfl | rfl)
    · exact ⟨⟨by positivity, by linarith⟩, Real.cos_pi_div_two⟩
    · refine ⟨⟨by positivity, by linarith⟩, ?_⟩
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero]

/-- Where the sine vanishes the cosine does not. -/
theorem cos_ne_zero_of_sin_eq_zero {t : ℝ} (h : Real.sin t = 0) : Real.cos t ≠ 0 := by
  intro hc
  have := Real.sin_sq_add_cos_sq t
  rw [h, hc] at this
  norm_num at this

/-- Where the cosine vanishes the sine does not. -/
theorem sin_ne_zero_of_cos_eq_zero {t : ℝ} (h : Real.cos t = 0) : Real.sin t ≠ 0 := by
  intro hs
  have := Real.sin_sq_add_cos_sq t
  rw [h, hs] at this
  norm_num at this

/-- The square of the sine is smooth. -/
theorem contDiff_sin_sq : ContDiff ℝ ∞ fun t : ℝ => Real.sin t ^ 2 :=
  Real.contDiff_sin.pow 2

/-- The square of the sine has period `2π`. -/
theorem periodic_sin_sq : Function.Periodic (fun t : ℝ => Real.sin t ^ 2) (2 * Real.pi) :=
  fun t => by simp only [Real.sin_add_two_pi]

/-- The derivative of the square of the sine vanishes at `0`. -/
theorem deriv_sin_sq_zero : deriv (fun t : ℝ => Real.sin t ^ 2) 0 = 0 := by
  have h : HasDerivAt (fun t : ℝ => Real.sin t ^ 2) (2 * Real.sin 0 ^ (2 - 1) * Real.cos 0) 0 :=
    (Real.hasDerivAt_sin 0).pow 2
  rw [h.deriv, Real.sin_zero]
  simp

/-! ### The plane circle and the figure-eight -/

/-- The plane circle lies in the plane `z = 0`. -/
theorem unknotCurve_apply_two (t : ℝ) : unknotCurve t 2 = 0 := by
  simp [unknotCurve]

/-- The plane figure-eight lies in the plane `z = 0`. -/
theorem lemniscateCurve_apply_two (t : ℝ) : lemniscateCurve t 2 = 0 := by
  simp [lemniscateCurve]

/-- The coincidences of the plane figure-eight: two parameters, different modulo `2π`, with the
same image have linearly independent velocities, and no third parameter, modulo `2π`, has this
image. -/
theorem transversal_lemniscateCurve (s t : ℝ) (h : lemniscateCurve s = lemniscateCurve t)
    (hst : ¬ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    LinearIndependent ℝ ![deriv lemniscateCurve s, deriv lemniscateCurve t] ∧
      ∀ r, lemniscateCurve r = lemniscateCurve s →
        (∃ k : ℤ, r - s = k * (2 * Real.pi)) ∨ ∃ k : ℤ, r - t = k * (2 * Real.pi) :=
  ((MarkedSingularLink.exists_iff_forall_doublePoint_knot lemniscateCurve).1
    ⟨1, lemniscateKnot, fun _ => rfl⟩).2.2.2 s t h hst

/-- Two parameters of the plane figure-eight, different modulo `2π`, with the same image are
multiples of `π`: the image is the origin. -/
theorem sin_eq_zero_of_lemniscateCurve_eq {s t : ℝ} (h : lemniscateCurve s = lemniscateCurve t)
    (hst : ¬ ∃ k : ℤ, s - t = k * (2 * Real.pi)) : Real.sin s = 0 := by
  have h0 : Real.sin s = Real.sin t := by
    simpa [lemniscateCurve] using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
  have h1 : Real.sin s * Real.cos s = Real.sin t * Real.cos t := by
    simpa [lemniscateCurve] using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h
  by_contra hs
  have hc : Real.cos s = Real.cos t := by
    rw [← h0] at h1
    exact mul_left_cancel₀ hs h1
  have hang : (s : Real.Angle) = t := Real.Angle.cos_sin_inj (by simpa using hc) (by simpa using h0)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  exact hst ⟨k, by linarith⟩

/-- The plane figure-eight is at the origin exactly at the multiples of `π`. -/
theorem lemniscateCurve_eq_zero_iff (t : ℝ) : lemniscateCurve t = 0 ↔ Real.sin t = 0 := by
  constructor
  · intro h
    simpa [lemniscateCurve] using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
  · intro h
    ext i
    fin_cases i <;> simp [lemniscateCurve, h]

/-- The only point that the plane figure-eight reaches at two parameters different modulo `2π`
is the origin. -/
theorem doublePoints_lemniscateCurve :
    {p | ∃ s t, lemniscateCurve s = p ∧ lemniscateCurve t = p ∧
      ¬ ∃ k : ℤ, s - t = k * (2 * Real.pi)} = {0} := by
  ext p
  constructor
  · rintro ⟨s, t, hs, ht, hst⟩
    rw [← hs]
    exact (lemniscateCurve_eq_zero_iff s).2
      (sin_eq_zero_of_lemniscateCurve_eq (hs.trans ht.symm) hst)
  · intro hp
    rw [Set.mem_singleton_iff] at hp
    subst hp
    refine ⟨0, Real.pi, (lemniscateCurve_eq_zero_iff 0).2 Real.sin_zero,
      (lemniscateCurve_eq_zero_iff Real.pi).2 Real.sin_pi, not_exists_zero_sub_pi⟩

/-! ### A curve that touches itself -/

/-- The plane curve `t ↦ (sin t, sin² t cos t, 0)`: a smooth closed curve with nowhere vanishing
velocity that passes through the origin at the parameters `0` and `π`, with opposite velocities:
it touches itself there and has no other coincidence. -/
def kissCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.sin t, Real.sin t ^ 2 * Real.cos t, 0]

/-- The curve `kissCurve` is smooth. -/
theorem contDiff_kissCurve : ContDiff ℝ ∞ kissCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_sin
  · exact (Real.contDiff_sin.pow 2).mul Real.contDiff_cos
  · exact contDiff_const

/-- The curve `kissCurve` has period `2π`. -/
theorem periodic_kissCurve : Function.Periodic kissCurve (2 * Real.pi) := by
  intro t
  simp only [kissCurve, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The curve `kissCurve` lies in the plane `z = 0`. -/
theorem kissCurve_apply_two (t : ℝ) : kissCurve t 2 = 0 := by
  simp [kissCurve]

/-- The velocity of the curve `kissCurve`. -/
theorem hasDerivAt_kissCurve (t : ℝ) : HasDerivAt kissCurve
    (!₂[Real.cos t, 2 * Real.sin t ^ (2 - 1) * Real.cos t * Real.cos t +
      Real.sin t ^ 2 * (-Real.sin t), 0] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact Real.hasDerivAt_sin t
  · exact ((Real.hasDerivAt_sin t).pow 2).mul (Real.hasDerivAt_cos t)
  · exact hasDerivAt_const t (0 : ℝ)

/-- The velocity of the curve `kissCurve` vanishes nowhere. -/
theorem deriv_kissCurve_ne_zero (t : ℝ) : deriv kissCurve t ≠ 0 := by
  rw [(hasDerivAt_kissCurve t).deriv]
  intro h0
  have h1 : Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h0) 0
  have h2 : 2 * Real.sin t ^ (2 - 1) * Real.cos t * Real.cos t +
      Real.sin t ^ 2 * (-Real.sin t) = 0 := congrFun (congrArg WithLp.ofLp h0) 1
  have h3 := Real.sin_sq_add_cos_sq t
  rw [h1] at h2 h3
  have h4 : Real.sin t ^ 3 = 0 := by nlinarith
  have h5 : Real.sin t = 0 := pow_eq_zero_iff (three_ne_zero) |>.1 h4
  rw [h5] at h3
  norm_num at h3

/-- The curve `kissCurve` is at the origin exactly at the multiples of `π`. -/
theorem kissCurve_eq_zero_iff (t : ℝ) : kissCurve t = 0 ↔ Real.sin t = 0 := by
  constructor
  · intro h
    simpa [kissCurve] using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
  · intro h
    ext i
    fin_cases i <;> simp [kissCurve, h]

/-- Two parameters of the curve `kissCurve`, different modulo `2π`, with the same image are
multiples of `π`: the image is the origin. -/
theorem sin_eq_zero_of_kissCurve_eq {s t : ℝ} (h : kissCurve s = kissCurve t)
    (hst : ¬ ∃ k : ℤ, s - t = k * (2 * Real.pi)) : Real.sin s = 0 := by
  have h0 : Real.sin s = Real.sin t := by
    simpa [kissCurve] using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
  have h1 : Real.sin s ^ 2 * Real.cos s = Real.sin t ^ 2 * Real.cos t := by
    simpa [kissCurve] using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h
  by_contra hs
  have hc : Real.cos s = Real.cos t := by
    rw [← h0] at h1
    exact mul_left_cancel₀ (pow_ne_zero 2 hs) h1
  have hang : (s : Real.Angle) = t := Real.Angle.cos_sin_inj (by simpa using hc) (by simpa using h0)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  exact hst ⟨k, by linarith⟩

/-- The coincidences of the curve `kissCurve`: when two parameters, different modulo `2π`, have
the same image, no third parameter, modulo `2π`, has this image. -/
theorem kissCurve_eq_imp (s t : ℝ) (h : kissCurve s = kissCurve t)
    (hst : ¬ ∃ k : ℤ, s - t = k * (2 * Real.pi)) (r : ℝ) (hr : kissCurve r = kissCurve s) :
    (∃ k : ℤ, r - s = k * (2 * Real.pi)) ∨ ∃ k : ℤ, r - t = k * (2 * Real.pi) := by
  have hs : Real.sin s = 0 := sin_eq_zero_of_kissCurve_eq h hst
  have ht : Real.sin t = 0 := by
    refine sin_eq_zero_of_kissCurve_eq h.symm fun ⟨k, hk⟩ => hst ⟨-k, ?_⟩
    push_cast
    linarith
  have hr' : Real.sin r = 0 := by
    rw [← kissCurve_eq_zero_iff, hr, kissCurve_eq_zero_iff]
    exact hs
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 hs
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 ht
  obtain ⟨l, hl⟩ := Real.sin_eq_zero_iff.1 hr'
  have hodd : Odd (m - n) := by
    rw [← Int.not_even_iff_odd]
    rintro ⟨k, hk⟩
    refine hst ⟨k, ?_⟩
    have : ((m - n : ℤ) : ℝ) = ((k + k : ℤ) : ℝ) := by rw [hk]
    push_cast at this
    rw [← hm, ← hn]
    linear_combination Real.pi * this
  rcases Int.even_or_odd (l - m) with ⟨k, hk⟩ | hlm
  · left
    refine ⟨k, ?_⟩
    have : ((l - m : ℤ) : ℝ) = ((k + k : ℤ) : ℝ) := by rw [hk]
    push_cast at this
    rw [← hl, ← hm]
    linear_combination Real.pi * this
  · right
    obtain ⟨k, hk⟩ : Even (l - n) := by
      have : l - n = (l - m) + (m - n) := by ring
      rw [this]
      exact hlm.add_odd hodd
    refine ⟨k, ?_⟩
    have : ((l - n : ℤ) : ℝ) = ((k + k : ℤ) : ℝ) := by rw [hk]
    push_cast at this
    rw [← hl, ← hn]
    linear_combination Real.pi * this

/-- The only point that the curve `kissCurve` reaches at two parameters different modulo `2π` is
the origin. -/
theorem doublePoints_kissCurve :
    {p | ∃ s t, kissCurve s = p ∧ kissCurve t = p ∧
      ¬ ∃ k : ℤ, s - t = k * (2 * Real.pi)} = {0} := by
  ext p
  constructor
  · rintro ⟨s, t, hs, ht, hst⟩
    rw [← hs]
    exact (kissCurve_eq_zero_iff s).2 (sin_eq_zero_of_kissCurve_eq (hs.trans ht.symm) hst)
  · intro hp
    rw [Set.mem_singleton_iff] at hp
    subst hp
    refine ⟨0, Real.pi, (kissCurve_eq_zero_iff 0).2 Real.sin_zero,
      (kissCurve_eq_zero_iff Real.pi).2 Real.sin_pi, not_exists_zero_sub_pi⟩

/-- At the parameters `0` and `π`, where the curve `kissCurve` passes through the origin, its
velocities are opposite: they are not linearly independent. -/
theorem not_linearIndependent_deriv_kissCurve :
    ¬ LinearIndependent ℝ ![deriv kissCurve 0, deriv kissCurve Real.pi] := by
  intro h
  have hd : deriv kissCurve 0 + deriv kissCurve Real.pi = 0 := by
    rw [(hasDerivAt_kissCurve 0).deriv, (hasDerivAt_kissCurve Real.pi).deriv]
    ext i
    fin_cases i <;> simp
  have h1 := (LinearIndependent.pair_iff.1 h) 1 1 (by simpa using hd)
  exact one_ne_zero h1.1

/-! ### Double points -/

/-- A curve that is injective modulo `2π` has no two parameters, different modulo `2π`, with the
same image. -/
theorem doublePoints_eq_empty_of_injective {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    {p | ∃ s t, γ s = p ∧ γ t = p ∧ ¬ ∃ k : ℤ, s - t = k * (2 * Real.pi)} = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro p ⟨s, t, hs, ht, hst⟩
  exact hst (hinj s t (hs.trans ht.symm))

/-- **Finiteness of the double points of a closed curve.**  A smooth curve of period `2π` in a
real normed space whose derivative vanishes nowhere, and whose derivatives at two parameters
with the same image, different modulo `2π`, are linearly independent, reaches only finitely many
points at two such parameters. -/
theorem finite_doublePoints_of_transversal {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ ∞ γ) (hper : Function.Periodic γ (2 * Real.pi)) (hd : ∀ t, deriv γ t ≠ 0)
    (htr : ∀ s t, γ s = γ t → (¬ ∃ k : ℤ, s - t = k * (2 * Real.pi)) →
      LinearIndependent ℝ ![deriv γ s, deriv γ t]) :
    {p | ∃ s t, γ s = p ∧ γ t = p ∧ ¬ ∃ k : ℤ, s - t = k * (2 * Real.pi)}.Finite := by
  have hfin := Diagram.finite_doublePoints (ι := Fin 1) (f := fun _ => γ)
    Real.two_pi_pos (fun _ => hγ.of_le (by simp)) (fun _ => hper) (fun _ => hd)
    (fun _ _ s t hst hne => htr s t hst fun hm => hne ⟨Subsingleton.elim _ _, hm⟩)
  refine hfin.subset ?_
  rintro p ⟨s, t, hs, ht, hst⟩
  exact ⟨0, 0, s, t, hs, ht, fun hm => hst hm.2⟩

end Knot

end
