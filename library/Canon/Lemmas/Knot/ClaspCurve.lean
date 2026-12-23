/-
Clasp curves in a solid torus: the closed curves `t ↦ (c sin t, a + r cos t + i ρ sin 2t)`.
-/
import Canon.Lemmas.Knot.TubeCurve
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Knot.TubeFlip
import Canon.Knot.Framing
import Canon.Lemmas.Knot.ClaspCurve.Basic

/-!
# Clasp curves in a solid torus

In the coordinates `ℝ × ℂ` of a solid torus (circle coordinate modulo `2π`, disc coordinate in
`ℂ`), consider the closed curve

`t ↦ (c sin t, a + r cos t + i ρ sin 2t)`.

Its disc coordinate runs through a figure eight with one double point, reached at the parameters
`π/2` and `3π/2`; there the circle coordinates are `c` and `-c`.  So the curve is simple in the
solid torus as soon as `2c` is not a multiple of `2π`.  For `0 < c < π` it stays over an arc of
the circle; for `π < c < 2π` its two turning loops overlap and hook into each other.

## Main results

* `Knot.Clasp.exists_int_of_eq`: the curve is injective modulo the period, for `0 < c < 2π`,
  `c ≠ π`, `r ≠ 0` and `ρ ≠ 0`.
* `Knot.Tube.claspKnot`: the knot carried by a tube from such a curve.
* `Knot.Tube.claspKnot_isotopic`: moving the parameters inside the range where the curve is
  simple does not change the knot up to isotopy.
* `Knot.Tube.isZeroFramed_conj_iff`: the symmetry `(θ, w) ↦ (θ, conj w)` of the solid torus, which
  carries a clasp curve to a clasp curve, turns a zero-framed tube into a zero-framed tube.  For the
  other one, `(θ, w) ↦ (-θ, conj w)`, see `Knot.Tube.isZeroFramed_rev_iff`.
-/

open scoped Manifold ContDiff
open Real

noncomputable section

namespace Knot

namespace Clasp

/-- The clasp curve is injective modulo the period: if two parameters have the same disc
coordinate and circle coordinates that differ by a multiple of `2π`, then the parameters differ by
a multiple of `2π`.  Here `0 < c < 2π` and `c ≠ π`. -/
theorem exists_int_of_eq {c : ℝ} (hc0 : 0 < c) (hc2 : c < 2 * π) (hcπ : c ≠ π) {s t : ℝ}
    (hcos : cos s = cos t) (hsin : sin (2 * s) = sin (2 * t))
    (hθ : ∃ k : ℤ, c * sin s - c * sin t = k * (2 * π)) : ∃ k : ℤ, s - t = k * (2 * π) := by
  rcases eq_or_of_cos_eq_of_sin_two_mul_eq hcos hsin with h | ⟨h0, h1⟩
  · exact h
  · exfalso
    obtain ⟨k, hk⟩ := hθ
    have hpi := pi_pos
    have ht : sin t ^ 2 = 1 := by
      have e := sin_sq_add_cos_sq t
      rw [h0] at e
      linarith
    rw [h1] at hk
    have hk' : -(c * sin t) = k * π := by linarith
    have hsq : c ^ 2 = (k : ℝ) ^ 2 * π ^ 2 := by
      have : (-(c * sin t)) ^ 2 = (k * π) ^ 2 := by rw [hk']
      have e : (-(c * sin t)) ^ 2 = c ^ 2 * sin t ^ 2 := by ring
      rw [e, ht] at this
      linarith
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul] at hsq
      exact hc0.ne' ((pow_eq_zero_iff (two_ne_zero)).1 hsq)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ k ^ 2 := by
        have := Int.one_le_abs hk0
        nlinarith [abs_nonneg k, sq_abs k]
      exact_mod_cast this
    by_cases hk2 : (k : ℝ) ^ 2 = 1
    · rw [hk2, one_mul] at hsq
      have : c = π := by nlinarith [sq_nonneg (c - π)]
      exact hcπ this
    · have hk4 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by
        have h2 : (k : ℤ) ^ 2 ≠ 1 := fun h => hk2 (by exact_mod_cast h)
        have h3 : (2 : ℤ) ≤ |k| := by
          have h4 := Int.one_le_abs hk0
          rcases h4.eq_or_lt with h5 | h5
          · exact absurd (by rw [← sq_abs, ← h5]; norm_num) h2
          · omega
        have : (4 : ℤ) ≤ k ^ 2 := by nlinarith [sq_abs k]
        exact_mod_cast this
      nlinarith [sq_nonneg π]

/-- A map into `ℂ` with smooth real and imaginary parts is smooth. -/
theorem contDiff_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y : E → ℝ}
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ fun p => (⟨x p, y p⟩ : ℂ) := by
  have e : (fun p => (⟨x p, y p⟩ : ℂ)) = fun p => (x p : ℂ) + (y p : ℂ) * Complex.I :=
    funext fun p => Complex.mk_eq_add_mul_I _ _
  rw [e]
  exact (Complex.ofRealCLM.contDiff.comp hx).add
    ((Complex.ofRealCLM.contDiff.comp hy).mul contDiff_const)

/-- The derivative of a curve in `ℂ` given by its real and imaginary parts. -/
theorem hasDerivAt_mk {x y : ℝ → ℝ} {x' y' t : ℝ} (hx : HasDerivAt x x' t)
    (hy : HasDerivAt y y' t) : HasDerivAt (fun s => (⟨x s, y s⟩ : ℂ)) ⟨x', y'⟩ t := by
  have e : (fun s => (⟨x s, y s⟩ : ℂ)) = fun s => (x s : ℂ) + (y s : ℂ) * Complex.I :=
    funext fun s => Complex.mk_eq_add_mul_I _ _
  rw [e, Complex.mk_eq_add_mul_I]
  exact hx.ofReal_comp.add (hy.ofReal_comp.mul_const Complex.I)

/-- The velocity of the disc coordinate of the clasp curve. -/
theorem hasDerivAt_disc (a r ρ t : ℝ) :
    HasDerivAt (fun s : ℝ => (⟨a + r * cos s, ρ * sin (2 * s)⟩ : ℂ))
      ⟨-(r * sin t), ρ * (2 * cos (2 * t))⟩ t := by
  refine hasDerivAt_mk ?_ ?_
  · have h := ((hasDerivAt_cos t).const_mul r).const_add a
    have e : r * -sin t = -(r * sin t) := by ring
    rwa [e] at h
  · exact (hasDerivAt_sin_mul 2 t).const_mul ρ

/-- The velocity of the clasp curve vanishes nowhere, for `c ≠ 0` and `r ≠ 0`. -/
theorem velocity_ne_zero {c r : ℝ} (hc : c ≠ 0) (hr : r ≠ 0) (ρ t : ℝ) :
    c * cos t ≠ 0 ∨ (⟨-(r * sin t), ρ * (2 * cos (2 * t))⟩ : ℂ) ≠ 0 := by
  by_cases h : cos t = 0
  · right
    intro h0
    have h1 : -(r * sin t) = 0 := congrArg Complex.re h0
    have h2 : sin t = 0 := by
      rcases mul_eq_zero.1 (neg_eq_zero.1 h1) with h3 | h3
      · exact absurd h3 hr
      · exact h3
    have e := sin_sq_add_cos_sq t
    rw [h, h2] at e
    norm_num at e
  · exact Or.inl (mul_ne_zero hc h)

end Clasp

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The knot carried by a tube from the clasp curve `t ↦ (c sin t, a + r cos t + i ρ sin 2t)` of
the solid torus, for `0 < c < 2π`, `c ≠ π`, `r ≠ 0` and `ρ ≠ 0`. -/
def claspKnot (T : Tube L) (i : Fin n) (c a r ρ : ℝ) (hc0 : 0 < c) (hc2 : c < 2 * π)
    (hcπ : c ≠ π) (hr : r ≠ 0) (hρ : ρ ≠ 0) : Link (𝓡 3) M 1 :=
  T.curve i (fun t => c * sin t) (fun t => ⟨a + r * cos t, ρ * sin (2 * t)⟩) 0
    (fun t => c * cos t) (fun t => ⟨-(r * sin t), ρ * (2 * cos (2 * t))⟩)
    (contDiff_const.mul contDiff_sin)
    (Clasp.contDiff_mk (contDiff_const.add (contDiff_const.mul contDiff_cos))
      (contDiff_const.mul (contDiff_sin.comp (contDiff_const.mul contDiff_id))))
    (fun t => by simp)
    (fun t => by
      have h2 : 2 * (t + 2 * π) = 2 * t + (2 : ℕ) * (2 * π) := by push_cast; ring
      rw [cos_add_two_pi, h2, sin_add_nat_mul_two_pi])
    (fun t => (hasDerivAt_sin t).const_mul c) (fun t => Clasp.hasDerivAt_disc a r ρ t)
    (fun t => Clasp.velocity_ne_zero hc0.ne' hr ρ t)
    (fun s t h₂ h₁ => by
      have hre : a + r * cos s = a + r * cos t := congrArg Complex.re h₂
      have him : ρ * sin (2 * s) = ρ * sin (2 * t) := congrArg Complex.im h₂
      exact Clasp.exists_int_of_eq hc0 hc2 hcπ (mul_left_cancel₀ hr (add_left_cancel hre))
        (mul_left_cancel₀ hρ him) h₁)

@[simp] theorem claspKnot_apply (T : Tube L) (i : Fin n) (c a r ρ : ℝ) (hc0 : 0 < c)
    (hc2 : c < 2 * π) (hcπ : c ≠ π) (hr : r ≠ 0) (hρ : ρ ≠ 0) (j : Fin 1) (t : ℝ) :
    T.claspKnot i c a r ρ hc0 hc2 hcπ hr hρ j t =
      T i (c * sin t, ⟨a + r * cos t, ρ * sin (2 * t)⟩) := rfl

/-- Two clasp curves in the same tube give isotopic knots when their parameters lie in the same
range: `c` and `c'` on the same side of `π`, `r` and `r'` of the same sign, `ρ` and `ρ'` of the
same sign.  The parameters are moved along a straight line. -/
theorem claspKnot_isotopic (T : Tube L) (i : Fin n) {c a r ρ c' a' r' ρ' : ℝ} (hc0 : 0 < c)
    (hc2 : c < 2 * π) (hcπ : c ≠ π) (hr : r ≠ 0) (hρ : ρ ≠ 0) (hc0' : 0 < c')
    (hc2' : c' < 2 * π) (hcπ' : c' ≠ π) (hr' : r' ≠ 0) (hρ' : ρ' ≠ 0)
    (hcc : 0 < (c - π) * (c' - π)) (hrr : 0 < r * r') (hρρ : 0 < ρ * ρ') :
    (T.claspKnot i c a r ρ hc0 hc2 hcπ hr hρ).IsotopicB
      (T.claspKnot i c' a' r' ρ' hc0' hc2' hcπ' hr' hρ') := by
  set σ : ℝ → ℝ := smoothTransition with hσ
  have hσ0 : ∀ u, 0 ≤ σ u := fun u => smoothTransition.nonneg u
  have hσ1 : ∀ u, σ u ≤ 1 := fun u => smoothTransition.le_one u
  have hσs : ContDiff ℝ ∞ σ := smoothTransition.contDiff
  -- a point of the segment between two numbers of the same sign
  have key : ∀ {x y : ℝ}, 0 < x * y → ∀ u, x + σ u * (y - x) ≠ 0 := by
    intro x y hxy u h0
    have h1 : x + σ u * (y - x) = (1 - σ u) * x + σ u * y := by ring
    rw [h1] at h0
    rcases lt_or_gt_of_ne (show x ≠ 0 from fun h => by simp [h] at hxy) with hx | hx
    · have hy : y < 0 := by nlinarith
      nlinarith [hσ0 u, hσ1 u, mul_nonneg (hσ0 u) (neg_nonneg.2 hy.le),
        mul_nonneg (sub_nonneg.2 (hσ1 u)) (neg_nonneg.2 hx.le)]
    · have hy : 0 < y := by nlinarith
      nlinarith [hσ0 u, hσ1 u, mul_nonneg (hσ0 u) hy.le,
        mul_nonneg (sub_nonneg.2 (hσ1 u)) hx.le]
  have hcu0 : ∀ u, 0 < c + σ u * (c' - c) := fun u => by
    have h1 : c + σ u * (c' - c) = (1 - σ u) * c + σ u * c' := by ring
    rw [h1]
    nlinarith [hσ0 u, hσ1 u, mul_nonneg (hσ0 u) hc0'.le, mul_nonneg (sub_nonneg.2 (hσ1 u)) hc0.le]
  have hcu2 : ∀ u, c + σ u * (c' - c) < 2 * π := fun u => by
    have h1 : c + σ u * (c' - c) = (1 - σ u) * c + σ u * c' := by ring
    rw [h1]
    nlinarith [hσ0 u, hσ1 u, mul_nonneg (hσ0 u) (sub_nonneg.2 hc2'.le),
      mul_nonneg (sub_nonneg.2 (hσ1 u)) (sub_nonneg.2 hc2.le)]
  have hcuπ : ∀ u, c + σ u * (c' - c) ≠ π := fun u h0 => by
    have h1 := key hcc u
    apply h1
    have h2 : c - π + σ u * (c' - π - (c - π)) = c + σ u * (c' - c) - π := by ring
    rw [h2, h0, sub_self]
  refine (Link.IsotopicB.of_eq ?_).trans ((Link.isotopic_of_isSmoothFamily
    (T.isSmoothFamily_of_curves i
      (fun u => T.claspKnot i (c + σ u * (c' - c)) (a + σ u * (a' - a)) (r + σ u * (r' - r))
        (ρ + σ u * (ρ' - ρ)) (hcu0 u) (hcu2 u) (hcuπ u) (key hrr u) (key hρρ u))
      (fun u t => (c + σ u * (c' - c)) * sin t)
      (fun u t => ⟨(a + σ u * (a' - a)) + (r + σ u * (r' - r)) * cos t,
        (ρ + σ u * (ρ' - ρ)) * sin (2 * t)⟩) ?_ ?_ (fun u t => rfl)) 0 1).trans
    (Link.IsotopicB.of_eq ?_))
  · ext j t
    simp [hσ, smoothTransition.zero]
  · have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => σ x.1 := hσs.comp contDiff_fst
    exact (contDiff_const.add (h1.mul contDiff_const)).mul (contDiff_sin.comp contDiff_snd)
  · have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => σ x.1 := hσs.comp contDiff_fst
    exact Clasp.contDiff_mk
      ((contDiff_const.add (h1.mul contDiff_const)).add
        ((contDiff_const.add (h1.mul contDiff_const)).mul (contDiff_cos.comp contDiff_snd)))
      ((contDiff_const.add (h1.mul contDiff_const)).mul
        (contDiff_sin.comp (contDiff_const.mul contDiff_snd)))
  · ext j t
    simp [hσ, smoothTransition.one]

/-! ### A symmetry of the solid torus and the framing -/

/-- The conjugate of a tube, `(t, w) ↦ T (t, conj w)`, has the same parallel, so it is zero-framed
exactly when the tube is. -/
theorem isZeroFramed_conj_iff (T : Tube L) : T.conj.IsZeroFramed ↔ T.IsZeroFramed := by
  refine forall_congr' fun i => ?_
  rw [T.conj.parallelHomology_eq_one_iff i rfl (T.parallelLoop i) fun s => ?_]
  · rfl
  · show T i (2 * π * s, 1) = T i (2 * π * s, (starRingEnd ℂ) 1)
    rw [map_one]

end Tube

end Knot
