/-
Oriented planes of hyperbolic 3-space, their sides and isometries.
-/
import Canon.Lemmas.Hyperbolic.Reflection.WallTransport
import Canon.Published3.Hyperbolic.OrientedPlane

/-!
# Oriented planes as bisectors and as images of one plane

* `ComparisonTheorems.GeodesicBoundary.exists_side_apply_eq`: an isometry of hyperbolic 3-space carries
  the vertical half-plane over the imaginary axis to an oriented plane.
* `ComparisonTheorems.GeodesicBoundary.exists_dist_iff_side`: the sides of an oriented plane are given by
  the distances from two points.
-/

open Hyperbolic
open Published3.Hyperbolic (OrientedPlane)

namespace ComparisonTheorems.GeodesicBoundary

/-- The side function is half the linear function of the coefficients. -/
theorem orientedPlane_side_eq (u : OrientedPlane) (p : UpperHalfSpace) :
    u.side p = Wall.value ⟨u.a, u.b, u.d, u.normSq_sub_mul⟩ p / 2 := by
  have hp := p.t_pos.ne'
  simp only [OrientedPlane.side, Wall.value, Wall.coordN, Wall.coordW, Wall.coordD, Complex.mul_re,
    Complex.div_ofReal_re, Complex.div_ofReal_im]
  field_simp

/-- Every isometry carries the vertical half-plane over the imaginary axis, with the side
`0 ≤ Re z`, to an oriented plane. -/
theorem exists_side_apply_eq (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    ∃ u : OrientedPlane, ∀ p, u.side (g p) = p.z.re / p.t := by
  obtain ⟨v, hv⟩ := Wall.exists_value_apply_eq g ⟨0, 1, 0, by simp⟩
  refine ⟨⟨v.a, v.b, v.d, v.normal⟩, fun p => ?_⟩
  rw [orientedPlane_side_eq]
  exact (congrArg (· / 2) (hv p)).trans (by simp [Wall.value, Wall.coordW])

/-- For an oriented plane there are two different points whose distances from a point tell on which
side of the plane it lies. -/
theorem exists_dist_iff_side (u : OrientedPlane) : ∃ a b : UpperHalfSpace, a ≠ b ∧ ∀ p,
    (0 ≤ u.side p ↔ dist p a ≤ dist p b) ∧ (u.side p = 0 ↔ dist p a = dist p b) := by
  set w : Wall := ⟨u.a, u.b, u.d, u.normSq_sub_mul⟩
  have hw : ∀ p, u.side p = w.value p / 2 := orientedPlane_side_eq u
  -- a point on the positive side
  obtain ⟨a, ha⟩ : ∃ a, 0 < w.value a := by
    by_contra! h
    have h0 : ∀ (z : ℂ) (t : ℝ) (ht : 0 < t),
        u.a * (Complex.normSq z + t ^ 2) + 2 * (u.b.re * z.re + u.b.im * z.im) + u.d = 0 := by
      intro z t ht
      have h1 := h (w.refl (.mk z t ht))
      rw [w.value_refl_self, neg_nonpos] at h1
      have h2 := hw (.mk z t ht)
      rw [le_antisymm (h _) h1, zero_div] at h2
      simpa [OrientedPlane.side, UpperHalfSpace.mk, UpperHalfSpace.z, UpperHalfSpace.t, ht.ne']
        using h2
    have h1 := h0 0 1 one_pos
    have h2 := h0 0 2 two_pos
    have h3 := h0 1 1 one_pos
    have h4 := h0 Complex.I 1 one_pos
    have hn := u.normSq_sub_mul
    simp only [Complex.normSq_apply, Complex.zero_re, Complex.zero_im, Complex.one_re,
      Complex.one_im, Complex.I_re, Complex.I_im] at h1 h2 h3 h4 hn
    have ha : u.a = 0 := by linarith
    have hr : u.b.re = 0 := by linarith
    have hi : u.b.im = 0 := by linarith
    simp [ha, hr, hi] at hn
  have h (p : UpperHalfSpace) : Real.cosh (dist p (w.refl a)) - Real.cosh (dist p a) =
      w.value a * w.value p / 2 := by
    rw [dist_comm, Wall.cosh_dist_refl, dist_comm]
    ring
  refine ⟨a, w.refl a, fun e => ?_, fun p => ⟨?_, ?_⟩⟩
  · have := w.value_refl_self a
    rw [← e] at this
    linarith
  · rw [hw, ← Real.cosh_strictMonoOn.le_iff_le dist_nonneg dist_nonneg,
      ← sub_nonneg (b := Real.cosh _), h, mul_div_assoc, mul_nonneg_iff_of_pos_left ha]
  · rw [hw, ← Real.cosh_strictMonoOn.injOn.eq_iff (x := dist p _) (y := dist p _) dist_nonneg
      dist_nonneg, eq_comm (a := Real.cosh _), ← sub_eq_zero (b := Real.cosh _), h, mul_div_assoc,
      mul_eq_zero, or_iff_right ha.ne']

end ComparisonTheorems.GeodesicBoundary
