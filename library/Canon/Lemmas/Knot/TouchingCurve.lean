/-
A closed plane curve with one self-contact.
-/
import Canon.Lemmas.Knot.SingularCurves
import Canon.Lemmas.Manifold.DoublePointCurve

/-!
# A closed plane curve with one self-contact

The immersed curve `t ↦ (sin t, sin² t cos t, 0)` returns to the origin at the parameters `0` and
`π` with the same tangent line, and has no other coincidence.

## Main results

* `Knot.touchingCurve_eq_iff`: its coincidences.
-/

open scoped Manifold ContDiff

namespace Knot

/-! ### A closed curve that touches itself -/

/-- The plane closed curve `t ↦ (sin t, sin² t cos t, 0)`, which touches itself at the origin. -/
noncomputable def touchingCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.sin t, Real.sin t ^ 2 * Real.cos t, 0]

theorem contDiff_touchingCurve : ContDiff ℝ ∞ touchingCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_sin
  · exact (Real.contDiff_sin.pow 2).mul Real.contDiff_cos
  · exact contDiff_const

theorem periodic_touchingCurve : Function.Periodic touchingCurve (2 * Real.pi) := by
  intro t
  simp only [touchingCurve, Real.sin_add_two_pi, Real.cos_add_two_pi]

theorem hasDerivAt_touchingCurve (t : ℝ) : HasDerivAt touchingCurve
    (!₂[Real.cos t, 2 * Real.sin t * Real.cos t * Real.cos t - Real.sin t ^ 3, 0] :
      EuclideanSpace ℝ (Fin 3)) t := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact Real.hasDerivAt_sin t
  · exact (((Real.hasDerivAt_sin t).pow 2).mul (Real.hasDerivAt_cos t)).congr_deriv
      (by simp; ring)
  · exact hasDerivAt_const t (0 : ℝ)

theorem deriv_touchingCurve_ne_zero (t : ℝ) : deriv touchingCurve t ≠ 0 := by
  rw [(hasDerivAt_touchingCurve t).deriv]
  intro h
  have h0 : Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : 2 * Real.sin t * Real.cos t * Real.cos t - Real.sin t ^ 3 = 0 :=
    congrFun (congrArg WithLp.ofLp h) 1
  rw [h0] at h1
  have h2 : Real.sin t = 0 := by simpa using h1
  have := Real.sin_sq_add_cos_sq t
  rw [h0, h2] at this
  norm_num at this

theorem touchingCurve_zero_eq_pi : touchingCurve 0 = touchingCurve Real.pi := by
  simp [touchingCurve]

/-- The only coincidence of `Knot.touchingCurve` is between the parameters `0` and `π`. -/
theorem touchingCurve_eq_iff (s t : ℝ) : touchingCurve s = touchingCurve t ↔
    Circle.exp s = Circle.exp t ∨
      s(Circle.exp s, Circle.exp t) = s(Circle.exp 0, Circle.exp Real.pi) := by
  constructor
  · intro h
    have h0 : Real.sin s = Real.sin t := congrFun (congrArg WithLp.ofLp h) 0
    have h1 : Real.sin s ^ 2 * Real.cos s = Real.sin t ^ 2 * Real.cos t :=
      congrFun (congrArg WithLp.ofLp h) 1
    by_cases hc : Real.cos s = Real.cos t
    · exact Or.inl ((Manifold.circleExp_eq_iff_sub s t).2
        (exists_int_sub_eq_of_cos_eq_of_sin_eq hc h0))
    rw [← h0] at h1
    have hs : Real.sin s = 0 := by
      by_contra hne
      exact hc (mul_left_cancel₀ (pow_ne_zero 2 hne) h1)
    have hs2 : Real.sin t = 0 := h0 ▸ hs
    have key : ∀ x : ℝ, Real.sin x = 0 →
        Circle.exp x = Circle.exp 0 ∨ Circle.exp x = Circle.exp Real.pi := by
      intro x hx
      have h' := Real.sin_sq_add_cos_sq x
      rw [hx] at h'
      have h'' : (Real.cos x - 1) * (Real.cos x + 1) = 0 := by linarith
      rcases mul_eq_zero.1 h'' with h3 | h3
      · exact Or.inl ((Manifold.circleExp_eq_iff_sub _ _).2
          (exists_int_sub_eq_of_cos_eq_of_sin_eq (by rw [Real.cos_zero]; linarith)
            (by rw [hx, Real.sin_zero])))
      · exact Or.inr ((Manifold.circleExp_eq_iff_sub _ _).2
          (exists_int_sub_eq_of_cos_eq_of_sin_eq (by rw [Real.cos_pi]; linarith)
            (by rw [hx, Real.sin_pi])))
    rcases key s hs with h3 | h3 <;> rcases key t hs2 with h4 | h4
    · exact Or.inl (h3.trans h4.symm)
    · exact Or.inr (by rw [h3, h4])
    · exact Or.inr (by rw [h3, h4]; exact Sym2.eq_swap)
    · exact Or.inl (h3.trans h4.symm)
  · have hexp : ∀ a b : ℝ, Circle.exp a = Circle.exp b → touchingCurve a = touchingCurve b := by
      intro a b h
      rw [← Manifold.circleDescent_exp periodic_touchingCurve a, h,
        Manifold.circleDescent_exp periodic_touchingCurve b]
    rintro (h | h)
    · exact hexp s t h
    · rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hexp _ _ h1, hexp _ _ h2, touchingCurve_zero_eq_pi]
      · rw [hexp _ _ h1, hexp _ _ h2, touchingCurve_zero_eq_pi]

end Knot
