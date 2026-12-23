import Canon.Other.Proofs.Skein.Torus.Curves
import Canon.Skein.Torus
import Canon.Skein.TorusMulticurve

/-!
# Curves on the torus and on the once-punctured torus

The proofs draw the curve of slope `(p, q)` on the torus as the straight line through a point `a`,
with a parameter of period one. It is the translate by `a` of the official curve of this slope; for
`a = 1` the two have the same points. The once-punctured torus of the proofs lacks the point
`(-1, -1)`, the official one the point `(1, 1)`. Turning both circles by a half turn identifies the
two surfaces, and takes the longitude and the meridian to the official links labelled `(1, 0)` and
`(0, 1)`.

## Main results

* `Published2.Links.TorusCurves.curve_eq_mul_torusSlopeCurve`: for all slopes and all points.
* `Published2.Links.TorusCurves.image_x₁`, `Published2.Links.TorusCurves.image_x₂`: the longitude
  and the meridian of the once-punctured torus.
-/

open Real Set

noncomputable section

namespace Published2.Links.TorusCurves

/-- **The curve of slope `(p, q)` through the point `a`** is the official curve of this slope,
translated by `a` and run through in period one. -/
theorem curve_eq_mul_torusSlopeCurve (a : Canon.Torus) (p q : ℤ) (h : IsCoprime p q) (t : ℝ) :
    Canon.Skein.Torus.curve a p q h t =
      a * Skein.torusSlopeCurve p q h (Circle.exp (2 * π * t)) := by
  have key : ∀ r : ℤ, Circle.exp (2 * π * r * t) = Circle.exp (2 * π * t) ^ r := fun r => by
    rw [← Circle.exp_zsmul, zsmul_eq_mul]
    congr 1
    ring
  exact Prod.ext (congrArg (a.1 * ·) (key p)) (congrArg (a.2 * ·) (key q))

/-- The points after `t` turns are all points of the circle. -/
theorem surjective_exp : Function.Surjective fun t : ℝ => Circle.exp (2 * π * t) :=
  Circle.exp_surjective.comp (mul_left_surjective₀ two_pi_pos.ne')

/-- The points of the curve of slope `(p, q)` through `a` are those of the official curve,
translated by `a`. -/
theorem range_curve (a : Canon.Torus) (p q : ℤ) (h : IsCoprime p q) :
    (Canon.Skein.Torus.curve a p q h).range = (a * ·) '' range (Skein.torusSlopeCurve p q h) := by
  rw [← surjective_exp.range_comp, ← range_comp]
  exact congrArg range (funext fun t => curve_eq_mul_torusSlopeCurve a p q h t)

/-- A half turn of both circles takes the torus without the point `(-1, -1)` to the torus without
the point `(1, 1)`. -/
def halfTurn : Canon.Skein.Torus.punctured ≃ₜ Surface.puncturedTorus :=
  (Homeomorph.mulLeft Canon.Skein.Torus.puncture).subtype fun x => by
    have h : Canon.Skein.Torus.puncture * Canon.Skein.Torus.puncture = 1 := by
      have h1 : Circle.exp π * Circle.exp π = 1 := by
        rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
      exact Prod.ext h1 h1
    show x ≠ Canon.Skein.Torus.puncture ↔ Canon.Skein.Torus.puncture * x ≠ 1
    rw [← h, (mul_right_injective Canon.Skein.Torus.puncture).ne_iff]

/-- The half turn on a point. -/
theorem coe_halfTurn (x : Canon.Skein.Torus.punctured) :
    (halfTurn x : Circle × Circle) = (-(x : Circle × Circle).1, -(x : Circle × Circle).2) := by
  have h : Circle.exp π = -1 := Circle.ext (by simp [Circle.coe_exp])
  show Canon.Skein.Torus.puncture * (x : Circle × Circle) = _
  rw [Canon.Skein.Torus.puncture, h]
  exact Prod.ext (neg_one_mul _) (neg_one_mul _)

/-- **The longitude of the once-punctured torus** is the official link labelled `(1, 0)`. -/
theorem image_x₁ :
    halfTurn '' Canon.Skein.Torus.x₁.range = Skein.puncturedTorusMulticurve (1, 0) := by
  have h (t : ℝ) : (halfTurn (Canon.Skein.Torus.x₁ t) : Circle × Circle) =
      (-Circle.exp (2 * π * t), -1) := by
    rw [coe_halfTurn]
    simp [Canon.Skein.Torus.x₁, Canon.Skein.Torus.restrictToPunctured,
      curve_eq_mul_torusSlopeCurve, Skein.torusSlopeCurve]
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    simp [Skein.puncturedTorusMulticurve, Skein.torusMulticurve, h]
  · have hy' : (1 : Circle) = -(y : Circle × Circle).2 := by
      simpa [Skein.puncturedTorusMulticurve, Skein.torusMulticurve] using hy
    obtain ⟨t, ht : Circle.exp _ = _⟩ := surjective_exp (-(y : Circle × Circle).1)
    refine ⟨_, ⟨t, rfl⟩, Subtype.ext ((h t).trans ?_)⟩
    rw [ht, hy', neg_neg, neg_neg]

/-- **The meridian of the once-punctured torus** is the official link labelled `(0, 1)`. -/
theorem image_x₂ :
    halfTurn '' Canon.Skein.Torus.x₂.range = Skein.puncturedTorusMulticurve (0, 1) := by
  have h (t : ℝ) : (halfTurn (Canon.Skein.Torus.x₂ t) : Circle × Circle) =
      (-1, -Circle.exp (2 * π * t)) := by
    rw [coe_halfTurn]
    simp [Canon.Skein.Torus.x₂, Canon.Skein.Torus.restrictToPunctured,
      curve_eq_mul_torusSlopeCurve, Skein.torusSlopeCurve]
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    simp [Skein.puncturedTorusMulticurve, Skein.torusMulticurve, h]
  · have hy' : (y : Circle × Circle).1 = -1 := by
      simpa [Skein.puncturedTorusMulticurve, Skein.torusMulticurve] using hy
    obtain ⟨t, ht : Circle.exp _ = _⟩ := surjective_exp (-(y : Circle × Circle).2)
    refine ⟨_, ⟨t, rfl⟩, Subtype.ext ((h t).trans ?_)⟩
    rw [ht, neg_neg, ← hy']

end Published2.Links.TorusCurves
