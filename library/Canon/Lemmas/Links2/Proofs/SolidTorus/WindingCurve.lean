/-
Winding curves in a solid torus.
-/
import Canon.Other.Proofs.Lemmas.Skein.LensSpanning.TubeLinks
import Canon.Skein.Torus

/-!
# Winding curves and slope curves

The winding curves of the proofs, in the cover `ℝ × ℂ` of the solid torus `Circle × ℂ`, are the
lifts of the official curves of given slope on the torus.

## Main result

* `Published2.Links.SolidTorus.eq_windingCurve_iff`.
-/

open Real Canon.SolidTorus

namespace Published2.Links.SolidTorus

variable {α β : ℤ}

/-- The winding curve covers the points of the curve of its slope. -/
theorem cover_windingCurve (α β : ℤ) (r t : ℝ) : cover (windingCurve α β r t) =
    (Circle.exp (2 * π * t) ^ α, (r : ℂ) * (Circle.exp (2 * π * t) ^ β : Circle)) := by
  rw [← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, Circle.coe_exp]
  refine Prod.ext (congrArg Circle.exp ?_) (congrArg (fun z => (r : ℂ) * Complex.exp z) ?_)
  · change 2 * π * (α * t) = _
    ring
  · push_cast
    ring

/-- **Winding curves.**  Put the official curve of slope `(α, β)` on the torus around the core of
the solid torus, at the distance `r`.  The winding curve is its lift to the cover that starts at the
angle zero: it is the only continuous curve that does so and that lies, at every time `t`, over the
point of the official curve with the parameter `e^{2πit}`. -/
theorem eq_windingCurve_iff (h : IsCoprime α β) (r : ℝ) {c : ℝ → ℝ × ℂ} (hc : Continuous c) :
    c = windingCurve α β r ↔ (c 0).1 = 0 ∧ ∀ t, cover (c t) =
      ((Skein.torusSlopeCurve α β h (Circle.exp (2 * π * t))).1,
        (r : ℂ) * (Skein.torusSlopeCurve α β h (Circle.exp (2 * π * t))).2) := by
  constructor
  · rintro rfl
    exact ⟨by simp [windingCurve], cover_windingCurve α β r⟩
  · rintro ⟨h0, h1⟩
    have h2 : ∀ t, cover (c t) = cover (windingCurve α β r t) := fun t =>
      (h1 t).trans (cover_windingCurve α β r t).symm
    have hw := (contDiff_windingCurve α β r).continuous
    have h3 : (fun t => (c t).1) = fun t => (windingCurve α β r t).1 :=
      Circle.isCoveringMap_exp.eq_of_comp_eq hc.fst hw.fst
        (funext fun t => congrArg Prod.fst (h2 t)) 0 (by simp [h0, windingCurve])
    exact funext fun t => Prod.ext (congrFun h3 t) (congrArg (fun x : Circle × ℂ => x.2) (h2 t))

end Published2.Links.SolidTorus
