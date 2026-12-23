import Canon.Lemmas.Links2.Proofs.Skein.PuncturedThreaded
import Canon.Lemmas.Links2.Proofs.TorusSkein.LongElement
import Canon.Other.Proofs.Lemmas.Skein.Torus.LongRelation

/-!
# The long element of the once-punctured torus

The proofs form the long element of three standard curves on the once-punctured torus.  In the
official skein algebra it is the official cubic relator of the curves of slopes `(1, 0)`, `(0, 1)`
and `(1, 1)`.

## Main results

* `Published2.Links.TorusCurves.image_x₃`: the third curve.
* `Published2.Links.TorusSkein.puncturedSkeinEquiv_longElement`: the long elements agree.
-/

open Real Set

namespace Published2.Links

/-- **The diagonal of the once-punctured torus** is the official link labelled `(1, 1)`. -/
theorem TorusCurves.image_x₃ :
    TorusCurves.halfTurn '' Canon.Skein.Torus.x₃.range = Skein.puncturedTorusMulticurve (1, 1) := by
  have hπ : Circle.exp π = -1 := Circle.ext (by simp [Circle.coe_exp])
  have h (t : ℝ) : (TorusCurves.halfTurn (Canon.Skein.Torus.x₃ t) : Circle × Circle) =
      (-Circle.exp (2 * π * t), Circle.exp (2 * π * t)) := by
    rw [TorusCurves.coe_halfTurn]
    simp [Canon.Skein.Torus.x₃, Canon.Skein.Torus.restrictToPunctured,
      TorusCurves.curve_eq_mul_torusSlopeCurve, Skein.torusSlopeCurve, hπ]
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    simp [Skein.puncturedTorusMulticurve, Skein.torusMulticurve, h]
  · have hy' : (y : Circle × Circle).1 = -(y : Circle × Circle).2 := by
      simpa [Skein.puncturedTorusMulticurve, Skein.torusMulticurve] using hy
    obtain ⟨t, ht : Circle.exp _ = _⟩ := TorusCurves.surjective_exp (y : Circle × Circle).2
    refine ⟨_, ⟨t, rfl⟩, Subtype.ext ((h t).trans ?_)⟩
    rw [ht, ← hy']

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- **The long element of the once-punctured torus** is the official cubic relator of the curves of
slopes `(1, 0)`, `(0, 1)` and `(1, 1)`. -/
theorem TorusSkein.puncturedSkeinEquiv_longElement :
    TorusCurves.puncturedSkeinEquiv A (Canon.Skein.Torus.longElement A) =
      let o := _root_.Surface.torusOrientation.restrictOpens _root_.Surface.puncturedTorus
      Published.Skein.cubicRelator A
        ![Skein.curveClass o R A (Skein.puncturedTorusMulticurve (1, 0)),
          Skein.curveClass o R A (Skein.puncturedTorusMulticurve (0, 1)),
          Skein.curveClass o R A (Skein.puncturedTorusMulticurve (1, 1))] := by
  rw [Canon.Skein.Torus.longElement, TorusSkein.longElement_eq, ← TorusCurves.image_x₁,
    ← TorusCurves.image_x₂, ← TorusCurves.image_x₃]
  simp only [← TorusCurves.puncturedSkeinEquiv_curve]
  simp [Published.Skein.cubicRelator]

end Published2.Links
