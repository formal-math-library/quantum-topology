/-
The crossing signs and the crossing matrix of a code are those of the curves on the surface.
-/
import Canon.Lemmas.FloerAnalysis.BDC.CodeOrientation
import Canon.Published2.IntersectionMatrix

/-!
# Crossing signs and the intersection matrix of a code

A cell code records the circles of a Heegaard diagram by their crossings. At each crossing the four
ends are the radii of directions `1`, `i`, `-1` and `-i` in a positive chart, and an orientation of
the circles gives each end a sign. So the lower circle has the tangent vector `±1` and the upper one
the tangent vector `±i`, with the signs of the first two ends. We show that the crossing sign and
the crossing matrix of a code are the sign of these two vectors and the intersection matrix of the
two families of circles.
-/

namespace Published2.Links.CodeCrossings

open FloerAnalysis

/-- The sign of the basis `(a, b i)` of the plane is `a b`, for signs `a` and `b`. -/
theorem sign_mul_I (a b : ℤˣ) :
    FiniteTypeSurface.crossingSign ((a : ℤ) : ℂ) ((b : ℤ) * Complex.I) = ((a * b : ℤˣ) : ℤ) := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp [FiniteTypeSurface.crossingSign]

/-- The sign of a crossing of a code is the sign of the tangent vectors of the lower and the upper
circle at this crossing. -/
theorem crossingSign_eq {m : ℕ} (s : Fin m × ZMod 4 → ℤˣ) (p : Fin m) :
    (BDC.crossingSign s p : ℤ) =
      FiniteTypeSurface.crossingSign ((s (p, 0) : ℤ) : ℂ) ((s (p, 1) : ℤ) * Complex.I) :=
  (sign_mul_I _ _).symm

/-- The crossing matrix of a code with given signs is the intersection matrix of any curves that
cross in the same way with these signs. -/
theorem crossingMatrix_eq_of_sign {m g : ℕ} (circ : Fin m × Bool → Fin g) {ε : Fin m → ℤˣ}
    {v w : Fin m → ℂ} (h : ∀ p, FiniteTypeSurface.crossingSign (v p) (w p) = ε p) :
    BDC.crossingMatrix circ ε =
      intersectionMatrix (fun p => circ (p, false)) (fun p => circ (p, true)) v w := by
  ext i j
  simp only [BDC.crossingMatrix_apply, intersectionMatrix, h, Matrix.sum_apply, Matrix.single_apply,
    Finset.sum_filter]

/-- The crossing matrix of a code with the crossing signs `ε` is the intersection matrix of the
lower and the upper circles, with the tangent vectors `1` and `ε i` at the crossings. -/
theorem crossingMatrix_eq {m g : ℕ} (circ : Fin m × Bool → Fin g) (ε : Fin m → ℤˣ) :
    BDC.crossingMatrix circ ε =
      intersectionMatrix (fun p => circ (p, false)) (fun p => circ (p, true)) (fun _ => 1)
        fun p => (ε p : ℤ) * Complex.I :=
  crossingMatrix_eq_of_sign circ fun p => by simpa using sign_mul_I 1 (ε p)

/-- The crossing matrix of an oriented code is the intersection matrix of its oriented circles. -/
theorem crossingMatrix_crossingSign {m g : ℕ} (circ : Fin m × Bool → Fin g)
    (s : Fin m × ZMod 4 → ℤˣ) :
    BDC.crossingMatrix circ (BDC.crossingSign s) =
      intersectionMatrix (fun p => circ (p, false)) (fun p => circ (p, true))
        (fun p => ((s (p, 0) : ℤ) : ℂ)) fun p => (s (p, 1) : ℤ) * Complex.I :=
  crossingMatrix_eq_of_sign circ fun p => (crossingSign_eq s p).symm

end Published2.Links.CodeCrossings
