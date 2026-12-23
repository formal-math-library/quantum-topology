/-
The standard Heegaard splitting of `L(p, q)` with its attaching circles.
-/
import Canon.Lemmas.HeegaardFloer.LensTorus
import Canon.Published3.Manifold3.LensSplitting

/-!
# The standard Heegaard splitting of `L(p, q)`

The two solid tori and the two meridians with which the proofs describe the standard Heegaard
diagram of the lens space `L(p, q)` are the official ones for the projection of the three-sphere
onto `L(p, q)`.
-/

open HeegaardFloer Manifold3

namespace Published3.Links.LensSplitting

variable (p : ℕ) (q : ℤ)

/-- The piece `|z| ≤ |w|` of the proofs is the first solid torus. -/
theorem lowerPiece_eq : LensTorus.lowerPiece p q = lensLower (LensSpace.mk p q) :=
  rfl

/-- The piece `|w| ≤ |z|` of the proofs is the second solid torus. -/
theorem upperPiece_eq : LensTorus.upperPiece p q = lensUpper (LensSpace.mk p q) :=
  rfl

/-- The meridian of the piece `|z| ≤ |w|` is the attaching circle of the first solid torus. -/
theorem lower_eq (i : Fin 1) : LensTorus.lower p q i = lensLowerCircle (LensSpace.mk p q) := by
  refine funext fun u => congrArg (LensSpace.mk p q) (Subtype.ext (PiLp.ext fun j => ?_))
  fin_cases j <;> simp [LensTorus.sphereTorusPoint, ComplexSphere.mk, div_eq_inv_mul]

/-- The meridian of the piece `|w| ≤ |z|` is the attaching circle of the second solid torus. -/
theorem upper_eq (i : Fin 1) : LensTorus.upper p q i = lensUpperCircle (LensSpace.mk p q) := by
  refine funext fun u => congrArg (LensSpace.mk p q) (Subtype.ext (PiLp.ext fun j => ?_))
  fin_cases j <;> simp [LensTorus.sphereTorusPoint, ComplexSphere.mk, div_eq_inv_mul]

end Published3.Links.LensSplitting
