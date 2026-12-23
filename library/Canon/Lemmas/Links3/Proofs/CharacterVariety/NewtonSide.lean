import Canon.Bridge.Proofs.CharacterVariety.APolynomial

/-!
# Newton polygons of iterated polynomials

A polynomial in two variables is an element of `MvPolynomial (Fin 2) R` or, as a polynomial in the
first variable over the polynomials in the second one, of `R[X][X]`. Its Newton polygon and the
sides of this polygon are the same in both readings.
-/

namespace Published3.Links.NewtonSide

open APolynomial Canon.CharacterVariety

variable {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) R)

/-- The Newton polygons agree. -/
theorem newtonPolygon_agreement :
    newtonPolygon (exponentSupport (toIterated p)) = p.newtonPolygon := by
  rw [newtonPolygon, exponentSupport_toIterated, Set.image_image]
  rfl

/-- **Newton sides.** Two lattice points are joined by a side of the Newton polygon in the one
reading exactly when they are in the other. -/
theorem isNewtonSide_agreement (u v : ℤ × ℤ) :
    IsNewtonSide (exponentSupport (toIterated p)) u v ↔ p.IsNewtonSide u v :=
  ⟨fun h => ⟨h.2.2.1, newtonPolygon_agreement p ▸ h.2.2.2⟩, isNewtonSide_exponentSupport⟩

end Published3.Links.NewtonSide
