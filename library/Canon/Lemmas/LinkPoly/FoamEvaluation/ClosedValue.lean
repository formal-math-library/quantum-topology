/-
The value of a closed foam over a ring, from the sum over its colourings.
-/
import Canon.LinkPoly.FoamEvaluation.PolynomialValue

/-!
# The value of a closed foam

The sum over the colourings of a closed foam is a polynomial with integer coefficients. The value
of the foam over a commutative ring is the image of this polynomial.

* `GlFoam.DecoratedFoam.polynomialValue_eq_iff`: this determines the value.
-/

namespace GlFoam.DecoratedFoam

set_option maxSynthPendingDepth 3

variable {α : Type} [DecidableEq α] (F : DecoratedFoam α) {N : ℕ} {k : Type} [CommRing k]

/-- **The value of a closed foam.** A symmetric polynomial over `k` is the value of a closed foam
exactly when it is the image of an integral polynomial equal to the sum over the colourings. -/
theorem polynomialValue_eq_iff (hF : F.toFoam.IsClosed) (p : SymPoly N k) :
    F.polynomialValue N k = p ↔
      ∃ q : MvPolynomial (Fin N) ℤ,
        algebraMap _ (FractionRing (MvPolynomial (Fin N) ℤ)) q = F.evaluation N ∧
          MvPolynomial.map (Int.castRingHom k) q = p.1 := by
  constructor
  · rintro rfl
    exact ⟨_, F.algebraMap_integralValue N hF, rfl⟩
  · rintro ⟨q, hq, hp⟩
    refine Subtype.ext (Eq.trans ?_ hp)
    rw [IsFractionRing.injective _ _ (hq.trans (F.algebraMap_integralValue N hF).symm)]
    rfl

end GlFoam.DecoratedFoam
