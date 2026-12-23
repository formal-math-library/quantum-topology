/-
The evaluation read over a domain of characteristic zero.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackGluing

/-!
# The value of a closed foam over a domain

Over a domain of characteristic zero the polynomial value of a closed foam is its evaluation, an
integral rational function, carried to the rational functions over the domain.

* `GlFoam.ratFunMap`: integral rational functions as rational functions over the domain.
* `GlFoam.algebraMap_polynomialValue`: the value is the evaluation carried over.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

open Triangulation

variable (N : ℕ) (k : Type) [CommRing k] [IsDomain k] [CharZero k]

/-- Integral rational functions as rational functions over `k`. -/
noncomputable def ratFunMap :
    FractionRing (MvPolynomial (Fin N) ℤ) →+* FractionRing (MvPolynomial (Fin N) k) :=
  IsLocalization.map (M := nonZeroDivisors (MvPolynomial (Fin N) ℤ))
    (T := nonZeroDivisors (MvPolynomial (Fin N) k)) (FractionRing (MvPolynomial (Fin N) k))
    (MvPolynomial.map (σ := Fin N) (Int.castRingHom k))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (MvPolynomial.map_injective _ (RingHom.injective_int (Int.castRingHom k))))

/-- On a closed foam the value over `k` is the evaluation mapped. -/
theorem algebraMap_polynomialValue {α : Type} [DecidableEq α] (F : DecoratedFoam α)
    (hF : F.toFoam.IsClosed) :
    algebraMap (MvPolynomial (Fin N) k) (FractionRing (MvPolynomial (Fin N) k))
      (F.polynomialValue N k).1 = ratFunMap N k (F.evaluation N) := by
  rw [← F.algebraMap_integralValue N hF, ratFunMap, IsLocalization.map_eq]
  rfl

end GlFoam
