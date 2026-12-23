import Canon.Algebra.Lie.BakerCampbellHausdorff
import Canon.Other.Proofs.Lemmas.FiniteType.Series.GroupLike

/-!
# The coproduct of non-commutative power series

Two constructions of the non-commutative power series in a set of variables have the same elements:
the series over the free algebra whose coefficient of degree `n` is a combination of words of length
`n`. The same holds for the two constructions of the completed tensor square. Under these
identifications the two coproducts of series agree.

## Main results

* `Published3.Links.FreeSeries.completedDiagonal_seriesEquiv`
-/

namespace Published3.Links.FreeSeries

open scoped TensorProduct

noncomputable section

variable (R : Type*) [CommRing R] (X : Type*)

/-- The two algebras of non-commutative power series consist of the same series. -/
def seriesEquiv : Canon.FreeSeries R X ≃ₐ[R] FreeAlgebra.powerSeriesCompletion R X :=
  Subalgebra.equivOfEq _ _ rfl

/-- The two completed tensor squares of the free algebra consist of the same series. -/
def pairEquiv :
    Canon.gradedCompletion (Canon.FreeSeries.pairGrading R X) ≃ₐ[R]
      FreeAlgebra.completedTensor R X :=
  Subalgebra.equivOfEq _ _ rfl

variable {R X}

/-- The identification of the two algebras of series leaves the coefficients as they are. -/
theorem coe_seriesEquiv (a : Canon.FreeSeries R X) :
    (seriesEquiv R X a : PowerSeries (FreeAlgebra R X)) = a :=
  rfl

/-- The identification of the two completed tensor squares leaves the coefficients as they are. -/
theorem coe_pairEquiv (a : Canon.gradedCompletion (Canon.FreeSeries.pairGrading R X)) :
    (pairEquiv R X a : PowerSeries (FreeAlgebra R X ⊗[R] FreeAlgebra R X)) = a :=
  rfl

/-- The two coproducts of non-commutative power series, in which every variable is primitive,
agree. -/
theorem completedDiagonal_seriesEquiv (a : Canon.FreeSeries R X) :
    FreeAlgebra.completedDiagonal R X (seriesEquiv R X a) =
      pairEquiv R X (Canon.FreeSeries.seriesCoproduct a) := by
  refine Subtype.ext (PowerSeries.ext fun n => ?_)
  have h : Canon.GradedCompletion.component n (Canon.FreeSeries.seriesCoproduct a) =
      Canon.FreeSeries.freeCoproduct (Canon.GradedCompletion.component n a) := by
    simp [Canon.FreeSeries.seriesCoproduct]
  exact (PowerSeries.coeff_map _ _ _).trans h.symm

end

end Published3.Links.FreeSeries
