import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.Integral

/-!
# Coordinate systems of a field of rational functions

In the field of rational functions in finitely many variables with integer coefficients, a
family indexed like the variables is algebraically independent as soon as every variable is
algebraic over the ring that the family generates: the field is then algebraic over that ring,
and its transcendence degree is the number of the variables.
-/

namespace FockGoncharov

variable {E : Type*} [Finite E]

/-- In the field of rational functions in finitely many variables, a family indexed like the
variables, over whose ring of polynomials every variable is algebraic, is algebraically
independent: the field is algebraic over that ring and has the number of the variables as
transcendence degree. -/
theorem algebraicIndependent_of_isAlgebraic {T : E → FractionRing (MvPolynomial E ℤ)}
    (h : ∀ e, IsAlgebraic (Algebra.adjoin ℤ (Set.range T))
      (algebraMap (MvPolynomial E ℤ) (FractionRing (MvPolynomial E ℤ)) (MvPolynomial.X e))) :
    AlgebraicIndependent ℤ T := by
  have : Algebra.IsAlgebraic (MvPolynomial E ℤ) (FractionRing (MvPolynomial E ℤ)) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (MvPolynomial E ℤ))
  have hX := (IsTranscendenceBasis.mvPolynomial E ℤ).algebraMap_comp
    (A := FractionRing (MvPolynomial E ℤ))
  have hpoly : ∀ p : MvPolynomial E ℤ, IsAlgebraic (Algebra.adjoin ℤ (Set.range T))
      (algebraMap (MvPolynomial E ℤ) (FractionRing (MvPolynomial E ℤ)) p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      have : algebraMap (MvPolynomial E ℤ) (FractionRing (MvPolynomial E ℤ)) (MvPolynomial.C a) =
          algebraMap (Algebra.adjoin ℤ (Set.range T)) (FractionRing (MvPolynomial E ℤ))
            (algebraMap ℤ _ a) := by
        simp
      rw [this]
      exact isAlgebraic_algebraMap _
    | add p q hp hq =>
      rw [map_add]
      exact hp.add hq
    | mul_X p e hp =>
      rw [map_mul]
      exact hp.mul (h e)
  have alg : Algebra.IsAlgebraic (Algebra.adjoin ℤ (Set.range T))
      (FractionRing (MvPolynomial E ℤ)) := by
    refine ⟨fun f => ?_⟩
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial E ℤ) f
    rw [div_eq_mul_inv]
    exact (hpoly p).mul (hpoly q).inv
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℤ T
    hX.cardinalMk_eq_trdeg.le).1

end FockGoncharov
