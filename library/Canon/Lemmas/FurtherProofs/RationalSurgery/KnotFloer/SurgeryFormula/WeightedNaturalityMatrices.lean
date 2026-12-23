/-
Naturality squares from matrices of twisted values.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.TwistedCoefficients
import Canon.Lemmas.KnotFloer.SurgeryFormula.WeightedNaturality

/-!
# Naturality squares from matrices

Matrices over the twisted ring for the differentials, the two maps, the two maps of a move and the
homotopy, with the identities of the square, give a naturality square of coefficients below `N`.
The map of the first complexes keeps the label; that of the second ones may change it by weights
of the generators, and when it changes it by these alone its coefficients are those of one map on
every copy, so bijective on hat homology with it.

## Main results

* `KnotFloer.SurgeryFormula.isNaturalitySquare_of_matrices`: the square.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula

variable {N m : ℕ} [NeZero m]

/-- **The square from matrices.** -/
theorem isNaturalitySquare_of_matrices {G G' Q Q' : Type*} [Fintype G] [Fintype G'] [Fintype Q]
    [Fintype Q'] {D : Matrix G G (TwistedRing N m)} {E : Matrix Q Q (TwistedRing N m)}
    {F : Matrix G Q (TwistedRing N m)} {D' : Matrix G' G' (TwistedRing N m)}
    {E' : Matrix Q' Q' (TwistedRing N m)} {F' : Matrix G' Q' (TwistedRing N m)}
    {A : Matrix G G' (TwistedRing N m)} {B : Matrix Q Q' (TwistedRing N m)}
    {H : Matrix G Q' (TwistedRing N m)} (a : Q → ZMod m) (a' : Q' → ZMod m) (hD : IsUntwisted D)
    (hD' : IsUntwisted D') (hA : IsUntwisted A) (comm : D * F = F * E) (comm' : D' * F' = F' * E')
    (commA : D * A = A * D') (commB : E * B = B * E')
    (null : A * F' + F * B = D * H + H * E') :
    IsNaturalitySquare {n : ℤ | n < N} (coefficientsAt D) (coefficientsBetween E a a)
      (coefficientsInto F a) (coefficientsAt D') (coefficientsBetween E' a' a')
      (coefficientsInto F' a') (coefficientsAt A) (coefficientsBetween B a a')
      (coefficientsInto H a') where
  neg_source := coneCoeff_neg (fun _ _ _ h => twistedCoeff_of_neg h _ _)
    (fun _ _ _ h => twistedCoeff_of_neg h _ _) fun _ _ _ h => twistedCoeff_of_neg h _ _
  neg_target := coneCoeff_neg (fun _ _ _ h => twistedCoeff_of_neg h _ _)
    (fun _ _ _ h => twistedCoeff_of_neg h _ _) fun _ _ _ h => twistedCoeff_of_neg h _ _
  neg_square := by
    rintro (x | x) (y | y) n hn <;>
      simp [squareCoeff, coefficientsAt, coefficientsBetween, coefficientsInto,
        twistedCoeff_of_neg hn]
  comm_source x q n hn := by
    rw [convolve_coefficientsAt_into hD _ a x q hn,
      convolve_coefficientsInto_between _ _ a a x q hn, comm]
  comm_target x q n hn := by
    rw [convolve_coefficientsAt_into hD' _ a' x q hn,
      convolve_coefficientsInto_between _ _ a' a' x q hn, comm']
  comm_left x y n hn := by
    rw [convolve_coefficientsAt hD _ x y hn, convolve_coefficientsAt hA _ x y hn, commA]
  comm_right q q' n hn := by
    rw [convolve_coefficientsBetween _ _ a a a' q q' hn,
      convolve_coefficientsBetween _ _ a a' a' q q' hn, commB]
  null x q n hn := by
    rw [convolve_coefficientsAt_into hA _ a' x q hn,
      convolve_coefficientsInto_between _ _ a a' x q hn,
      convolve_coefficientsAt_into hD _ a' x q hn,
      convolve_coefficientsInto_between _ _ a' a' x q hn]
    simp only [coefficientsInto]
    rw [← map_add, ← map_add, ← Matrix.add_apply, ← Matrix.add_apply, null]

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
