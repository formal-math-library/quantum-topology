import Canon.Braid.ExponentSum
import Canon.Lemmas.Braid.CoxeterBraidGroup
import Canon.Lemmas.Coxeter.ArtinKPiOne.TitsInterior
import Canon.Lemmas.Coxeter.ArtinKPiOne.TwoDim.Cells

/-!
# Artin groups and their arrangements in two versions

The proof of the `K(π, 1)` conjecture for Artin groups of two-dimensional type works with the
complement of the complexified reflection arrangement over the interior of the Tits cone, given by
the vanishing of coordinates, and with the exponent sum of the Artin group of a Coxeter matrix. The
first is the complement defined by the fixed points of the reflections. The second is, for the
Coxeter matrices of type `A`, the exponent sum of braids.

## Main results

* `Published2.Links.Coxeter.tubeComplement_eq`: the two complements are equal.
* `Published2.Links.Coxeter.exponentSum_eq`: on the braid group the exponent sums agree.
-/

namespace Published2.Links.Coxeter

/-- **The complements over the interior of the Tits cone agree.** For every Coxeter matrix the
complement `CoxeterMatrix.tubeComplement`, given by the vanishing of coordinates of translates, is
the complement `CoxeterMatrix.tubeArrangementComplement`, given by the fixed points of the
reflections. -/
theorem tubeComplement_eq {B : Type*} (M : CoxeterMatrix B) :
    M.tubeComplement = M.tubeArrangementComplement :=
  M.tubeArrangementComplement_eq.symm

/-- **The exponent sums agree on braids.** The braid group on `n` strands is the Artin group of the
Coxeter matrix of type `A` with `n - 1` generators, by the isomorphism `BraidGroup.artinEquiv` that
keeps the generators. There `CoxeterMatrix.exponentSum` is the exponent sum
`Braid.BraidGroup.exponentSum`. -/
theorem exponentSum_eq (n : ℕ) :
    (CoxeterMatrix.A (n - 1)).exponentSum =
      (Braid.BraidGroup.exponentSum n).comp (BraidGroup.artinEquiv n).toMonoidHom :=
  CoxeterMatrix.BraidGroup.hom_ext fun i =>
    (CoxeterMatrix.BraidGroup.lift_braidGenerator _ _ i).trans
      ((congrArg (Braid.BraidGroup.exponentSum n) (BraidGroup.artinEquiv_sigma i)).trans
        (Braid.BraidGroup.lift_σ _ _ _ i)).symm

end Published2.Links.Coxeter
