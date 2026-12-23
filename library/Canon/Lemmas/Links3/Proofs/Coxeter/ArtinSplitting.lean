/-
The factors of the splitting of an Artin group at a pair of indices.
-/
import Canon.Lemmas.Coxeter.ArtinKPiOne.Amalgam
import Canon.Published3.Coxeter.ArtinSplitting

/-!
# The splitting of an Artin group at a pair of indices

The proof that the complement of a hyperplane arrangement is aspherical splits an Artin group into
the images of the Artin groups of two smaller Coxeter matrices.  These images are the standard
parabolic subgroups that are the official factors of the splitting.

## Main result

* `Published3.Links.ArtinSplitting.splitFactor_eq`: the factors agree.
-/

namespace Published3.Links.ArtinSplitting

/-- The two factors of the splitting of an Artin group are the official ones. -/
theorem splitFactor_eq {B : Type*} (M : CoxeterMatrix B) (s t : B) (i : Fin 2) :
    CoxeterMatrix.splitFactor M s t (finTwoEquiv i) = Coxeter.splitFactor M s t i := by
  fin_cases i <;> exact M.range_restrictBraidHom _

end Published3.Links.ArtinSplitting
