import Canon.Lemmas.Coxeter.ArtinKPiOne.Dihedral
import Canon.Lemmas.Coxeter.ArtinKPiOne.Subsystem
import Canon.Published3.Coxeter.ArtinParabolic
import Canon.Published3.Coxeter.MinimalCosetReps

/-!
# Parabolic subgroups in the proof that Artin groups are of type `K(π, 1)`

The proof uses the shortest representatives of the cosets of a standard parabolic subgroup of a
Coxeter group, and the homomorphism between the Artin groups of a subsystem and of the whole system.
Both are the official ones, for the Coxeter group of a matrix.
-/

namespace Published3.Links.ArtinSubsystem

variable {B : Type*} (M : CoxeterMatrix B) (T : Set B)

/-- The shortest coset representatives are the official ones. -/
theorem minimalReps_eq : M.minimalReps T = Coxeter.minLeftCosetReps M.toCoxeterSystem T := rfl

/-- The homomorphism from the Artin group of a subsystem is the official one. -/
theorem restrictBraidHom_eq : M.restrictBraidHom T = Coxeter.artinParabolicHom M T := rfl

end Published3.Links.ArtinSubsystem
