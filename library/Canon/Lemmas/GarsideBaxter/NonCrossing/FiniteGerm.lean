import Canon.Lemmas.GarsideBaxter.NonCrossing.DualGerm
import Canon.Lemmas.GarsideBaxter.NonCrossing.Meet

/-!
# The Garside germ of a finite Coxeter group

For a finite Coxeter group the interval below a Coxeter element is a balanced lattice. Hence the
flag complex of its lift to the dual Artin group is finitely null.

* `GarsideBaxter.NonCrossing.lengthGerm`: the germ.
* `GarsideBaxter.NonCrossing.isFinitelyNull_flag_dualArtinGroup`: the nullity.
-/

namespace GarsideBaxter.NonCrossing

open Polyhedron

variable {B : Type*} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Finite M.Group]
  (l : List B) (hl : l.Nodup) (hmem : ∀ b, b ∈ l)

/-- The interval below the product of all generators, in a given order, as a lattice germ. -/
noncomputable def lengthGerm : LengthGerm M.Group where
  len := reflectionLength M.toCoxeterSystem
  delta := M.toCoxeterSystem.wordProd l
  len_one := reflectionLength_one _
  eq_one := eq_one_of_reflectionLength_eq_zero _
  mul_le := reflectionLength_mul_le _
  balanced x := by
    have h := reflectionLength_conj M.toCoxeterSystem x (x⁻¹ * M.toCoxeterSystem.wordProd l)
    rw [mul_inv_cancel_left] at h
    omega
  exists_meet _ _ ha hb := exists_meet hl hmem ha hb

include hl hmem in
/-- The flag complex of the lifted interval on the dual Artin group is finitely null. -/
theorem isFinitelyNull_flag_dualArtinGroup :
    IsFinitelyNull (flag (dualLift M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) ''
      reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l))) :=
  isFinitelyNull_flag_germDual (lengthGerm M l hl hmem) rfl rfl

end GarsideBaxter.NonCrossing
