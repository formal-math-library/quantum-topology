/-
The action of an Artin group on the cosets of a parabolic subgroup.
-/
import Canon.Lemmas.Coxeter.ArtinKPiOne.ParabolicInjective
import Canon.Published3.Coxeter.CosetAction

/-!
# The action of an Artin group on `W^T × A_T`

The proof that parabolic subgroups of Artin groups are Artin groups lets a generator `s` act on a
pair `(w, a)` in two ways, depending on whether `s w` is a minimal representative.  This is so if
and only if `s` does not fix the coset of `w`.

## Main result

* `Published3.Links.CosetAction.cosetAction_eq`: the two actions agree.
-/

open CoxeterMatrix

namespace Published3.Links.CosetAction

variable {B : Type*} (M : CoxeterMatrix B) (T : Set B) [Fintype B] [DecidableEq B]

/-- The actions of a generator agree. -/
theorem cosetPerm_eq (s : B) :
    M.cosetPerm T s = Published3.Coxeter.cosetPerm M.toCoxeterSystem T s := by
  refine Equiv.ext fun ⟨w, a⟩ => ?_
  by_cases h : ∃ t : T, M.toCoxeterSystem.simple s * w = w * M.toCoxeterSystem.simple t
  · obtain ⟨t, ht⟩ := h
    exact (M.cosetPerm_of_eq T ht).trans (Coxeter.cosetPerm_of_eq M.toCoxeterSystem a ht).symm
  · have hw := Coxeter.simple_mul_mem_minLeftCosetReps M.toCoxeterSystem w.2 h
    exact (M.cosetPerm_of_mem T (z := (w, a)) rfl hw).trans
      (Coxeter.cosetPerm_of_mem M.toCoxeterSystem (w' := ⟨_, hw⟩) a rfl).symm

/-- **The actions of the Artin group agree.** -/
theorem cosetAction_eq : M.cosetAction T = Published3.Coxeter.cosetAction M.toCoxeterSystem T :=
  BraidGroup.hom_ext fun s => (BraidGroup.lift_braidGenerator (M.cosetPerm T) _ s).trans <|
    (cosetPerm_eq M T s).trans (BraidGroup.lift_braidGenerator _ _ s).symm

end Published3.Links.CosetAction
