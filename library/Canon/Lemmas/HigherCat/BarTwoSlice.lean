import Canon.Lemmas.HigherCat.BarSpace
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.HoPullbackComplete

/-!
# The first direction of a double delooping

Where its second index is `0`, the double bar construction of a commutative monoid is a point in
every level of the first direction, so this simplicial space is complete, however many invertible
elements the monoid has.

## Main results

* `HigherCat.isCompleteSegalSpace_bar_two_slice`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- The first direction of the double delooping of a monoid, at second index `0`, is a point in
every level, so it is a complete Segal space. -/
theorem isCompleteSegalSpace_bar_two_slice (A : Type u) [AddCommMonoid A]
    (m : Fin 2 → SimplexCategory) (hm : (m 1).len = 0) :
    IsCompleteSegalSpace ((bar 2 A).slice 0 m) := by
  have e : (bar 2 A).slice 0 m ≅
      (Functor.const SimplexCategoryᵒᵖ).obj (discrete.obj PUnit.{u + 1}) :=
    NatIso.ofComponents
      (fun a => discrete.mapIso (Equiv.toIso (barSet.equivPUnit A (i := 1)
        (m := (sliceFunctor 0 m).obj a.unop)
        (by rw [sliceFunctor_len, if_neg (by decide)]; exact hm))))
      (fun f => by
        ext j x
        rfl)
  have := discrete_kanComplex PUnit.{u + 1}
  exact IsCompleteSegalSpace.of_iso e.symm ((isCompleteSegalSpace_const_iff _).2 inferInstance)

end HigherCat
