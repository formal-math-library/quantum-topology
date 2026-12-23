import Canon.Lemmas.Skein.TorusPresentation
import Canon.Published.Skein.TorusRelations

/-!
# The defining relations of the skein algebra of the torus

The relations of Bullock and Przytycki among the three generators of the free algebra are listed by
`Skein.TorusProductToSum.presentationRelations`. They are the elements
`Published.Skein.torusRelators` of these generators.

## Main results

* `Published.Links.TorusPresentation.presentationRelations_eq`: the two sets are equal.
-/

namespace Published.Links.TorusPresentation

variable {R : Type*} [CommRing R]

/-- **The defining relations agree.** The set `Skein.TorusProductToSum.presentationRelations` is
`Published.Skein.torusRelators` for the generators of the free algebra on three letters. -/
theorem presentationRelations_eq (A : Rˣ) :
    Skein.TorusProductToSum.presentationRelations A =
      Published.Skein.torusRelators A (FreeAlgebra.ι R) := by
  rw [Skein.TorusProductToSum.presentationRelations_eq, Published.Skein.torusRelators,
    Skein.cyclicCommutatorRelators, Published.Skein.cubicRelator]
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_succ,
    eq_comm (a := x), zero_add, IsEmpty.exists_iff]
  tauto

end Published.Links.TorusPresentation
