/-
Sifted simplicial sets: the notion of the proofs and the official one.
-/
import Canon.Bridge.Proofs.Export.Higher.Cofinal

/-!
# Sifted simplicial sets

`SSet.IsSifted_o` and the official `InfinityCat.IsSifted` both ask that a simplicial set be nonempty
with a cofinal diagonal.  Their notions of a cofinal map compare the maps over the base into a right
fibration by a weak equivalence and by a homotopy equivalence respectively; both sides are Kan
complexes, so the two agree.

## Main results

* `Published2.Links.Quasicategory.isSifted_iff`: the same simplicial sets are sifted.
-/

universe u

open CategoryTheory

namespace Published2.Links.Quasicategory

/-- A simplicial set is sifted in the sense of the proofs if and only if it is sifted in the
official sense, for every simplicial set. -/
theorem isSifted_iff (K : SSet.{u}) : SSet.IsSifted_o K ↔ InfinityCat.IsSifted K :=
  and_congr_right fun _ => (Export.isCofinal_iff_o _).symm

end Published2.Links.Quasicategory
