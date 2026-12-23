import Canon.Lemmas.RingTheory.ExtAlgebra.FiniteGeneration
import Mathlib.CategoryTheory.Abelian.Projective.Dimension

/-!
# The global dimension of a Hopf algebra

## Main results

* `Hopf.hasProjectiveDimensionLT_of_counit`: no module over a Hopf algebra has larger projective
  dimension than the trivial module.
-/

universe u

open CategoryTheory Abelian

namespace Hopf

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]

/-- **The trivial module has the largest projective dimension**: every class in `Ext(M, N)` comes
from a class in `Ext(k, Hom(M, N))`. -/
theorem hasProjectiveDimensionLT_of_counit {n : ℕ}
    (h : HasProjectiveDimensionLT (Bialgebra.counitAlgHom k H).augmentationModule n)
    (M : Type u) [AddCommGroup M] [Module H M] :
    HasProjectiveDimensionLT (ModuleCat.of H M) n := by
  refine HasProjectiveDimensionLT.mk fun i hi N e => ?_
  obtain ⟨y, rfl⟩ := Bialgebra.extOfHomClass_surjective (k := k) i e
  rw [y.eq_zero_of_hasProjectiveDimensionLT n hi, map_zero]

end Hopf
