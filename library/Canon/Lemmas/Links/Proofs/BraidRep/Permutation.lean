import Canon.Lemmas.JonesRep.PermRep
import Canon.Published.BraidRep.Permutation

/-!
# The permutation representation of the braid group over the complex numbers

`JonesRep.permRep` and `Published.BraidRep.permutationRep` both let a braid act on coordinate
vectors through its permutation. The first has complex coordinates and the second coordinates in any
commutative semiring, so the first is the second over the complex numbers.
-/

namespace Published.Links.BraidRep

/-- The permutation representation `JonesRep.permRep` of the braid group on `n` strands is the
permutation representation `Published.BraidRep.permutationRep` over the complex numbers. -/
theorem permRep_eq_permutationRep (n : ℕ) :
    JonesRep.permRep n = Published.BraidRep.permutationRep ℂ n := by
  refine MonoidHom.ext fun b => LinearMap.ext fun v => funext fun i => ?_
  rw [JonesRep.permRep_apply, ← map_inv]
  rfl

end Published.Links.BraidRep
