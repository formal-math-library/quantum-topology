/-
The existence of the action of the permutations of equally directed parallels.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Outer.Proofs.BirthDeath
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Top.Proofs.Algebra
import Canon.Models.FurtherNotions.ParallelBraids

/-!
# The permutations of equally directed parallels act

On the `gl_N` homology of a cable over `ℂ`, the cobordisms that braid equally directed parallels act
through the permutations of these parallels.

## Main results

* `FurtherNotions.existsUnique_isParallelAction_of_two_le`: exactly one homomorphism is the action of
  these permutations.
-/

open scoped Manifold
open Metric Lasagna

namespace FurtherNotions

/-- **The permutations of equally directed parallels act** on the `gl_N` homology of a cable of a
framed link in `S³` over `ℂ`, for `2 ≤ N`: exactly one homomorphism is their action.

Route: the cobordisms of all braids of parallels act through the permutations of these
(`KhovanovStudies.LasagnaBraid.factorsThroughSymmetricGroups_of_birthDeath`), and every permutation of
equally directed parallels is that of a braid of equally directed parallels
(`FurtherNotions.existsUnique_isParallelAction`). -/
theorem existsUnique_isParallelAction_of_two_le {N m : ℕ} (hN : 2 ≤ N)
    (K : {A : Theory.{0} ℂ N // FoamCat.IsFoamKhRAlgebra A})
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L)
    (k : (Fin m → ℕ) × (Fin m → ℕ)) : ∃! ρ, IsParallelAction K T k ρ :=
  existsUnique_isParallelAction
    (KhovanovStudies.LasagnaBraid.factorsThroughSymmetricGroups_of_birthDeath hN
      (KhovanovStudies.LasagnaBraid.isHomotopic_of_birthDeath hN) K.2 T k)

end FurtherNotions
