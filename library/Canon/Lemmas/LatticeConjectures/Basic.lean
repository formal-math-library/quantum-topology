import Canon.FusionTheory.LevinWen
import Canon.Lemmas.CombinatorialMap.Trivalent
import Canon.Lemmas.FusionTheory.Vacuum

/-!
# The vacuum and the legs of a root

Facts about a fusion theory in coordinates and about the roots of a map that both lattice models
use: the vacuum is self-dual of quantum dimension one, and the two legs of a root stand at its
vertex.

## Main results

* `LatticeConjectures.qdim_vacuum`, `LatticeConjectures.dual_vacuum`,
  `LatticeConjectures.vert_legs`.
-/

namespace LatticeConjectures

open FusionTheory CombinatorialMapB

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-- The vacuum is its own antiparticle. -/
theorem dual_vacuum : T.dual T.one = T.one :=
  T.vacuum_left _ _ (T.cup T.one)

/-- The quantum dimension of the vacuum is one. -/
theorem qdim_vacuum : T.qdim T.one = 1 := by
  have hz := T.norm_zigzag (T.unitL T.one) (T.unitL T.one)
  rw [T.unitR_one] at hz
  have h1 := T.triangle T.one T.one T.one (T.unitL T.one)
  rw [T.unitR_one] at h1
  rw [h1, norm_one] at hz
  exact inv_eq_one.1 hz.symm

/-- The two legs of a root stand at its vertex. -/
theorem vert_legs {D : Type u} {V E F : Type*} [Finite D] [DecidableEq D]
    {Γ : CombinatorialMapB D V E F} {dir : E → D} (r : D) :
    Γ.vert (Γ.firstLeg dir r) = Γ.vert r ∧ Γ.vert (Γ.secondLeg dir r) = Γ.vert r := by
  unfold firstLeg secondLeg
  split_ifs <;> simp [vert_rot_apply]

end LatticeConjectures
