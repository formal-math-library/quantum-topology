/-
The moduli spaces of flat SU(n)-connections of degree zero are rigid.
-/
import Canon.Lemmas.FurtherTheory.Faithful.FlatSections.Proofs.Transport
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Moduli
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Proofs.NoInvariantField
import Canon.Lemmas.FurtherProofs.LaszloRigidity.RigidModuli
import Canon.Lemmas.FurtherProofs.LaszloRoute.ComparisonFamilies

/-!
# Rigidity in degree zero

The moduli space of flat SU(n)-connections of a closed surface with trivial central holonomy is
rigid at every level.  For genus two and rank two it is a projective space; in all other cases it
has no invariant holomorphic vector fields.

## Main result

* `LaszloRigidity.isRigid`
-/

open FurtherTheory.Faithful FlatConnection LaszloRoute QuantumRep.SUn

namespace LaszloRigidity

/-- **The moduli space of degree zero is rigid.** -/
theorem isRigid {g N : ℕ} (hN : 2 ≤ N) (Q : QuantumModuli g N 0) (k : ℕ+) : IsRigid Q k := by
  by_cases hgN : g = 2 ∧ N = 2
  · obtain ⟨rfl, rfl⟩ := hgN
    exact isRigid_genusTwo Q k
  · have : NeZero N := ⟨Q.rank_pos.ne'⟩
    exact isRigid_of_hasNoInvariantField (fun h hh => hasNoInvariantField hgN Q hh)
      (finiteDimensional_verlindeFibre_of_frames (hasSmoothFrames hN Q k))

end LaszloRigidity
