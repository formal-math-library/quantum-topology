/-
The complement of the Borromean rings carries a complete hyperbolic structure of volume
`16 Λ(π/4)`.
-/
import Canon.Lemmas.Hyperbolic.Borromean.RigidVolume
import Canon.Lemmas.Knot.BorromeanComplement

/-!
# The volume of the hyperbolic structure on the complement of the Borromean rings

The complement of the Borromean rings in the 3-sphere is the orbit space of hyperbolic 3-space
by the group `Hyperbolic.Borromean.group`, and every complete hyperbolic structure with this
group has volume `16 Λ(π/4) = 7.327…`, where `Λ` is the Lobachevsky function.

* `Knot.exists_completeStructure_complement_borromeanRings_volume_eq`: the complement of the
  Borromean rings has a complete hyperbolic structure of volume `16 Λ(π/4)`.
* `Knot.volume_eq_of_completeStructure_complement_borromeanRings`: every complete hyperbolic
  structure on the complement of the Borromean rings has volume `16 Λ(π/4)`, by the rigidity of
  the Borromean group.
-/

open scoped Real

noncomputable section

namespace Knot

open Hyperbolic.Borromean

/-- The complement of the Borromean rings in the 3-sphere has a complete hyperbolic structure
with the group `Hyperbolic.Borromean.group`, and the volume of this structure is `16 Λ(π/4)`,
a number between `7.326` and `7.332`. -/
theorem exists_completeStructure_complement_borromeanRings_volume_eq :
    ∃ S : Hyperbolic.CompleteStructure ↥borromeanRings.complement,
      S.Γ = Hyperbolic.Borromean.group ∧
        S.volume = ENNReal.ofReal (16 * Hyperbolic.lobachevsky (π / 4)) ∧
        7.326 < 16 * Hyperbolic.lobachevsky (π / 4) ∧
        16 * Hyperbolic.lobachevsky (π / 4) < 7.332 := by
  obtain ⟨S, hS, -⟩ := exists_completeStructure_complement_borromeanRings
  exact ⟨S, hS, volume_eq_of_Γ_eq_group S hS, sixteen_mul_lobachevsky_pi_div_four_bounds⟩

/-- Every complete hyperbolic structure on the complement of the Borromean rings in the 3-sphere
has volume `16 Λ(π/4)`: its group is isomorphic to the Borromean group, being the fundamental
group of the complement, and so it is conjugate to the Borromean group. -/
theorem volume_eq_of_completeStructure_complement_borromeanRings
    (S : Hyperbolic.CompleteStructure ↥borromeanRings.complement) :
    S.volume = ENNReal.ofReal (16 * Hyperbolic.lobachevsky (π / 4)) := by
  obtain ⟨S₀, hΓ, -⟩ := exists_completeStructure_complement_borromeanRings_volume_eq
  obtain ⟨e⟩ := S₀.nonempty_mulEquiv_Γ S
  exact volume_eq_of_mulEquiv S ((MulEquiv.subgroupCongr hΓ.symm).trans e)

end Knot
