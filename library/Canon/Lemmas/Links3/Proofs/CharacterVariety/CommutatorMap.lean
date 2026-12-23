import Canon.Geometry.Manifold.QuasiHamiltonian.Moduli
import Canon.Lemmas.WittenVolume.CommutatorProduct

/-!
# The product of the commutators of several pairs

The product of the commutators of `g` pairs of elements of a group is the moment map of the
framed flat connections on a surface of genus `g` with one boundary circle, the case without further
circles of the product of conjugates and commutators.

## Main results

* `Published3.Links.CommutatorMap.commutatorMap_eq`: with one boundary circle.
* `Published3.Links.CommutatorMap.surfaceMomentMap_eq_mul`: with any number of boundary circles.
-/

namespace Published3.Links.CommutatorMap

variable {G : Type*} [Group G] {g r : ℕ}

/-- The component with number zero of the moment map of a surface is the product of the conjugates
`uⱼ vⱼ uⱼ⁻¹` of the holonomies round the other circles times the product of the commutators. -/
theorem surfaceMomentMap_eq_mul (p : (Fin g → G × G) × (Fin r → G × G)) :
    LieGroup.surfaceMomentMap p 0 =
      (List.ofFn fun j => (p.2 j).1 * (p.2 j).2 * (p.2 j).1⁻¹).prod *
        WittenVolume.commutatorMap g p.1 :=
  rfl

/-- With one boundary circle the moment map of a surface is the product of the commutators. -/
theorem commutatorMap_eq (x : Fin g → G × G) :
    WittenVolume.commutatorMap g x =
      LieGroup.surfaceMomentMap (r := 0) (x, fun j => j.elim0) 0 := by
  rw [surfaceMomentMap_eq_mul]
  simp

end Published3.Links.CommutatorMap
