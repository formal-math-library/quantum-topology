import Canon.Lemmas.BundledBasedRing.Examples
import Canon.RingTheory.ZPlusRing.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic

/-!
# The group ring as a based ring, and a character of order three

* `BasedRing.groupRing G`: the group ring of `G` with the basis of the group elements.
* `BasedRing.orderThree`: the character of the group ring of the group of order three that sends a
  generator to `2` in the field of seven elements.
-/

namespace BasedRing

/-- The group ring of `G` as a based ring: the basis consists of the group elements, and the
involution is `g ↦ g⁻¹`. -/
noncomputable def groupRing (G : Type*) [Group G] : BasedRing G (MonoidAlgebra ℤ G) where
  basis := (BundledBasedRing.groupRing G).basis
  isZPlusBasis := (BundledBasedRing.groupRing G).isBasedRing.1.1
  repr_one_nonneg := (BundledBasedRing.groupRing G).isBasedRing.1.2
  dual g := g⁻¹
  dual_involutive := inv_inv
  dualMap_mul := (BundledBasedRing.groupRing G).star_mul
  tau_mul_dual g := by
    have h : ZPlusRingB.tau (MonoidAlgebra.basis G ℤ)
        (MonoidAlgebra.basis G ℤ g⁻¹⁻¹ * MonoidAlgebra.basis G ℤ g⁻¹) = 1 :=
      (BundledBasedRing.groupRing G).tau_star_mul (g⁻¹ : G)
    rwa [inv_inv] at h
  tau_mul_of_ne := (BundledBasedRing.groupRing G).tau_mul_of_ne

theorem groupRing_basis {G : Type*} [Group G] (g : G) :
    (groupRing G).basis g = MonoidAlgebra.of ℤ G g :=
  MonoidAlgebra.basis_apply ..

/-- The homomorphism from the group of order three to the units modulo seven with the values `1`,
`2` and `4`. -/
def powTwo : Multiplicative (ZMod 3) →* ZMod 7 where
  toFun g := ![1, 2, 4] g.toAdd
  map_one' := rfl
  map_mul' := by decide

/-- The character of the group ring of the group of order three, with values modulo seven, that
sends a generator to `2`. -/
noncomputable def orderThree : MonoidAlgebra ℤ (Multiplicative (ZMod 3)) →+* ZMod 7 :=
  MonoidAlgebra.lift ℤ (ZMod 7) (Multiplicative (ZMod 3)) powTwo

theorem orderThree_basis (g : Multiplicative (ZMod 3)) :
    orderThree ((groupRing _).basis g) = powTwo g := by
  rw [groupRing_basis]
  exact MonoidAlgebra.lift_of _ _

end BasedRing
