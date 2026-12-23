/-
Units of the integral group ring of a group with unique products.
-/
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# Units of the group ring

If in any product of two finite sets of elements of the group some product is unique, then the
units of the integral group ring are the elements of the group and their negatives.

## Main results

* `KnotContact.Cord.exists_eq_of_mul_eq_one`
-/

namespace KnotContact.Cord

variable {G : Type*} [Group G]

/-- A factor of `1` in the integral group ring of a group with unique products is an element of the
group up to sign. -/
theorem exists_eq_of_mul_eq_one (hG : UniqueProds G) {a b : MonoidAlgebra ℤ G} (h : a * b = 1) :
    ∃ g, a = MonoidAlgebra.of ℤ G g ∨ a = -MonoidAlgebra.of ℤ G g := by
  have : TwoUniqueProds G := UniqueProds.toTwoUniqueProds_of_group
  have ha : a.coeff.support.Nonempty := Finsupp.support_nonempty_iff.2 fun h0 => by
    rw [show a = 0 from MonoidAlgebra.coeff_injective h0, zero_mul] at h
    exact zero_ne_one h
  have hb : b.coeff.support.Nonempty := Finsupp.support_nonempty_iff.2 fun h0 => by
    rw [show b = 0 from MonoidAlgebra.coeff_injective h0, mul_zero] at h
    exact zero_ne_one h
  -- a unique product is `1`
  have hone : ∀ {x y : G}, x ∈ a.coeff.support → y ∈ b.coeff.support →
      UniqueMul a.coeff.support b.coeff.support x y → x * y = 1 := fun {x y} hx hy hu => by
    by_contra hne
    have h1 := MonoidAlgebra.coeff_mul_mul_of_uniqueMul hu
    rw [h, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne] at h1
    exact mul_ne_zero (Finsupp.mem_support_iff.1 hx) (Finsupp.mem_support_iff.1 hy) h1.symm
  have hcard : a.coeff.support.card * b.coeff.support.card ≤ 1 := by
    by_contra hlt
    obtain ⟨p, hp, q, hq, hpq, hup, huq⟩ :=
      TwoUniqueProds.uniqueMul_of_one_lt_card (not_le.1 hlt)
    rw [Finset.mem_product] at hp hq
    have h1 := huq hp.1 hp.2 ((hone hp.1 hp.2 hup).trans (hone hq.1 hq.2 huq).symm)
    exact hpq (Prod.ext h1.1 h1.2)
  have ha1 : a.coeff.support.card = 1 := le_antisymm
    ((Nat.le_mul_of_pos_right _ hb.card_pos).trans hcard) ha.card_pos
  obtain ⟨g, hg⟩ := Finset.card_eq_one.1 ha1
  obtain ⟨x, hx, y, hy, hu⟩ := UniqueProds.uniqueMul_of_nonempty ha hb
  have h1 := MonoidAlgebra.coeff_mul_mul_of_uniqueMul hu
  rw [h, hone hx hy hu, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
    Finsupp.single_eq_same] at h1
  obtain rfl : x = g := by simpa [hg] using hx
  have hsingle : a.coeff = Finsupp.single x (a.coeff x) := Finsupp.support_subset_singleton.1 hg.le
  refine ⟨x, (Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ h1.symm)).imp (fun h2 => ?_) fun h2 => ?_⟩
  · exact MonoidAlgebra.coeff_injective (by rw [hsingle, h2]; rfl)
  · exact MonoidAlgebra.coeff_injective (by
      rw [hsingle, h2, Finsupp.single_neg]; rfl)

end KnotContact.Cord
