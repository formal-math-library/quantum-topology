/-
The units of the group ring of a group with unique products.
-/
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.Ring.Int.Units

/-!
# The units of an integral group ring with unique products

In a group with unique products two finite sets, not both singletons, have two products which
are attained once.  So the product of two elements of the group ring with more than one term
has more than one term, and the units are the elements `± g`.
-/

namespace MonoidAlgebra

/-- **A factor of `1` in the group ring of a group with unique products** has only one term. -/
theorem exists_eq_single_of_mul_eq_one {k G : Type*} [Semiring k] [NoZeroDivisors k] [Nontrivial k]
    [Group G] [UniqueProds G] {x y : MonoidAlgebra k G} (h : x * y = 1) :
    ∃ (g : G) (a b : k), x = single g a ∧ y = single g⁻¹ b ∧ a * b = 1 := by
  have := UniqueProds.toTwoUniqueProds_of_group (G := G)
  have hA : x.coeff.support.Nonempty := Finsupp.support_nonempty_iff.2 fun h0 => by
    rw [coeff_eq_zero.1 h0, zero_mul] at h
    exact zero_ne_one h
  have hB : y.coeff.support.Nonempty := Finsupp.support_nonempty_iff.2 fun h0 => by
    rw [coeff_eq_zero.1 h0, mul_zero] at h
    exact zero_ne_one h
  -- a product attained once is the neutral element
  have hone : ∀ a ∈ x.coeff.support, ∀ b ∈ y.coeff.support,
      UniqueMul x.coeff.support y.coeff.support a b → a * b = 1 := fun a ha b hb hu => by
    by_contra hne
    have h1 := coeff_mul_mul_of_uniqueMul hu
    rw [h, one_def, coeff_single, Finsupp.single_eq_of_ne hne] at h1
    exact mul_ne_zero (Finsupp.mem_support_iff.1 ha) (Finsupp.mem_support_iff.1 hb) h1.symm
  have hcard : x.coeff.support.card * y.coeff.support.card ≤ 1 := by
    by_contra hlt
    obtain ⟨p, hp, q, hq, hne, hu, hv⟩ :=
      TwoUniqueProds.uniqueMul_of_one_lt_card (not_le.1 hlt)
    rw [Finset.mem_product] at hp hq
    obtain ⟨h1, h2⟩ := hu hq.1 hq.2
      ((hone _ hq.1 _ hq.2 hv).trans (hone _ hp.1 _ hp.2 hu).symm)
    exact hne (Prod.ext h1.symm h2.symm)
  obtain ⟨g, hg⟩ := Finset.card_eq_one.1 (le_antisymm ((Nat.le_mul_of_pos_right _
    hB.card_pos).trans hcard) hA.card_pos)
  obtain ⟨g', hg'⟩ := Finset.card_eq_one.1 (le_antisymm ((Nat.le_mul_of_pos_left _
    hA.card_pos).trans hcard) hB.card_pos)
  have hu : UniqueMul x.coeff.support y.coeff.support g g' := fun a b ha hb _ => by
    rw [hg, Finset.mem_singleton] at ha
    rw [hg', Finset.mem_singleton] at hb
    exact ⟨ha, hb⟩
  have h1 := hone g (by simp [hg]) g' (by simp [hg']) hu
  obtain rfl : g' = g⁻¹ := (inv_eq_of_mul_eq_one_right h1).symm
  have h2 := coeff_mul_mul_of_uniqueMul hu
  rw [h, one_def, coeff_single, h1, Finsupp.single_eq_same] at h2
  exact ⟨g, x.coeff g, y.coeff g⁻¹, coeff_injective (Finsupp.support_subset_singleton.1 hg.le),
    coeff_injective (Finsupp.support_subset_singleton.1 hg'.le), h2.symm⟩

/-- **The units of the integral group ring of a group with unique products are trivial.** -/
theorem exists_eq_single_of_units {G : Type*} [Group G] [UniqueProds G]
    (u : (MonoidAlgebra ℤ G)ˣ) :
    ∃ (ε : ℤˣ) (g : G), (u : MonoidAlgebra ℤ G) = MonoidAlgebra.single g (ε : ℤ) := by
  obtain ⟨g, a, b, h, -, hab⟩ := exists_eq_single_of_mul_eq_one u.mul_inv
  exact ⟨(IsUnit.of_mul_eq_one b hab).unit, g, h⟩

/-- The image of a unit of an integral group ring with unique products is a signed image of a
group element. -/
theorem exists_map_units_eq {G : Type*} [Group G] [UniqueProds G] {K : Type*} [Ring K]
    (φ : MonoidAlgebra ℤ G →+* K) (u : (MonoidAlgebra ℤ G)ˣ) :
    ∃ (ε : ℤˣ) (g : G), φ u = ((ε : ℤ) : K) * φ (MonoidAlgebra.of ℤ G g) := by
  obtain ⟨ε, g, h⟩ := exists_eq_single_of_units u
  refine ⟨ε, g, ?_⟩
  rw [h, ← map_intCast φ, ← map_mul, MonoidAlgebra.of_apply]
  congr 1
  simp [MonoidAlgebra.intCast_def, MonoidAlgebra.single_mul_single]

end MonoidAlgebra
