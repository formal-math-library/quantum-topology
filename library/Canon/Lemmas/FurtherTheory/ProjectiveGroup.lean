/-
The finite groups of Seifert manifolds over the projective plane.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.RelatorsData
import Mathlib.Data.ZMod.QuotientGroup

/-!
# Seifert groups over the projective plane

With at most one cone point and an Euler number other than zero the group of a Seifert manifold over
the projective plane is finite: the generator of the base inverts the fibre, and one of its powers
is a power of the fibre.

## Main results

* `FurtherTheory.finite_of_projective_relations`
* `FurtherTheory.finite_seifertGroup_projective`
-/

open NormalSurfaces.SeifertClass Subgroup

namespace FurtherTheory

/-- A group with the relations of a Seifert group over the projective plane with one cone point is
finite if the Euler number is not zero. -/
theorem finite_of_projective_relations {G : Type*} [Group G] {q v h : G} {b c : ℤ} {m : ℕ}
    (hm : m ≠ 0) (hN : (zpowers h).Normal) (htop : closure {q, v, h} = ⊤) (h1 : v * h * v⁻¹ = h⁻¹)
    (h2 : q * h * q⁻¹ = h) (h3 : q * v ^ 2 = h ^ b) (h4 : q ^ m * h ^ c = 1)
    (he : b * m + c ≠ 0) : Finite G := by
  have hqh : Commute q h := mul_inv_eq_iff_eq_mul.1 h2
  have hv : v ^ 2 = q⁻¹ * h ^ b := eq_inv_mul_of_mul_eq h3
  have hpow : v ^ (2 * m) = h ^ (b * m + c) := by
    have h5 : q⁻¹ ^ m = h ^ c := by rw [inv_pow, inv_eq_of_mul_eq_one_right h4]
    rw [pow_mul, hv, ((hqh.inv_left).zpow_right b).mul_pow, h5, ← zpow_natCast, ← zpow_mul,
      ← zpow_add, add_comm]
  have h6 : h ^ (2 * (b * m + c)) = 1 := by
    have h7 : v * h ^ (b * m + c) * v⁻¹ = h ^ (b * m + c) := by
      rw [← hpow, ← pow_succ', pow_succ, mul_inv_cancel_right]
    rw [← conj_zpow, h1, inv_zpow, inv_eq_iff_mul_eq_one, ← zpow_add, ← two_mul] at h7
    exact h7
  have hh : IsOfFinOrder h := isOfFinOrder_iff_zpow_eq_one.2 ⟨_, by simpa using he, h6⟩
  have hvo : IsOfFinOrder v := by
    refine IsOfFinOrder.of_pow (n := 2 * m) ?_ (by omega)
    rw [hpow]
    exact hh.zpow
  have hfin : ((zpowers v ⊔ zpowers h : Subgroup G) : Set G).Finite := by
    rw [mul_normal]
    exact (finite_zpowers.2 hvo).mul (finite_zpowers.2 hh)
  have htop' : zpowers v ⊔ zpowers h = ⊤ := by
    rw [eq_top_iff, ← htop, closure_le]
    have hvm : v ∈ zpowers v ⊔ zpowers h := mem_sup_left (mem_zpowers v)
    have hhm : h ∈ zpowers v ⊔ zpowers h := mem_sup_right (mem_zpowers h)
    rintro _ (rfl | rfl | rfl)
    · rw [SetLike.mem_coe, eq_mul_inv_of_mul_eq h3]
      exact mul_mem (zpow_mem hhm _) (inv_mem (pow_mem hvm _))
    · exact hvm
    · exact hhm
  rw [htop', coe_top] at hfin
  exact Set.finite_univ_iff.1 hfin

/-- **The group over the projective plane** with at most one cone point and Euler number other than
zero is finite. -/
theorem finite_seifertGroup_projective {r : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} {b : ℤ} (hr : r ≤ 1)
    (hα : ∀ i, α i ≠ 0) (he : b * ∏ i, (α i : ℤ) + ∑ i, β i ≠ 0) :
    Finite (SeifertGroup false 1 α β b) := by
  have hrel : ∀ a : Gen false 1 r, (PresentedGroup.of (some a) : SeifertGroup false 1 α β b) *
      PresentedGroup.of none * (PresentedGroup.of (some a))⁻¹ =
        PresentedGroup.of none ^ (baseSign a : ℤ) := fun a => by
    have e := PresentedGroup.one_of_mem (rels := seifertRels false 1 α β b) (Or.inl ⟨a, rfl⟩)
    simp only [fibreGen, map_mul, map_inv, map_zpow, zpow_neg] at e
    exact mul_inv_eq_one.1 e
  have hb := PresentedGroup.one_of_mem (rels := seifertRels false 1 α β b) (Or.inr (Or.inl rfl))
  have htop : closure (Set.range (PresentedGroup.of : _ → SeifertGroup false 1 α β b)) = ⊤ :=
    PresentedGroup.closure_range_of _
  have h1 : (PresentedGroup.of (some (Sum.inr (0, ()))) : SeifertGroup false 1 α β b) *
      PresentedGroup.of none * (PresentedGroup.of (some (Sum.inr (0, ()))))⁻¹ =
        (PresentedGroup.of none)⁻¹ := (hrel _).trans (zpow_neg_one _)
  obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
  · refine finite_of_projective_relations (q := 1) (c := 0) one_ne_zero normal_zpowers_fibre ?_ h1
      (by simp) ?_ (by simp) (by simpa using he)
    · rw [eq_top_iff, ← htop, closure_le]
      rintro _ ⟨_ | i | ⟨j, ⟨⟩⟩, rfl⟩
      · exact subset_closure (by simp)
      · exact i.elim0
      · obtain rfl : j = 0 := Subsingleton.elim _ _
        exact subset_closure (by simp)
    · simp only [baseWord, surfaceWord, List.finRange_zero, List.finRange_succ, List.map_nil,
        List.map_cons, List.prod_nil, List.prod_cons, one_mul, mul_one, map_pow, fibreGen, map_mul,
        liftWord, FreeGroup.map.of, zpow_neg] at hb
      rw [one_mul]
      exact mul_inv_eq_one.1 hb
  · refine finite_of_projective_relations (q := PresentedGroup.of (some (cone 0))) (c := β 0)
      (hα 0) normal_zpowers_fibre ?_ h1 ((hrel _).trans (zpow_one _)) ?_ ?_ (by simpa using he)
    · rw [eq_top_iff, ← htop, closure_le]
      rintro _ ⟨_ | i | ⟨j, ⟨⟩⟩, rfl⟩
      · exact subset_closure (by simp)
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        exact subset_closure (by simp)
      · obtain rfl : j = 0 := Subsingleton.elim _ _
        exact subset_closure (by simp)
    · simp only [baseWord, surfaceWord, List.finRange_zero, List.finRange_succ, List.map_nil,
        List.map_cons, List.prod_nil, List.prod_cons, mul_one, map_pow, fibreGen, map_mul,
        liftWord, FreeGroup.map.of, zpow_neg] at hb
      exact mul_inv_eq_one.1 hb
    · have e := PresentedGroup.one_of_mem (rels := seifertRels false 1 α β b)
        (Or.inr (Or.inr ⟨0, rfl⟩))
      simp only [coneWord, liftWord, map_mul, map_pow, map_zpow, FreeGroup.map.of, fibreGen] at e
      exact e

end FurtherTheory
