/-
The normal series of a poly-torsion-free-abelian group.
-/
import Canon.GroupTheory.PolyTorsionFreeAbelian
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The normal series of a poly-torsion-free-abelian group

In the definition of a poly-torsion-free-abelian group it makes no difference whether the terms of
the series are asked to be normal in the whole group or only each in the next.

## Main results

* `Group.isPolyTorsionFreeAbelian_iff_exists_normal`: a group is poly-torsion-free-abelian exactly
  when it has a finite series of normal subgroups with torsion-free abelian factors.
-/

namespace Group

variable {G : Type*} [Group G]

/-- The factor `B / A` is abelian and torsion-free exactly when the commutators of elements of `B`
lie in `A` and so does each element of `B` with a positive power in `A`. -/
theorem isMulTorsionFree_factor_iff {A B : Subgroup G} [A.Normal] :
    IsMulCommutative (B ⧸ A.subgroupOf B) ∧ IsMulTorsionFree (B ⧸ A.subgroupOf B) ↔
      (∀ x ∈ B, ∀ y ∈ B, x * y * x⁻¹ * y⁻¹ ∈ A) ∧
        ∀ x ∈ B, ∀ n : ℕ, 0 < n → x ^ n ∈ A → x ∈ A := by
  have hmem (x : B) : (x : B ⧸ A.subgroupOf B) = 1 ↔ (x : G) ∈ A := by
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  constructor
  · rintro ⟨hc, ht⟩
    refine ⟨fun x hx y hy => ?_, fun x hx n hn h => ?_⟩
    · refine (hmem (⟨x, hx⟩ * ⟨y, hy⟩ * ⟨x, hx⟩⁻¹ * ⟨y, hy⟩⁻¹)).1 ?_
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      rw [hc.is_comm.comm (QuotientGroup.mk ⟨x, hx⟩), mul_inv_cancel_right, mul_inv_cancel]
    · refine (hmem ⟨x, hx⟩).1 (ht.pow_left_injective hn.ne' ?_)
      simpa only [one_pow, ← QuotientGroup.mk_pow] using (hmem (⟨x, hx⟩ ^ n)).2 h
  · rintro ⟨hc, ht⟩
    have hcomm (x y : B ⧸ A.subgroupOf B) : x * y = y * x := by
      induction x using QuotientGroup.induction_on with
      | H x =>
        induction y using QuotientGroup.induction_on with
        | H y =>
          have := (hmem (x * y * x⁻¹ * y⁻¹)).2 (hc x x.2 y y.2)
          simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at this
          rwa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
    refine ⟨⟨⟨hcomm⟩⟩, ⟨fun n hn x y hxy => ?_⟩⟩
    have h : (x * y⁻¹) ^ n = 1 := by
      rw [(show Commute x y⁻¹ from hcomm _ _).mul_pow, inv_pow, mul_inv_eq_one]
      exact hxy
    rw [← mul_inv_eq_one]
    generalize x * y⁻¹ = z at h
    induction z using QuotientGroup.induction_on with
    | H z => exact (hmem z).2 (ht z z.2 n (Nat.pos_of_ne_zero hn) ((hmem (z ^ n)).1 h))

/-- A group is poly-torsion-free-abelian exactly when it has a finite series
`1 = H 0 ≤ H 1 ≤ … ≤ H n = G` of normal subgroups of `G` whose factors `H (i+1) / H i` are
abelian and torsion-free. -/
theorem isPolyTorsionFreeAbelian_iff_exists_normal :
    IsPolyTorsionFreeAbelian G ↔
      ∃ (n : ℕ) (H : ℕ → Subgroup G) (_ : ∀ i, (H i).Normal), H 0 = ⊥ ∧ H n = ⊤ ∧
        ∀ i < n, H i ≤ H (i + 1) ∧
          IsMulCommutative (H (i + 1) ⧸ (H i).subgroupOf (H (i + 1))) ∧
          IsMulTorsionFree (H (i + 1) ⧸ (H i).subgroupOf (H (i + 1))) := by
  constructor
  · rintro ⟨m, H, h0, hm, hH⟩
    refine ⟨m, fun i => (H (m - i)).normalCore, fun i => inferInstance, ?_, ?_, fun i hi => ?_⟩
    · simp [hm, Subgroup.normalCore_eq_self]
    · simp [h0, Subgroup.normalCore_eq_self]
    obtain ⟨hle, hcomm, htf⟩ := hH (m - (i + 1)) (by omega)
    rw [show m - (i + 1) + 1 = m - i by omega] at hle hcomm htf
    refine ⟨Subgroup.normalCore_mono hle, isMulTorsionFree_factor_iff.2
      ⟨fun x hx y hy g => ?_, fun x hx n hn h g => htf _ (hx g) n hn ?_⟩⟩
    · simpa [mul_assoc] using hcomm _ (hx g) _ (hy g)
    · simpa using h g
  · rintro ⟨n, H, hN, h0, hn, hH⟩
    refine ⟨n, fun i => H (n - i), by simpa using hn, by simpa using h0, fun i hi => ?_⟩
    obtain ⟨hle, h⟩ := hH (n - (i + 1)) (by omega)
    have h := isMulTorsionFree_factor_iff.1 h
    rw [show n - (i + 1) + 1 = n - i by omega] at hle h
    exact ⟨hle, h⟩

end Group
