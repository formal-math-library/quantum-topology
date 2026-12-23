/-
Triangular factors of matrices.
-/
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Data.Matrix.Mul

/-!
# Triangular factors of matrices

The factors of a product of an upper and a lower triangular matrix with invertible diagonal lie in a
subring if the product and the diagonals do.

## Main results

* `Matrix.mem_of_mul_mem_of_triangular`: triangular factors over a subring.
* `Matrix.eq_one_of_mul_eq_one_of_triangular`: triangular factors of the identity.
-/

namespace Matrix

variable {ι B : Type*} [Fintype ι] [Ring B] {h : ι → ℤ} {L L' : Matrix ι ι B}

/-- The entries of triangular factors lie in additive groups that contain those of the product. -/
private theorem mem_of_triangular {T : ι → ι → AddSubgroup B}
    (hT : ∀ i k j, ∀ a ∈ T i k, ∀ b ∈ T k j, a * b ∈ T i j)
    (hL : ∀ i j, h j ≤ h i → i ≠ j → L i j = 0) (hL' : ∀ i j, h i ≤ h j → i ≠ j → L' i j = 0)
    (hd : ∀ i, ∃ c ∈ T i i, L i i * c = 1) (hd' : ∀ i, ∃ c ∈ T i i, c * L' i i = 1)
    (hm : ∀ i j, (L' * L) i j ∈ T i j) (i j : ι) : L i j ∈ T i j ∧ L' i j ∈ T i j := by
  classical
  have h0 (z : ι) : (∀ i, L' i z ∈ T i z) ∧ ∀ j, L z j ∈ T z j := by
    induction z using (Finite.wellFounded_of_trans_of_irrefl (InvImage (· < ·) h)).induction with
    | _ z ih => ?_
    have hs (i j : ι) (hij : ∀ k, k ≠ z → h z ≤ h k → L' i k * L k j = 0) :
        L' i z * L z j ∈ T i j := by
      have h1 := hm i j
      rw [mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ z)] at h1
      refine (AddSubgroup.add_mem_cancel_right _ (sum_mem fun k hk => ?_)).1 h1
      obtain hkz | hkz := lt_or_ge (h k) (h z)
      · exact hT i k j _ ((ih k hkz).1 i) _ ((ih k hkz).2 j)
      · rw [hij k (Finset.ne_of_mem_erase hk) hkz]
        exact zero_mem _
    refine ⟨fun i => ?_, fun j => ?_⟩
    · obtain ⟨c, hc, h1⟩ := hd z
      have h2 := hT i z z _ (hs i z fun k hk hkz => by rw [hL k z hkz hk, mul_zero]) c hc
      rwa [mul_assoc, h1, mul_one] at h2
    · obtain ⟨c, hc, h1⟩ := hd' z
      have h2 := hT z z j c hc _ (hs z j fun k hk hkz => by rw [hL' z k hkz hk.symm, zero_mul])
      rwa [← mul_assoc, h1, one_mul] at h2
  exact ⟨(h0 i).2 j, (h0 j).1 i⟩

/-- **Triangular factors over a subring.** -/
theorem mem_of_mul_mem_of_triangular {S : Subring B}
    (hL : ∀ i j, h j ≤ h i → i ≠ j → L i j = 0)
    (hL' : ∀ i j, h i ≤ h j → i ≠ j → L' i j = 0) (hd : ∀ i, ∃ c ∈ S, L i i * c = 1)
    (hd' : ∀ i, ∃ c ∈ S, c * L' i i = 1) (hm : ∀ i j, (L' * L) i j ∈ S) (i j : ι) :
    L i j ∈ S ∧ L' i j ∈ S :=
  mem_of_triangular (T := fun _ _ => S.toAddSubgroup) (fun _ _ _ _ ha _ hb => S.mul_mem ha hb) hL
    hL' hd hd' hm i j

/-- Triangular factors of the identity. -/
theorem eq_one_of_mul_eq_one_of_triangular [DecidableEq ι]
    (hL : ∀ i j, h j ≤ h i → i ≠ j → L i j = 0)
    (hL' : ∀ i j, h i ≤ h j → i ≠ j → L' i j = 0) (hd : ∀ i, L i i = 1) (hd' : ∀ i, L' i i = 1)
    (hm : L' * L = 1) : L = 1 := by
  have h1 (i j : ι) := mem_of_triangular (T := fun i j => if i = j then ⊤ else ⊥) (fun i k j => ?_)
    hL hL' (fun i => ⟨1, by simp [hd]⟩) (fun i => ⟨1, by simp [hd']⟩) (fun i j => ?_) i j
  · ext i j
    obtain rfl | hij := eq_or_ne i j
    · rw [hd, one_apply_eq]
    · simpa [hij] using (h1 i j).1
  · intro a ha b hb
    by_cases hik : i = k <;> by_cases hij : i = j <;> simp_all
  · by_cases hij : i = j <;> simp [hm, hij]

end Matrix
