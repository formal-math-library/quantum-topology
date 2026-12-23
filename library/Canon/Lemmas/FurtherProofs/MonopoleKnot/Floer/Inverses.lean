/-
Invertible integral matrices and the pairs of indices with entries.
-/
import Canon.Lemmas.FurtherProofs.AdmissibleFloer.Matrices
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-!
# Inverse matrices

Triangular integral matrices with signs on the diagonal are invertible.  By the theorem of Cayley
and Hamilton the inverse of a matrix is a polynomial in it, so it has entries only where products of
the matrix have them.

## Main results

* `FurtherProofs.MonopoleKnot.bijective_mapOfMatrix`: triangular matrices are invertible.
* `FurtherProofs.MonopoleKnot.exists_ne_zero_of_comp`: entries of products.
* `FurtherProofs.MonopoleKnot.exists_inverse_of_bijective`: entries of the inverse.
-/

open Finsupp Function Polynomial
open FurtherProofs.AdmissibleFloer

namespace FurtherProofs.MonopoleKnot

/-- **Triangular matrices** with signs on the diagonal are invertible. -/
theorem bijective_mapOfMatrix {α β : Type*} [Finite α] [Preorder β] {h : α → β} {f : α → α → ℤ}
    (h0 : ∀ x y, f x y ≠ 0 → x = y ∨ h y < h x) (h1 : ∀ x, f x x = 1 ∨ f x x = -1) :
    Bijective (mapOfMatrix f) := by
  have := Fintype.ofFinite α
  classical
  have h2 (x : α) : Finsupp.single x 1 ∈ LinearMap.range (mapOfMatrix f) := by
    refine (Finite.wellFounded_of_trans_of_irrefl (InvImage (· < ·) h)).induction
      (C := fun x => Finsupp.single x 1 ∈ LinearMap.range (mapOfMatrix f)) x fun x ih => ?_
    have h2 := Fintype.sum_eq_add_sum_compl x fun y => f x y • Finsupp.single y (1 : ℤ)
    have h3 : mapOfMatrix f (Finsupp.single x 1) = ∑ y, f x y • Finsupp.single y 1 := by
      simp [mapOfMatrix, finsum_eq_sum_of_fintype]
    refine (Submodule.smul_mem_iff_of_isUnit _ (Int.isUnit_iff.2 (h1 x))).1 ?_
    rw [eq_sub_of_add_eq h2.symm, ← h3]
    refine sub_mem ⟨_, rfl⟩ (sum_mem fun y hy => ?_)
    by_cases hxy : f x y = 0
    · simp [hxy]
    · exact Submodule.smul_mem _ _ (ih y ((h0 x y hxy).resolve_left (by simpa [eq_comm] using hy)))
  have h3 : Surjective (mapOfMatrix f) := fun v => by
    refine LinearMap.mem_range.1 ?_
    rw [← Finsupp.sum_single v]
    refine sum_mem fun x _ => ?_
    rw [← mul_one (v x), ← smul_eq_mul, ← Finsupp.smul_single]
    exact Submodule.smul_mem _ _ (h2 x)
  exact ⟨OrzechProperty.injective_of_surjective_endomorphism _ h3, h3⟩

/-- An entry of a composition that is not zero comes from two entries that are not zero. -/
theorem exists_ne_zero_of_comp {R α β γ : Type*} [CommRing R] {S : (β →₀ R) →ₗ[R] (γ →₀ R)}
    {T : (α →₀ R) →ₗ[R] (β →₀ R)} {a : α} {c : γ} (h : (S ∘ₗ T) (single a 1) c ≠ 0) :
    ∃ b, T (single a 1) b ≠ 0 ∧ S (single b 1) c ≠ 0 := by
  by_contra! h1
  refine h ?_
  have h2 : S (T (single a 1)) = (T (single a 1)).sum fun b r => r • S (single b 1) := by
    conv_lhs => rw [← Finsupp.sum_single (T (single a 1)), map_finsuppSum]
    refine Finsupp.sum_congr fun b _ => ?_
    rw [← map_smul, smul_single, smul_eq_mul, mul_one]
  rw [LinearMap.comp_apply, h2, Finsupp.sum, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun b hb => by
    rw [Finsupp.smul_apply, h1 b (mem_support_iff.1 hb), smul_zero]

/-- **Inverse matrices** have entries only where products of the matrix have them. -/
theorem exists_inverse_of_bijective {α : Type*} [Finite α] {T : Module.End ℤ (α →₀ ℤ)}
    (hT : Function.Bijective T) {r : α → α → Prop} (hr : ∀ a, r a a)
    (hr' : ∀ {a b c}, r a b → r b c → r a c) (h : ∀ a b, T (single a 1) b ≠ 0 → r a b) :
    ∃ J : Module.End ℤ (α →₀ ℤ), J ∘ₗ T = .id ∧ T ∘ₗ J = .id ∧
      ∀ a b, J (single a 1) b ≠ 0 → r a b := by
  have := Fintype.ofFinite α
  let A : Subalgebra ℤ (Module.End ℤ (α →₀ ℤ)) :=
    { carrier := {T | ∀ a b, T (single a 1) b ≠ 0 → r a b}
      mul_mem' := fun {S T} hS hT a c h1 => by
        obtain ⟨b, h2, h3⟩ := exists_ne_zero_of_comp h1
        exact hr' (hT a b h2) (hS b c h3)
      add_mem' := fun {S T} hS hT a b h1 => by
        by_contra h2
        refine h1 ?_
        rw [LinearMap.add_apply, Finsupp.add_apply, not_not.1 fun h3 => h2 (hS a b h3),
          not_not.1 fun h3 => h2 (hT a b h3), add_zero]
      algebraMap_mem' := fun n a b h1 => by
        by_cases hab : a = b
        · exact hab ▸ hr a
        · refine absurd ?_ h1
          rw [Module.algebraMap_end_apply, Finsupp.smul_apply, single_eq_of_ne (Ne.symm hab),
            smul_zero] }
  set c := T.charpoly.coeff 0
  have h0 : IsUnit c := by
    have h1 := (LinearEquiv.ofBijective T hT).isUnit_det'
    have h2 : LinearMap.det T = (-1) ^ Module.finrank ℤ (α →₀ ℤ) * c :=
      LinearMap.det_eq_sign_charpoly_coeff T
    exact isUnit_of_mul_isUnit_right (h2 ▸ h1)
  set G := aeval T T.charpoly.divX
  have hG : G ∈ A := by
    exact Algebra.adjoin_le (S := A) (Set.singleton_subset_iff.2 h) (aeval_mem_adjoin_singleton ℤ T)
  have h1 : G * T = -algebraMap ℤ _ c := by
    have h2 := T.aeval_self_charpoly
    rw [← divX_mul_X_add T.charpoly, map_add, map_mul, aeval_X, aeval_C] at h2
    exact eq_neg_of_add_eq_zero_left h2
  have h2 : (-c • G) * T = 1 := by
    rw [smul_mul_assoc, h1, smul_neg, neg_smul, neg_neg, Algebra.algebraMap_eq_smul_one, smul_smul,
      Int.isUnit_mul_self h0, one_smul]
  refine ⟨-c • G, h2, ?_, A.smul_mem hG _⟩
  exact mul_eq_one_comm.1 h2

end FurtherProofs.MonopoleKnot
